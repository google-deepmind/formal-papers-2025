module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curt Healey, "On a comprehensive review of
   a proof of Löwner's theorem", arXiv:2510.00121, https://arxiv.org/abs/2510.00121v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Curt Healey,
"On a comprehensive review of a proof of Löwner's theorem",
arXiv:2510.00121 (v2), https://arxiv.org/abs/2510.00121v2.
Original paper copyright (c) 2025 Curt Healey, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Convex.AffineOn

/-!
# Choquet Theory on Compact Convex Metrizable Subsets

Formalization of Section 2 ("Choquet Theory") of Curt Healey's review of Löwner's theorem
(`arXiv:2510.00121v2`), covering finite-dimensional convex geometry, representing Borel
probability measures, upper envelopes of bounded functions, Borel measurability of extreme points,
and Choquet's representation theorem on metrizable compact convex subsets of Hausdorff locally
convex topological vector spaces.

## Main declarations

* `Choquet.exists_finset_card_le_succ_mem_convexHull`,
  `Choquet.exists_finset_convex_combo_card_le_succ`,
  `Choquet.exists_finset_card_le_finrank_succ_mem_convexHull`: Carathéodory's theorem on convex
  hulls of finite-dimensional span (and ambient finite-dimensional spaces).
* `Choquet.convexHull_extremePoints_eq_of_nonempty`, `Choquet.convexHull_extremePoints_eq`,
  `Choquet.convexHull_extremePoints_eq_euclidean`: Minkowski's theorem proving that every compact
  convex set in a finite-dimensional real Hausdorff topological vector space equals the convex hull
  of its extreme points.
* `Choquet.IsChoquetRepresenting`, `Choquet.IsSupportedBy`: representing regular Borel probability
  measures and Borel support predicates.
* `Choquet.uniformContinuous_of_compact_metric`,
  `Choquet.separableSpace_complex_of_compact_metric`,
  `Choquet.separableSpace_real_of_compact_metric`,
  `Choquet.separableSpace_of_compact_metrizable`: preliminary uniform continuity (via
  `CompactSpace.uniformContinuous_of_continuous`) and separability (via
  `ContinuousMap.instSeparableSpace`) results on compact metric and metrizable spaces.
* `Choquet.IsAffineOn`, `Choquet.continuousAffineSubspace`,
  `Choquet.continuousAffineSubspace_separatesPoints`, `Choquet.upperEnvelope`, and the upper
  envelope properties `Choquet.le_upperEnvelope`, `Choquet.isBounded_range_upperEnvelope`,
  `Choquet.upperEnvelope_concaveOn`, `Choquet.upperSemicontinuous_upperEnvelope`,
  `Choquet.measurable_upperEnvelope`, `Choquet.upperEnvelope_add_le`, `Choquet.upperEnvelope_smul`,
  `Choquet.upperEnvelope_add_of_mem_continuousAffineSubspace`, `Choquet.upperEnvelope_eq_self`.
* `Choquet.strictConvexOn_extend_iff`, `Choquet.exists_continuous_strictConvexOn`,
  `Choquet.measurableSet_extremePoints_subtype`, `Choquet.choquet_theorem`,
  `Choquet.choquet_theorem_Icc_zero_one_third`: existence of continuous strictly convex functions,
  Borel measurability of extreme points, Choquet's theorem, and a concrete witness on
  `Set.Icc (0 : ℝ) 1`.

## Source correspondence

Read against Section 2 (`Choquet Theory`, lines 208–363) of `loewner_theorem_review.tex`
(`arXiv:2510.00121v2`):
* Carathéodory's theorem: `Choquet.exists_finset_card_le_succ_mem_convexHull`,
  `Choquet.exists_finset_convex_combo_card_le_succ`,
  `Choquet.exists_finset_card_le_finrank_succ_mem_convexHull`.
* Minkowski's theorem: `Choquet.convexHull_extremePoints_eq_of_nonempty`,
  `Choquet.convexHull_extremePoints_eq`, `Choquet.convexHull_extremePoints_eq_euclidean`.
* Representing measure & support: `Choquet.IsChoquetRepresenting`, `Choquet.IsSupportedBy`.
* `\label{uniform-continuity-of-f}`: `Choquet.uniformContinuous_of_compact_metric`.
* `\label{compact-metric-space-implies-c(x)-separable}`:
  `Choquet.separableSpace_complex_of_compact_metric`,
  `Choquet.separableSpace_real_of_compact_metric`,
  `Choquet.separableSpace_of_compact_metrizable`.
* Affine/convex/concave & upper envelope: `Choquet.IsAffineOn`,
  `Choquet.continuousAffineSubspace`, `Choquet.upperEnvelope`.
* `\label{upper-envelope-properties}` (I)–(IV): `Choquet.le_upperEnvelope`,
  `Choquet.isBounded_range_upperEnvelope`, `Choquet.upperEnvelope_concaveOn`,
  `Choquet.upperSemicontinuous_upperEnvelope`, `Choquet.measurable_upperEnvelope`,
  `Choquet.upperEnvelope_add_le`, `Choquet.upperEnvelope_smul`,
  `Choquet.upperEnvelope_add_of_mem_continuousAffineSubspace`, `Choquet.upperEnvelope_eq_self`.
* `\label{existence-strictly-convex-function}`: `Choquet.exists_continuous_strictConvexOn`.
* Extreme points are Borel: `Choquet.measurableSet_extremePoints_subtype`.
* `\label{choquet-theorem}`: `Choquet.choquet_theorem`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology
open scoped CompactlySupported ENNReal Pointwise

/-! ### Section 2.1: Carathéodory's Theorem and Minkowski's Theorem -/

namespace Papers.arxiv_2510_00121

namespace Choquet

section Caratheodory

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- **Carathéodory's theorem (weight form)**: if `E ⊆ X` has convex hull of finite dimension `n`,
then every `x ∈ convexHull ℝ E` is a convex combination of at most `n + 1` points of `E`. -/
theorem exists_finset_convex_combo_card_le_succ {E : Set X}
    [FiniteDimensional ℝ (vectorSpan ℝ (convexHull ℝ E))] {n : ℕ}
    (hn : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ E)) = n) {x : X}
    (hx : x ∈ convexHull ℝ E) :
    ∃ (t : Finset X) (w : X → ℝ), (t : Set X) ⊆ E ∧ t.card ≤ n + 1 ∧
      (∀ y ∈ t, 0 ≤ w y) ∧ ∑ y ∈ t, w y = 1 ∧ ∑ y ∈ t, w y • y = x := by
  classical
  obtain ⟨ι, _, z, w, hzs, hz, hw₀, hw₁, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hsub : vectorSpan ℝ (Set.range z) ≤ vectorSpan ℝ (convexHull ℝ E) :=
    vectorSpan_mono ℝ (hzs.trans (subset_convexHull ℝ E))
  have hcard : Fintype.card ι ≤ n + 1 := by
    have hfin := hz.card_le_finrank_succ
    have hrank := Submodule.finrank_mono hsub
    omega
  refine ⟨Finset.univ.image z, Function.extend z w 0, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hzs
  · exact (Finset.card_image_le).trans (by simpa using hcard)
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hz.injective.extend_apply]
    exact (hw₀ i).le
  · rw [Finset.sum_image (fun i _ j _ hij ↦ hz.injective hij)]
    simpa [hz.injective.extend_apply] using hw₁
  · rw [Finset.sum_image (fun i _ j _ hij ↦ hz.injective hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hz.injective.extend_apply]

/-- **Carathéodory's theorem**: if `E ⊆ X` has convex hull of finite dimension `n`, then every
`x ∈ convexHull ℝ E` lies in the convex hull of a finset `t ⊆ E` of cardinality at most
`n + 1`. -/
theorem exists_finset_card_le_succ_mem_convexHull {E : Set X}
    [FiniteDimensional ℝ (vectorSpan ℝ (convexHull ℝ E))] {n : ℕ}
    (hn : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ E)) = n) {x : X}
    (hx : x ∈ convexHull ℝ E) :
    ∃ t : Finset X, (t : Set X) ⊆ E ∧ t.card ≤ n + 1 ∧ x ∈ convexHull ℝ (t : Set X) := by
  obtain ⟨t, w, hts, hcard, hw₀, hw₁, hsum⟩ :=
    exists_finset_convex_combo_card_le_succ hn hx
  refine ⟨t, hts, hcard, ?_⟩
  rw [t.convexHull_eq]
  refine ⟨w, hw₀, hw₁, ?_⟩
  simpa only [Finset.centerMass_eq_of_sum_1 _ id hw₁, id_eq] using hsum

/-- **Carathéodory's theorem** in a finite-dimensional ambient space `X` of dimension `n`:
every `x ∈ convexHull ℝ E` lies in the convex hull of at most `n + 1` points of `E`. -/
theorem exists_finset_card_le_finrank_succ_mem_convexHull [FiniteDimensional ℝ X]
    {E : Set X} {n : ℕ} (hn : Module.finrank ℝ X = n) {x : X} (hx : x ∈ convexHull ℝ E) :
    ∃ t : Finset X, (t : Set X) ⊆ E ∧ t.card ≤ n + 1 ∧ x ∈ convexHull ℝ (t : Set X) := by
  obtain ⟨t, hts, hcard, hx⟩ := exists_finset_card_le_succ_mem_convexHull
    (E := E) (n := Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ E))) rfl hx
  have hle : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ E)) ≤ n := by
    rw [← hn]
    exact Submodule.finrank_le _
  exact ⟨t, hts, hcard.trans (Nat.add_le_add_right hle 1), hx⟩

end Caratheodory

section Minkowski

/-- Helper for Minkowski's theorem: a boundary ray-end point `p ∈ K` with `p + ε • v ∉ K` for all
`ε > 0` along `v ∈ vectorSpan ℝ K` lies in a strictly smaller-dimensional compact convex extreme
subset of `K`. -/
private lemma exists_extreme_subset_finrank_lt_of_ray_end
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} (hKc : IsCompact K) (hKv : Convex ℝ K) {p v : V}
    (hp : p ∈ K) (hv : v ∈ vectorSpan ℝ K) (hout : ∀ ε : ℝ, 0 < ε → p + ε • v ∉ K) :
    ∃ F : Set V, F ⊆ K ∧ p ∈ F ∧ IsCompact F ∧ Convex ℝ F ∧ IsExtreme ℝ K F ∧
      Module.finrank ℝ (vectorSpan ℝ F) < Module.finrank ℝ (vectorSpan ℝ K) := by
  let K₀ : Set V := (-p) +ᵥ K
  have h0K₀ : (0 : V) ∈ K₀ := ⟨p, hp, by simp⟩
  have hK₀_conv : Convex ℝ K₀ := hKv.vadd (-p)
  have hK₀_comp : IsCompact K₀ := hKc.vadd (-p)
  have hvK₀ : v ∈ vectorSpan ℝ K₀ := by dsimp only [K₀]; rwa [vectorSpan_vadd]
  let W : Submodule ℝ V := vectorSpan ℝ K₀
  have hK₀_sub : K₀ ⊆ (W : Set V) := fun y hy ↦ by
    simpa [W] using vsub_mem_vectorSpan ℝ hy h0K₀
  let KW : Set W := (↑) ⁻¹' K₀
  have hKW_conv : Convex ℝ KW := hK₀_conv.linear_preimage W.subtype
  have hKW_comp : IsCompact KW :=
    W.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage hK₀_comp
  have h0KW : (0 : W) ∈ KW := by simpa [KW] using h0K₀
  have hKW_span : affineSpan ℝ KW = ⊤ := by
    rw [AffineSubspace.eq_iff_direction_eq_of_mem (subset_affineSpan ℝ KW h0KW)
      (AffineSubspace.mem_top ℝ W 0), direction_affineSpan, AffineSubspace.direction_top]
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_top, Submodule.range_subtype,
      show Submodule.map W.subtype (vectorSpan ℝ KW) =
        Submodule.map W.subtype.toAffineMap.linear (vectorSpan ℝ KW) from rfl,
      AffineMap.map_vectorSpan]
    have himg : (W.subtype.toAffineMap '' KW) = K₀ := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, KW, LinearMap.coe_toAffineMap,
        Submodule.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hK₀_sub hy, hy⟩⟩
    rw [himg]
  have hKW_int_ne : (interior KW).Nonempty :=
    hKW_conv.interior_nonempty_iff_affineSpan_eq_top.mpr hKW_span
  let vW : W := ⟨v, hvK₀⟩
  have h0_not_int : (0 : W) ∉ interior KW := by
    intro h0int
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0int
    by_cases h0 : vW = 0
    · have hv0 : v = 0 := congrArg Subtype.val h0
      exact hout 1 one_pos (by simpa [hv0] using hp)
    · have hvpos : 0 < ‖vW‖ := norm_pos_iff.mpr h0
      let ε : ℝ := r / (2 * ‖vW‖)
      have hε : 0 < ε := div_pos hr (mul_pos two_pos hvpos)
      have hmem : ε • vW ∈ Metric.ball (0 : W) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
        have : ε * ‖vW‖ = r / 2 := by dsimp only [ε]; field_simp
        linarith
      have hmemKW : ε • vW ∈ KW := interior_subset (hball hmem)
      obtain ⟨y, hyK, hy⟩ := hmemKW
      have heq : y = p + ε • v := by
        change -p +ᵥ y = ε • v at hy
        rw [vadd_eq_add] at hy
        rw [← hy]; abel
      exact hout ε hε (heq ▸ hyK)
  obtain ⟨f, hf_lt⟩ := geometric_hahn_banach_open_point hKW_conv.interior isOpen_interior h0_not_int
  have hf0 : f 0 = 0 := map_zero f
  have hf_le : ∀ w ∈ KW, f w ≤ 0 := fun w hw ↦ by
    have hwcl : w ∈ closure (interior KW) :=
      (hKW_conv.closure_interior_eq_closure_of_nonempty_interior hKW_int_ne).symm ▸
        subset_closure hw
    exact closure_minimal (fun z hz ↦ (hf_lt z hz).le.trans hf0.le)
      (isClosed_Iic.preimage f.continuous) hwcl
  let FW : Set W := {w ∈ KW | f w = 0}
  have hFW_comp : IsCompact FW :=
    hKW_comp.of_isClosed_subset
      (hKW_comp.isClosed.inter (isClosed_singleton.preimage f.continuous)) fun _ hw ↦ hw.1
  have hFW_conv : Convex ℝ FW := fun x hx y hy a b ha hb hab ↦
    ⟨hKW_conv hx.1 hy.1 ha hb hab, by
      change f (a • x + b • y) = 0
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx.2, hy.2]; ring⟩
  let F : Set V := p +ᵥ ((W.subtype : W → V) '' FW)
  refine ⟨F, ?_, ?_, (hFW_comp.image W.subtypeL.continuous).vadd p,
    (hFW_conv.linear_image W.subtype).vadd p, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨y, hyK, hy⟩ := hw.1
    change -p +ᵥ y = (w : V) at hy
    rw [vadd_eq_add] at hy
    change p +ᵥ (w : V) ∈ K
    rw [vadd_eq_add, ← hy, add_neg_cancel_left]
    exact hyK
  · exact ⟨0, ⟨0, ⟨h0KW, hf0⟩, rfl⟩, by simp⟩
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨y, hyK, hy⟩ := hw.1
    change -p +ᵥ y = (w : V) at hy
    rw [vadd_eq_add] at hy
    change p +ᵥ (w : V) ∈ K
    rw [vadd_eq_add, ← hy, add_neg_cancel_left]
    exact hyK
  · rintro x hxK y hyK z ⟨_, ⟨w, hw, rfl⟩, hzw⟩ ⟨a, b, ha, hb, hab, hmix⟩
    have hxK₀ : (-p) +ᵥ x ∈ K₀ := ⟨x, hxK, rfl⟩
    have hyK₀ : (-p) +ᵥ y ∈ K₀ := ⟨y, hyK, rfl⟩
    let xW : W := ⟨(-p) +ᵥ x, hK₀_sub hxK₀⟩
    let yW : W := ⟨(-p) +ᵥ y, hK₀_sub hyK₀⟩
    have hcomb : a • xW + b • yW = w := Subtype.ext <| by
      have hz_eq : p + (w : V) = z := by simpa [vadd_eq_add] using hzw
      change a • ((-p) + x) + b • ((-p) + y) = (w : V)
      calc
        a • ((-p) + x) + b • ((-p) + y)
            = (a + b) • (-p) + (a • x + b • y) := by module
        _ = -p + z := by rw [hab, one_smul, hmix]
        _ = (w : V) := by rw [← hz_eq]; abel
    have hsum0 : a * f xW + b * f yW = 0 := by
      have := congrArg f hcomb
      simpa [map_add, map_smul, smul_eq_mul, hw.2] using this
    have hax0 : a * f xW = 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le (hf_le xW hxK₀),
        mul_nonpos_of_nonneg_of_nonpos hb.le (hf_le yW hyK₀)]
    have hfx0 : f xW = 0 := (mul_eq_zero.mp hax0).resolve_left ha.ne'
    dsimp only [F]
    rw [Set.mem_vadd_set]
    exact ⟨xW.1, ⟨xW, ⟨hxK₀, hfx0⟩, rfl⟩, by simp [xW, vadd_eq_add]⟩
  · have hW_eq : W = vectorSpan ℝ K := by dsimp only [W, K₀]; rw [vectorSpan_vadd]
    have hF_rank : Module.finrank ℝ (vectorSpan ℝ F) = Module.finrank ℝ (vectorSpan ℝ FW) := by
      dsimp only [F]
      rw [vectorSpan_vadd,
        show (W.subtype : W → V) '' FW = W.subtype.toAffineMap '' FW from rfl,
        ← AffineMap.map_vectorSpan]
      exact Submodule.finrank_map_subtype_eq W (vectorSpan ℝ FW)
    rw [hF_rank, ← hW_eq]
    have hFW_ker : vectorSpan ℝ FW ≤ LinearMap.ker f.toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp [LinearMap.mem_ker, hx.2, hy.2]
    have hker_lt : LinearMap.ker f.toLinearMap < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      obtain ⟨w₀, hw₀⟩ := hKW_int_ne
      have h0 : f w₀ = 0 :=
        LinearMap.mem_ker.mp (by rw [htop]; exact Submodule.mem_top)
      exact (hf_lt w₀ hw₀).ne (h0.trans hf0.symm)
    exact (Submodule.finrank_mono hFW_ker).trans_lt
      ((Submodule.finrank_lt_finrank_of_lt hker_lt).trans_eq (finrank_top ℝ W))

/-- Strong-induction Minkowski theorem in a finite-dimensional real normed space `V`. -/
private theorem convexHull_extremePoints_eq_normed
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty) :
    convexHull ℝ (K.extremePoints ℝ) = K := by
  suffices h : ∀ d : ℕ, ∀ L : Set V,
      IsCompact L → Convex ℝ L → L.Nonempty → Module.finrank ℝ (vectorSpan ℝ L) = d →
      convexHull ℝ (L.extremePoints ℝ) = L from
    h (Module.finrank ℝ (vectorSpan ℝ K)) K hKc hKv hKne rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro L hLc hLv hLne hLdim
    rcases Nat.eq_zero_or_pos d with rfl | _
    · obtain ⟨x₀, hx₀⟩ := hLne
      have hLeq : L = {x₀} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun y hy ↦ by
        have hsub : y - x₀ ∈ vectorSpan ℝ L := vsub_mem_vectorSpan ℝ hy hx₀
        rw [Submodule.finrank_eq_zero.mp hLdim, Submodule.mem_bot, sub_eq_zero] at hsub
        exact hsub⟩
      rw [hLeq, extremePoints_singleton, convexHull_singleton]
    · refine Set.Subset.antisymm (convexHull_min extremePoints_subset hLv) fun x hxL ↦ ?_
      by_cases hxext : x ∈ L.extremePoints ℝ
      · exact subset_convexHull ℝ _ hxext
      · rw [mem_extremePoints] at hxext; push Not at hxext
        obtain ⟨y, hyL, z, hzL, hxseg, hne⟩ := hxext hxL
        have hyz : y ≠ z := by
          rintro rfl; rw [openSegment_same, Set.mem_singleton_iff] at hxseg
          exact hne hxseg.symm hxseg.symm
        obtain ⟨u, v, hu, hv, huv, hxy⟩ := hxseg
        let φ : ℝ → V := fun t ↦ x + t • (z - y)
        let S : Set ℝ := φ ⁻¹' L
        have hφ_emb : Topology.IsClosedEmbedding φ := by
          have : φ = (fun w ↦ w + x) ∘ fun t : ℝ ↦ t • (z - y) := by ext t; simp [φ, add_comm]
          rw [this]
          exact (Homeomorph.addRight x).isClosedEmbedding.comp
            (isClosedEmbedding_smul_left (sub_ne_zero.mpr hyz.symm))
        have hSc : IsCompact S := hφ_emb.isCompact_preimage hLc
        have hmu : -v ∈ S := by
          change x + (-v) • (z - y) ∈ L
          have : x + (-v) • (z - y) = y := by
            rw [← hxy]
            calc
              (u • y + v • z) + (-v) • (z - y) = (u + v) • y := by module
              _ = y := by rw [huv, one_smul]
          rwa [this]
        have hpu : u ∈ S := by
          change x + u • (z - y) ∈ L
          have : x + u • (z - y) = z := by
            rw [← hxy]
            calc
              (u • y + v • z) + u • (z - y) = (u + v) • z := by module
              _ = z := by rw [huv, one_smul]
          rwa [this]
        obtain ⟨a, haS, ha_le⟩ := hSc.exists_isLeast ⟨0, by simpa [S, φ] using hxL⟩
        obtain ⟨b, hbS, hb_ge⟩ := hSc.exists_isGreatest ⟨0, by simpa [S, φ] using hxL⟩
        have ha_neg : a < 0 := (ha_le hmu).trans_lt (neg_lt_zero.mpr hv)
        have hb_pos : 0 < b := hu.trans_le (hb_ge hpu)
        have hp_out : ∀ ε : ℝ, 0 < ε → φ a + ε • (-(z - y)) ∉ L := fun ε hε hmem ↦ by
          have hmemS : a - ε ∈ S := by
            change φ (a - ε) ∈ L
            rwa [show φ (a - ε) = φ a + ε • (-(z - y)) by dsimp only [φ]; module]
          linarith [ha_le hmemS]
        have hq_out : ∀ ε : ℝ, 0 < ε → φ b + ε • (z - y) ∉ L := fun ε hε hmem ↦ by
          have hmemS : b + ε ∈ S := by
            change φ (b + ε) ∈ L
            rwa [show φ (b + ε) = φ b + ε • (z - y) by dsimp only [φ]; module]
          linarith [hb_ge hmemS]
        have hzy_span : z - y ∈ vectorSpan ℝ L := vsub_mem_vectorSpan ℝ hzL hyL
        obtain ⟨Fp, _, hpFp, hFp_c, hFp_v, hFp_ext, hFp_lt⟩ :=
          exists_extreme_subset_finrank_lt_of_ray_end hLc hLv haS (neg_mem hzy_span) hp_out
        obtain ⟨Fq, _, hqFq, hFq_c, hFq_v, hFq_ext, hFq_lt⟩ :=
          exists_extreme_subset_finrank_lt_of_ray_end hLc hLv hbS hzy_span hq_out
        have hp_hull : φ a ∈ convexHull ℝ (L.extremePoints ℝ) :=
          convexHull_mono hFp_ext.extremePoints_subset_extremePoints
            ((ih _ (hLdim ▸ hFp_lt) Fp hFp_c hFp_v ⟨φ a, hpFp⟩ rfl).symm ▸ hpFp)
        have hq_hull : φ b ∈ convexHull ℝ (L.extremePoints ℝ) :=
          convexHull_mono hFq_ext.extremePoints_subset_extremePoints
            ((ih _ (hLdim ▸ hFq_lt) Fq hFq_c hFq_v ⟨φ b, hqFq⟩ rfl).symm ▸ hqFq)
        have hba : 0 < b - a := sub_pos.mpr (ha_neg.trans hb_pos)
        let α : ℝ := b / (b - a)
        let β : ℝ := (-a) / (b - a)
        have hαβ : α + β = 1 := by
          dsimp only [α, β]; rw [← add_div, show b + -a = b - a by ring, div_self hba.ne']
        have hcoeff : α * a + β * b = 0 := by dsimp only [α, β]; field_simp; ring
        have hx_combo : α • φ a + β • φ b = x := by
          dsimp only [φ]
          calc
            α • (x + a • (z - y)) + β • (x + b • (z - y))
                = (α + β) • x + (α * a + β * b) • (z - y) := by module
            _ = x := by rw [hαβ, one_smul, hcoeff, zero_smul, add_zero]
        exact hx_combo ▸ (convex_convexHull ℝ (L.extremePoints ℝ)) hp_hull hq_hull
          (div_nonneg hb_pos.le hba.le) (div_nonneg (neg_pos.mpr ha_neg).le hba.le) hαβ

/-- **Minkowski's theorem**: every nonempty compact convex subset of a finite-dimensional real
Hausdorff topological vector space equals the convex hull of its extreme points. -/
theorem convexHull_extremePoints_eq_of_nonempty
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty) :
    convexHull ℝ (K.extremePoints ℝ) = K := by
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hrank : Module.finrank ℝ E = Module.finrank ℝ V := by simp [V]
  let e : E ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq hrank
  have hImg : convexHull ℝ ((e '' K).extremePoints ℝ) = e '' K :=
    convexHull_extremePoints_eq_normed (hKc.image e.continuous)
      (hKv.linear_image (e : E →ₗ[ℝ] V)) (hKne.image e)
  have hext : (e '' K).extremePoints ℝ = e '' K.extremePoints ℝ := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Set.mem_image, e.injective.eq_iff, exists_eq_right, mem_extremePoints]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun u hu v hv huv ↦ ?_⟩
      obtain ⟨a, b, ha, hb, hab, hmix⟩ := huv
      have huv' : e x ∈ openSegment ℝ (e u) (e v) :=
        ⟨a, b, ha, hb, hab, by rw [← map_smul, ← map_smul, ← map_add, hmix]⟩
      obtain ⟨hu', hv'⟩ := h (e u) ⟨u, hu, rfl⟩ (e v) ⟨v, hv, rfl⟩ huv'
      exact ⟨e.injective hu', e.injective hv'⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ ⟨a, b, ha, hb, hab, hmix⟩
      have huv' : x ∈ openSegment ℝ u v :=
        ⟨a, b, ha, hb, hab, e.injective (by rw [map_add, map_smul, map_smul, hmix])⟩
      obtain ⟨rfl, rfl⟩ := h u hu v hv huv'
      exact ⟨rfl, rfl⟩
  have hImg' : convexHull ℝ ((e : E →ₗ[ℝ] V) '' K.extremePoints ℝ) = (e : E →ₗ[ℝ] V) '' K := by
    simpa [hext] using hImg
  rw [← LinearMap.image_convexHull (e : E →ₗ[ℝ] V)] at hImg'
  exact Set.image_injective.mpr e.injective hImg'

/-- **Minkowski's theorem** (without nonemptiness hypothesis): every compact convex subset of a
finite-dimensional real Hausdorff topological vector space equals the convex hull of its extreme
points. -/
theorem convexHull_extremePoints_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hKc : IsCompact K) (hKv : Convex ℝ K) :
    convexHull ℝ (K.extremePoints ℝ) = K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · exact convexHull_extremePoints_eq_of_nonempty hKc hKv hKne

/-- **Minkowski's theorem** in `ℝ^n` (`EuclideanSpace ℝ (Fin n)`). -/
theorem convexHull_extremePoints_eq_euclidean {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty) :
    convexHull ℝ (K.extremePoints ℝ) = K :=
  convexHull_extremePoints_eq_of_nonempty hKc hKv hKne

end Minkowski

/-! ### Section 2.1 (cont.): Representing Probability Measures and Borel Support -/

section Representing

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  (X : Set E) [MeasurableSpace ↥X]

/-- A regular Borel probability measure `μ` on `X` represents `x ∈ E` if `ρ x = ∫ y : ↥X, ρ y.1 ∂μ`
for every continuous real-valued linear functional `ρ` on `E`. -/
def IsChoquetRepresenting (μ : Measure ↥X) (x : E) : Prop :=
  IsProbabilityMeasure μ ∧ μ.Regular ∧ ∀ ρ : E →L[ℝ] ℝ, ρ x = ∫ y : ↥X, ρ y.1 ∂μ

/-- Definitional unfolding of `MeasureTheory.IsChoquetRepresenting`. -/
theorem isChoquetRepresenting_def (μ : Measure ↥X) (x : E) :
    IsChoquetRepresenting X μ x =
      (IsProbabilityMeasure μ ∧ μ.Regular ∧ ∀ ρ : E →L[ℝ] ℝ, ρ x = ∫ y : ↥X, ρ y.1 ∂μ) := rfl

/-- Characterization of `MeasureTheory.IsChoquetRepresenting`. -/
@[simp, grind =]
theorem isChoquetRepresenting_iff {μ : Measure ↥X} {x : E} :
    IsChoquetRepresenting X μ x ↔
      IsProbabilityMeasure μ ∧ μ.Regular ∧ ∀ ρ : E →L[ℝ] ℝ, ρ x = ∫ y : ↥X, ρ y.1 ∂μ :=
  Iff.rfl

variable {X}

/-- Underlying probability measure instance for a representing measure. -/
theorem IsChoquetRepresenting.isProbabilityMeasure {μ : Measure ↥X} {x : E}
    (h : IsChoquetRepresenting X μ x) : IsProbabilityMeasure μ := h.1

/-- Regularity of a representing measure. -/
theorem IsChoquetRepresenting.regular {μ : Measure ↥X} {x : E}
    (h : IsChoquetRepresenting X μ x) : μ.Regular := h.2.1

/-- Integration identity for continuous linear functionals against a representing measure. -/
theorem IsChoquetRepresenting.integral_eq {μ : Measure ↥X} {x : E}
    (h : IsChoquetRepresenting X μ x) (ρ : E →L[ℝ] ℝ) :
    ρ x = ∫ y : ↥X, ρ y.1 ∂μ := h.2.2 ρ

end Representing

section Support

variable {α : Type*} [MeasurableSpace α]

/-- A measure `μ` on `α` is supported by `S : Set α` if `μ Sᶜ = 0`. -/
def IsSupportedBy (μ : Measure α) (S : Set α) : Prop :=
  μ Sᶜ = 0

/-- Definitional unfolding of `MeasureTheory.IsSupportedBy`. -/
theorem isSupportedBy_def (μ : Measure α) (S : Set α) :
    IsSupportedBy μ S = (μ Sᶜ = 0) := rfl

/-- Characterization of `MeasureTheory.IsSupportedBy`. -/
@[simp, grind =]
theorem isSupportedBy_iff {μ : Measure α} {S : Set α} :
    IsSupportedBy μ S ↔ μ Sᶜ = 0 := Iff.rfl

/-- Support of a measure is monotone under set inclusion. -/
theorem IsSupportedBy.mono {μ : Measure α} {S T : Set α} (hST : S ⊆ T)
    (hS : IsSupportedBy μ S) : IsSupportedBy μ T :=
  measure_mono_null (Set.compl_subset_compl.mpr hST) hS

end Support

/-! ### Section 2.2: Preliminary Results -/

/-- A continuous map from a compact metric space to a metric space is uniformly continuous. -/
theorem uniformContinuous_of_compact_metric
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) : UniformContinuous f :=
  CompactSpace.uniformContinuous_of_continuous hf

/-- For a compact metrizable space `X` and second-countable space `Y`, `C(X, Y)` is separable. -/
theorem separableSpace_of_compact_metrizable
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] :
    TopologicalSpace.SeparableSpace C(X, Y) :=
  inferInstance

/-- If `X` is a compact metric space, then `C(X, ℂ)` is separable. -/
theorem separableSpace_complex_of_compact_metric
    {X : Type*} [MetricSpace X] [CompactSpace X] :
    TopologicalSpace.SeparableSpace C(X, ℂ) :=
  inferInstance

/-- If `X` is a compact metric space, then `C(X, ℝ)` is separable. -/
theorem separableSpace_real_of_compact_metric
    {X : Type*} [MetricSpace X] [CompactSpace X] :
    TopologicalSpace.SeparableSpace C(X, ℝ) :=
  inferInstance

section AffineAndEnvelope

/-- A real-valued function `f` on `V` is affine on `C ⊆ V` if `C` is convex and `f` preserves
convex combinations of points in `C`. -/
def IsAffineOn {V : Type*} [AddCommMonoid V] [Module ℝ V] (C : Set V) (f : V → ℝ) : Prop :=
  Convex ℝ C ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) = a * f x + b * f y

/-- Definitional unfolding of `Convex.IsAffineOn`. -/
theorem isAffineOn_def {V : Type*} [AddCommMonoid V] [Module ℝ V] (C : Set V) (f : V → ℝ) :
    IsAffineOn C f = (Convex ℝ C ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃a b : ℝ⦄,
      0 ≤ a → 0 ≤ b → a + b = 1 → f (a • x + b • y) = a * f x + b * f y) := rfl

/-- Characterization of `Convex.IsAffineOn`. -/
@[simp, grind =]
theorem isAffineOn_iff {V : Type*} [AddCommMonoid V] [Module ℝ V] {C : Set V} {f : V → ℝ} :
    IsAffineOn C f ↔ Convex ℝ C ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃a b : ℝ⦄,
      0 ≤ a → 0 ≤ b → a + b = 1 → f (a • x + b • y) = a * f x + b * f y := Iff.rfl

/-- Characterization of `Convex.IsAffineOn` in terms of open-interval weights `λ ∈ (0, 1)`. -/
theorem isAffineOn_iff_Ioo {V : Type*} [AddCommMonoid V] [Module ℝ V] {C : Set V} {f : V → ℝ} :
    IsAffineOn C f ↔ Convex ℝ C ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄,
      t ∈ Set.Ioo (0 : ℝ) 1 → f (t • x + (1 - t) • y) = t * f x + (1 - t) * f y := by
  constructor
  · rintro ⟨hC, hf⟩
    exact ⟨hC, fun x hx y hy t ht ↦ hf hx hy ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)⟩
  · rintro ⟨hC, hf⟩
    refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simp [hb1]
    · rcases hb.eq_or_lt with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        simp [ha1]
      · rw [show b = 1 - a by linarith]
        exact hf hx hy ⟨ha_pos, by linarith⟩

/-- A function is affine on `C` if and only if it is both convex and concave on `C`. -/
theorem isAffineOn_iff_convexOn_and_concaveOn {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {C : Set V} {f : V → ℝ} :
    IsAffineOn C f ↔ ConvexOn ℝ C f ∧ ConcaveOn ℝ C f :=
  ⟨fun ⟨hC, hf⟩ ↦ (Convex.convexOn_and_concaveOn_iff hC).mpr fun _ hx _ hy _ _ ha hb hab ↦
      hf hx hy ha hb hab,
    fun h ↦ ⟨h.1.1, fun _ hx _ hy _ _ ha hb hab ↦
      (Convex.convexOn_and_concaveOn_iff h.1.1).mp h _ hx _ hy _ _ ha hb hab⟩⟩

private lemma concaveOn_iff_convexOn_neg {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {C : Set V} {f : V → ℝ} :
    ConcaveOn ℝ C f ↔ ConvexOn ℝ C (-f) :=
  ⟨fun h ↦ h.neg, fun h ↦ by simpa using h.neg⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The subspace `𝒜 ⊆ C(↥X, ℝ)` of continuous affine functions on `X ⊆ E`. -/
def continuousAffineSubspace (X : Set E) : Submodule ℝ C(↥X, ℝ) where
  carrier := {h : C(↥X, ℝ) | ∀ ⦃x y : ↥X⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∀ hmem : a • x.1 + b • y.1 ∈ X, h ⟨a • x.1 + b • y.1, hmem⟩ = a * h x + b * h y}
  zero_mem' := fun _ _ _ _ _ _ _ _ ↦ by simp
  add_mem' := fun {f g} hf hg x y a b ha hb hab hmem ↦ by
    simp only [ContinuousMap.add_apply, hf ha hb hab hmem, hg ha hb hab hmem]; ring
  smul_mem' := fun c {f} hf x y a b ha hb hab hmem ↦ by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, hf ha hb hab hmem]; ring

/-- Definitional unfolding of membership in `Convex.continuousAffineSubspace`. -/
theorem mem_continuousAffineSubspace_def (X : Set E) (h : C(↥X, ℝ)) :
    (h ∈ continuousAffineSubspace X) =
      (∀ ⦃x y : ↥X⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        ∀ hmem : a • x.1 + b • y.1 ∈ X, h ⟨a • x.1 + b • y.1, hmem⟩ = a * h x + b * h y) := rfl

/-- Membership characterization for `Convex.continuousAffineSubspace`. -/
@[simp, grind =]
theorem mem_continuousAffineSubspace_iff {X : Set E} {h : C(↥X, ℝ)} :
    h ∈ continuousAffineSubspace X ↔
      ∀ ⦃x y : ↥X⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        ∀ hmem : a • x.1 + b • y.1 ∈ X, h ⟨a • x.1 + b • y.1, hmem⟩ = a * h x + b * h y := Iff.rfl

/-- Constant functions belong to `Convex.continuousAffineSubspace`. -/
theorem const_mem_continuousAffineSubspace (X : Set E) (c : ℝ) :
    ContinuousMap.const ↥X c ∈ continuousAffineSubspace X := fun _ _ a b _ _ hab _ ↦ by
  simp only [ContinuousMap.const_apply]
  calc c = (a + b) * c := by rw [hab, one_mul]
    _ = a * c + b * c := add_mul a b c

/-- Restrictions of `ρ + const r` for `ρ : E →L[ℝ] ℝ` belong to
`Convex.continuousAffineSubspace`. -/
theorem continuousLinearMap_add_const_mem_continuousAffineSubspace
    (X : Set E) (ρ : E →L[ℝ] ℝ) (r : ℝ) :
    ⟨fun y : ↥X ↦ ρ y.1 + r,
      (ρ.continuous.comp continuous_subtype_val).add continuous_const⟩ ∈
      continuousAffineSubspace X := by
  intro x y a b _ _ hab _
  simp only [ContinuousMap.coe_mk, map_add, map_smul, smul_eq_mul]
  calc a * ρ x.1 + b * ρ y.1 + r = a * ρ x.1 + b * ρ y.1 + (a + b) * r := by rw [hab, one_mul]
    _ = a * (ρ x.1 + r) + b * (ρ y.1 + r) := by ring

/-- In a Hausdorff locally convex space, `Convex.continuousAffineSubspace` separates points of
`↥X`. -/
theorem continuousAffineSubspace_separatesPoints
    [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (X : Set E) {x y : ↥X} (hxy : x ≠ y) :
    ∃ h ∈ continuousAffineSubspace X, h x ≠ h y := by
  obtain ⟨ρ, hρ⟩ := geometric_hahn_banach_point_point (fun h ↦ hxy (Subtype.ext h))
  refine ⟨⟨fun z : ↥X ↦ ρ z.1 + 0,
    (ρ.continuous.comp continuous_subtype_val).add continuous_const⟩,
    continuousLinearMap_add_const_mem_continuousAffineSubspace X ρ 0, ?_⟩
  simpa using hρ.ne

/-- When `X` is convex, `h ∈ continuousAffineSubspace X` holds if and only if its zero extension
to `E` satisfies `Convex.IsAffineOn X`. -/
theorem mem_continuousAffineSubspace_iff_isAffineOn {X : Set E} (hX : Convex ℝ X)
    {h : C(↥X, ℝ)} :
    h ∈ continuousAffineSubspace X ↔ IsAffineOn X (Function.extend Subtype.val h 0) := by
  constructor
  · intro hh
    refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hmem := hX hx hy ha hb hab
    rw [Subtype.coe_injective.extend_apply h 0 ⟨x, hx⟩,
      Subtype.coe_injective.extend_apply h 0 ⟨y, hy⟩,
      Subtype.coe_injective.extend_apply h 0 ⟨a • x + b • y, hmem⟩]
    exact hh (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) ha hb hab hmem
  · intro ⟨_, hh⟩ x y a b ha hb hab hmem
    have := hh x.2 y.2 ha hb hab
    rwa [Subtype.coe_injective.extend_apply h 0 x, Subtype.coe_injective.extend_apply h 0 y,
      Subtype.coe_injective.extend_apply h 0 ⟨a • x.1 + b • y.1, hmem⟩] at this

/-- The **upper envelope** of `f : ↥X → ℝ`:
`upperEnvelope X f x = inf { h x | h ∈ continuousAffineSubspace X, f ≤ h }`. -/
noncomputable def upperEnvelope (X : Set E) (f : ↥X → ℝ) (x : ↥X) : ℝ :=
  sInf {y : ℝ | ∃ h ∈ continuousAffineSubspace X, (∀ z : ↥X, f z ≤ h z) ∧ h x = y}

/-- Definitional unfolding of `Convex.upperEnvelope`. -/
theorem upperEnvelope_def (X : Set E) (f : ↥X → ℝ) (x : ↥X) :
    upperEnvelope X f x =
      sInf {y : ℝ | ∃ h ∈ continuousAffineSubspace X, (∀ z : ↥X, f z ≤ h z) ∧ h x = y} := rfl

private lemma upperEnvelope_set_nonempty {X : Set E} {f : ↥X → ℝ}
    (hf : BddAbove (Set.range f)) (x : ↥X) :
    {y : ℝ | ∃ h ∈ continuousAffineSubspace X,
      (∀ z : ↥X, f z ≤ h z) ∧ h x = y}.Nonempty := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, ContinuousMap.const ↥X M, const_mem_continuousAffineSubspace X M,
    fun z ↦ hM ⟨z, rfl⟩, rfl⟩

private lemma upperEnvelope_set_bddBelow {X : Set E} (f : ↥X → ℝ) (x : ↥X) :
    BddBelow {y : ℝ | ∃ h ∈ continuousAffineSubspace X, (∀ z : ↥X, f z ≤ h z) ∧ h x = y} :=
  ⟨f x, fun _ ⟨_, _, hle, hy⟩ ↦ hy ▸ hle x⟩

/-- The upper envelope dominates `f`. -/
theorem le_upperEnvelope {X : Set E} {f : ↥X → ℝ} (hf : BddAbove (Set.range f)) (x : ↥X) :
    f x ≤ upperEnvelope X f x :=
  le_csInf (upperEnvelope_set_nonempty hf x) fun _ ⟨_, _, hle, hy⟩ ↦ hy ▸ hle x

/-- Any continuous affine majorant `h ≥ f` bounds the upper envelope from above. -/
theorem upperEnvelope_le_of_le {X : Set E} {f : ↥X → ℝ} {h : C(↥X, ℝ)}
    (hh : h ∈ continuousAffineSubspace X) (hle : ∀ z : ↥X, f z ≤ h z) (x : ↥X) :
    upperEnvelope X f x ≤ h x :=
  csInf_le (upperEnvelope_set_bddBelow f x) ⟨h, hh, hle, rfl⟩

/-- The upper envelope of a continuous affine function equals itself. -/
@[simp, grind =]
theorem upperEnvelope_of_mem_continuousAffineSubspace {X : Set E} {h : C(↥X, ℝ)}
    (hh : h ∈ continuousAffineSubspace X) :
    upperEnvelope X h = h := by
  ext x
  refine le_antisymm (upperEnvelope_le_of_le hh (fun _ ↦ le_rfl) x) ?_
  exact le_csInf ⟨h x, h, hh, fun _ ↦ le_rfl, rfl⟩ fun _ ⟨_, _, hle, hy⟩ ↦ hy ▸ hle x

/-- If `f` is bounded on `↥X`, then its upper envelope is bounded on `↥X`. -/
theorem isBounded_range_upperEnvelope {X : Set E} {f : ↥X → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) :
    Bornology.IsBounded (Set.range (upperEnvelope X f)) := by
  rw [isBounded_iff_bddBelow_bddAbove] at hf ⊢
  obtain ⟨m, hm⟩ := hf.1
  obtain ⟨M, hM⟩ := hf.2
  exact ⟨⟨m, Set.forall_mem_range.mpr fun x ↦ (hm ⟨x, rfl⟩).trans (le_upperEnvelope hf.2 x)⟩,
    ⟨M, Set.forall_mem_range.mpr fun x ↦
      upperEnvelope_le_of_le (const_mem_continuousAffineSubspace X M) (fun z ↦ hM ⟨z, rfl⟩) x⟩⟩

/-- The upper envelope of a bounded-above function on a convex set `X` is concave on `X`. -/
theorem upperEnvelope_concaveOn {X : Set E} (hX : Convex ℝ X) {f : ↥X → ℝ}
    (hf : BddAbove (Set.range f)) :
    ConcaveOn ℝ X (Function.extend Subtype.val (upperEnvelope X f) 0) := by
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem := hX hx hy ha hb hab
  rw [Subtype.coe_injective.extend_apply (upperEnvelope X f) 0 ⟨x, hx⟩,
    Subtype.coe_injective.extend_apply (upperEnvelope X f) 0 ⟨y, hy⟩,
    Subtype.coe_injective.extend_apply (upperEnvelope X f) 0 ⟨a • x + b • y, hmem⟩]
  refine le_csInf (upperEnvelope_set_nonempty hf ⟨a • x + b • y, hmem⟩) ?_
  rintro r ⟨h, hh, hle, rfl⟩
  rw [hh (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) ha hb hab hmem]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (upperEnvelope_le_of_le hh hle ⟨x, hx⟩) ha)
    (mul_le_mul_of_nonneg_left (upperEnvelope_le_of_le hh hle ⟨y, hy⟩) hb)

/-- The upper envelope of a bounded-above function is upper semicontinuous on `↥X`. -/
theorem upperSemicontinuous_upperEnvelope {X : Set E} {f : ↥X → ℝ}
    (hf : BddAbove (Set.range f)) :
    UpperSemicontinuous (upperEnvelope X f) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro r
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨y, ⟨h, hh, hle, rfl⟩, hyr⟩ :=
    (csInf_lt_iff (upperEnvelope_set_bddBelow f x) (upperEnvelope_set_nonempty hf x)).mp hx
  exact Filter.mem_of_superset ((isOpen_Iio.preimage h.continuous).mem_nhds hyr) fun z hz ↦
    (upperEnvelope_le_of_le hh hle z).trans_lt hz

/-- The upper envelope of a bounded-above function is Borel measurable on `↥X`. -/
theorem measurable_upperEnvelope {X : Set E} [MeasurableSpace ↥X] [OpensMeasurableSpace ↥X]
    {f : ↥X → ℝ} (hf : BddAbove (Set.range f)) :
    Measurable (upperEnvelope X f) :=
  (upperSemicontinuous_upperEnvelope hf).measurable

/-- Subadditivity of the upper envelope. -/
theorem upperEnvelope_add_le {X : Set E} {f g : ↥X → ℝ}
    (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g)) :
    upperEnvelope X (f + g) ≤ upperEnvelope X f + upperEnvelope X g := by
  intro x
  rw [Pi.add_apply, ← sub_le_iff_le_add]
  refine le_csInf (upperEnvelope_set_nonempty hf x) ?_
  rintro _ ⟨h₁, hh₁, hle₁, rfl⟩
  rw [sub_le_comm]
  refine le_csInf (upperEnvelope_set_nonempty hg x) ?_
  rintro _ ⟨h₂, hh₂, hle₂, rfl⟩
  rw [sub_le_iff_le_add, add_comm (h₂ x)]
  exact upperEnvelope_le_of_le ((continuousAffineSubspace X).add_mem hh₁ hh₂)
    (fun z ↦ add_le_add (hle₁ z) (hle₂ z)) x

/-- Positive homogeneity of the upper envelope. -/
theorem upperEnvelope_smul {X : Set E} {f : ↥X → ℝ} (hf : BddAbove (Set.range f))
    {α : ℝ} (hα : 0 ≤ α) :
    upperEnvelope X (α • f) = α • upperEnvelope X f := by
  ext x
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp only [zero_smul]
    rw [← ContinuousMap.coe_zero]
    exact congrFun (upperEnvelope_of_mem_continuousAffineSubspace
      (continuousAffineSubspace X).zero_mem) x
  · rw [Pi.smul_apply, smul_eq_mul]
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hα_pos]
      refine le_csInf (upperEnvelope_set_nonempty hf x) ?_
      rintro _ ⟨h, hh, hle, rfl⟩
      rw [div_le_iff₀' hα_pos]
      exact upperEnvelope_le_of_le ((continuousAffineSubspace X).smul_mem α hh)
        (fun z ↦ mul_le_mul_of_nonneg_left (hle z) hα_pos.le) x
    · refine le_csInf ?_ ?_
      · obtain ⟨M, hM⟩ := hf
        exact ⟨α * M, ContinuousMap.const ↥X (α * M), const_mem_continuousAffineSubspace X (α * M),
          fun z ↦ mul_le_mul_of_nonneg_left (hM ⟨z, rfl⟩) hα_pos.le, rfl⟩
      · rintro _ ⟨h, hh, hle, rfl⟩
        rw [mul_comm, ← le_div_iff₀ hα_pos, div_eq_inv_mul]
        refine (upperEnvelope_le_of_le ((continuousAffineSubspace X).smul_mem α⁻¹ hh) ?_ x).trans_eq
          (by simp)
        intro z
        have hz := hle z
        rw [Pi.smul_apply, smul_eq_mul] at hz
        simpa [ContinuousMap.smul_apply, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hα_pos,
          mul_comm α] using hz

/-- Translation invariance of the upper envelope by a continuous affine function. -/
theorem upperEnvelope_add_of_mem_continuousAffineSubspace {X : Set E} {f : ↥X → ℝ}
    (hf : BddAbove (Set.range f)) {g : C(↥X, ℝ)} (hg : g ∈ continuousAffineSubspace X) :
    upperEnvelope X (f + g) = upperEnvelope X f + g := by
  ext x
  rw [Pi.add_apply]
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf (upperEnvelope_set_nonempty hf x) ?_
    rintro _ ⟨h, hh, hle, rfl⟩
    rw [sub_le_iff_le_add]
    exact upperEnvelope_le_of_le ((continuousAffineSubspace X).add_mem hh hg)
      (fun z ↦ add_le_add (hle z) le_rfl) x
  · refine le_csInf ?_ ?_
    · obtain ⟨M, hM⟩ := hf
      exact ⟨M + g x, ContinuousMap.const ↥X M + g,
        (continuousAffineSubspace X).add_mem (const_mem_continuousAffineSubspace X M) hg,
        fun z ↦ add_le_add (hM ⟨z, rfl⟩) le_rfl, rfl⟩
    · rintro _ ⟨k, hk, hle, rfl⟩
      rw [← le_sub_iff_add_le]
      refine (upperEnvelope_le_of_le ((continuousAffineSubspace X).sub_mem hk hg) ?_ x).trans_eq rfl
      intro z
      have hz := hle z
      rw [Pi.add_apply] at hz
      simpa only [ContinuousMap.sub_apply] using le_sub_iff_add_le.mpr hz

/-- On a convex set `X` in a locally convex space, every bounded-above concave upper
semicontinuous function on `↥X` equals its upper envelope. -/
theorem upperEnvelope_eq_self {X : Set E} [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] (hX : Convex ℝ X) {f : ↥X → ℝ}
    (hf_bdd : BddAbove (Set.range f))
    (hf_conc : ConcaveOn ℝ X (Function.extend Subtype.val f 0))
    (hf_usc : UpperSemicontinuous f) :
    upperEnvelope X f = f := by
  ext x₀
  refine le_antisymm ?_ (le_upperEnvelope hf_bdd x₀)
  by_contra! hlt
  let K : Set (E × ℝ) := {p | ∃ hx : p.1 ∈ X, p.2 ≤ f ⟨p.1, hx⟩}
  have hK_conv : Convex ℝ K := by
    rintro ⟨x₁, r₁⟩ ⟨hx₁, hr₁⟩ ⟨x₂, r₂⟩ ⟨hx₂, hr₂⟩ a b ha hb hab
    have hmem := hX hx₁ hx₂ ha hb hab
    refine ⟨hmem, ?_⟩
    have hconc := hf_conc.2 hx₁ hx₂ ha hb hab
    rw [Subtype.coe_injective.extend_apply f 0 ⟨x₁, hx₁⟩,
      Subtype.coe_injective.extend_apply f 0 ⟨x₂, hx₂⟩,
      Subtype.coe_injective.extend_apply f 0 ⟨a • x₁ + b • x₂, hmem⟩] at hconc
    simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hr₁ ha)
      (mul_le_mul_of_nonneg_left hr₂ hb)).trans hconc
  let s : ℝ := (f x₀ + upperEnvelope X f x₀) / 2
  have hfs : f x₀ < s := by dsimp only [s]; linarith
  have hsu : s < upperEnvelope X f x₀ := by dsimp only [s]; linarith
  have hnot_mem : (x₀.1, upperEnvelope X f x₀) ∉ closure K := by
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (hf_usc.isOpen_preimage s)
    have hW_mem : (x₀.1, upperEnvelope X f x₀) ∈ U ×ˢ Set.Ioi s :=
      ⟨(show x₀ ∈ (Subtype.val : ↥X → E) ⁻¹' U by rw [hU_eq]; exact hfs), hsu⟩
    intro hcl
    obtain ⟨⟨x, r⟩, ⟨hxU, hrs⟩, ⟨hxX, hrK⟩⟩ :=
      mem_closure_iff.mp hcl (U ×ˢ Set.Ioi s) (hU_open.prod isOpen_Ioi) hW_mem
    have hxs : f ⟨x, hxX⟩ < s := by
      have : (⟨x, hxX⟩ : ↥X) ∈ (Subtype.val : ↥X → E) ⁻¹' U := hxU
      rwa [hU_eq] at this
    exact (lt_trans hxs hrs).not_ge hrK
  obtain ⟨ρ, c, hρK, hc⟩ :=
    geometric_hahn_banach_closed_point hK_conv.closure isClosed_closure hnot_mem
  have hρ_lt : ρ (x₀.1, f x₀) < ρ (x₀.1, upperEnvelope X f x₀) :=
    (hρK (x₀.1, f x₀) (subset_closure ⟨x₀.2, le_rfl⟩)).trans hc
  have hdiff_eq : (x₀.1, upperEnvelope X f x₀) - (x₀.1, f x₀) =
      (upperEnvelope X f x₀ - f x₀) • ((0 : E), (1 : ℝ)) := by ext <;> simp
  have hρ01_pos : 0 < ρ (0, 1) := by
    have hsub : 0 < ρ (x₀.1, upperEnvelope X f x₀) - ρ (x₀.1, f x₀) := sub_pos.mpr hρ_lt
    rw [← map_sub, hdiff_eq, map_smul, smul_eq_mul] at hsub
    exact pos_of_mul_pos_right hsub (sub_pos.mpr hlt).le
  let h : C(↥X, ℝ) := ⟨fun x ↦ (c - ρ (x.1, 0)) / ρ (0, 1), by fun_prop⟩
  have hh_aff : h ∈ continuousAffineSubspace X := fun x y a b _ _ hab _ ↦ by
    simp only [h, ContinuousMap.coe_mk]
    have hlin : ρ (a • x.1 + b • y.1, 0) = a * ρ (x.1, 0) + b * ρ (y.1, 0) := by
      have : (a • x.1 + b • y.1, (0 : ℝ)) = a • (x.1, (0 : ℝ)) + b • (y.1, (0 : ℝ)) := by
        ext <;> simp
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hlin]
    have hnum : c - (a * ρ (x.1, 0) + b * ρ (y.1, 0)) =
        a * (c - ρ (x.1, 0)) + b * (c - ρ (y.1, 0)) := by
      calc c - (a * ρ (x.1, 0) + b * ρ (y.1, 0))
          = (a + b) * c - (a * ρ (x.1, 0) + b * ρ (y.1, 0)) := by rw [hab, one_mul]
        _ = a * (c - ρ (x.1, 0)) + b * (c - ρ (y.1, 0)) := by ring
    rw [hnum, add_div, mul_div_assoc, mul_div_assoc]
  have hh_ge : ∀ x : ↥X, f x ≤ h x := fun x ↦ by
    have hltK := hρK (x.1, f x) (subset_closure ⟨x.2, le_rfl⟩)
    have hsplit : (x.1, f x) = (x.1, (0 : ℝ)) + f x • ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul] at hltK
    exact (lt_div_iff₀ hρ01_pos).mpr (by linarith) |>.le
  have hle_env : upperEnvelope X f x₀ ≤ h x₀ := upperEnvelope_le_of_le hh_aff hh_ge x₀
  have hsplit_env : (x₀.1, upperEnvelope X f x₀) =
      (x₀.1, (0 : ℝ)) + upperEnvelope X f x₀ • ((0 : E), (1 : ℝ)) := by ext <;> simp
  rw [hsplit_env, map_add, map_smul, smul_eq_mul] at hc
  have hgt_env : h x₀ < upperEnvelope X f x₀ := by
    dsimp only [h, ContinuousMap.coe_mk]; rw [div_lt_iff₀ hρ01_pos]; linarith
  exact hgt_env.not_ge hle_env

end AffineAndEnvelope

/-! ### Section 2.3: Strictly Convex Functions, Borel Extreme Points, and Choquet's Theorem -/

section StrictlyConvex

private lemma strict_convex_sq_weighted_diff {a b u v : ℝ} (hab : a + b = 1) :
    a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
  calc
    a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = a * (a + b) * u ^ 2 + b * (a + b) * v ^ 2 - (a * u + b * v) ^ 2 := by
          rw [hab, mul_one, mul_one]
    _ = a * b * (u - v) ^ 2 := by ring

/-- Characterization of strict convexity on `X` for the zero extension of `f : ↥X → ℝ`. -/
theorem strictConvexOn_extend_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {f : ↥X → ℝ} :
    StrictConvexOn ℝ X (Function.extend Subtype.val f 0) ↔
      Convex ℝ X ∧ ∀ ⦃x y : ↥X⦄, x ≠ y → ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
        ∀ hmem : a • x.1 + b • y.1 ∈ X, f ⟨a • x.1 + b • y.1, hmem⟩ < a * f x + b * f y := by
  constructor
  · rintro ⟨hX, hf⟩
    refine ⟨hX, fun x y hxy a b ha hb hab hmem ↦ ?_⟩
    have hlt := hf x.2 y.2 (fun h ↦ hxy (Subtype.ext h)) ha hb hab
    rwa [Subtype.coe_injective.extend_apply f 0 x, Subtype.coe_injective.extend_apply f 0 y,
      Subtype.coe_injective.extend_apply f 0 ⟨a • x.1 + b • y.1, hmem⟩, smul_eq_mul,
      smul_eq_mul] at hlt
  · rintro ⟨hX, hf⟩
    refine ⟨hX, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hmem := hX hx hy ha.le hb.le hab
    rw [Subtype.coe_injective.extend_apply f 0 ⟨x, hx⟩,
      Subtype.coe_injective.extend_apply f 0 ⟨y, hy⟩,
      Subtype.coe_injective.extend_apply f 0 ⟨a • x + b • y, hmem⟩, smul_eq_mul, smul_eq_mul]
    exact hf (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (fun h ↦ hxy (congrArg Subtype.val h)) ha hb hab hmem

/-- On a metrizable compact convex subset `X` of a Hausdorff locally convex space `E`, there
exists a continuous strictly convex function `f : C(↥X, ℝ)`. -/
theorem exists_continuous_strictConvexOn
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {X : Set E} [TopologicalSpace.MetrizableSpace ↥X]
    (hXc : IsCompact X) (hXv : Convex ℝ X) :
    ∃ f : C(↥X, ℝ), StrictConvexOn ℝ X (Function.extend Subtype.val f 0) := by
  classical
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hXc
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact ⟨0, convex_empty, fun x hx ↦ (Set.notMem_empty x hx).elim⟩
  · have : Nonempty ↥X := hXne.to_subtype
    let B : Set C(↥X, ℝ) := {h : C(↥X, ℝ) | h ∈ continuousAffineSubspace X ∧ ‖h‖ ≤ 1}
    obtain ⟨D, hDB, hDc, hDdense⟩ :=
      (TopologicalSpace.IsSeparable.of_subtype B).exists_countable_dense_subset
    have hDne : D.Nonempty := by
      by_contra hDe
      rw [Set.not_nonempty_iff_eq_empty] at hDe
      have h0B : (0 : C(↥X, ℝ)) ∈ B := ⟨(continuousAffineSubspace X).zero_mem, by simp⟩
      simpa [hDe] using hDdense h0B
    obtain ⟨g, hg⟩ := hDc.exists_eq_range hDne
    have hgB : ∀ n : ℕ, g n ∈ B := fun n ↦ hDB (hg ▸ Set.mem_range_self n)
    let term : ℕ → C(↥X, ℝ) := fun n ↦ ((1 / 2 : ℝ) ^ (n + 1)) • (g n) ^ 2
    have hsum_geom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      summable_geometric_two.comp_injective Nat.succ_injective
    have hsum_term : Summable term := Summable.of_norm_bounded hsum_geom fun n ↦ by
      dsimp only [term]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (by positivity) ((ContinuousMap.norm_le _ zero_le_one).mpr
        fun y ↦ ?_)
      have hgy : |g n y| ≤ 1 := by
        simpa [Real.norm_eq_abs] using ((g n).norm_coe_le_norm y).trans (hgB n).2
      rw [ContinuousMap.coe_pow, Pi.pow_apply, Real.norm_eq_abs, abs_sq, ← sq_abs]
      nlinarith [abs_nonneg (g n y)]
    let f : C(↥X, ℝ) := ∑' n : ℕ, term n
    have hf_apply : ∀ y : ↥X, f y = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (g n y) ^ 2 := fun y ↦ by
      let ev : C(↥X, ℝ) →L[ℝ] ℝ :=
        { toFun := fun h ↦ h y
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := continuous_eval_const y }
      change ev (∑' n : ℕ, term n) = _
      rw [ev.map_tsum hsum_term]
      exact tsum_congr fun n ↦ by dsimp [ev, term]
    have hsum_y : ∀ y : ↥X, Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (g n y) ^ 2) :=
      fun y ↦ Summable.of_norm_bounded hsum_geom fun n ↦ by
        have hgy : |g n y| ≤ 1 := by
          simpa [Real.norm_eq_abs] using ((g n).norm_coe_le_norm y).trans (hgB n).2
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_sq, ← sq_abs]
        exact mul_le_of_le_one_right (by positivity) (by nlinarith [abs_nonneg (g n y)])
    refine ⟨f, hXv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hmem := hXv hx hy ha.le hb.le hab
    rw [Subtype.coe_injective.extend_apply f 0 ⟨x, hx⟩,
      Subtype.coe_injective.extend_apply f 0 ⟨y, hy⟩,
      Subtype.coe_injective.extend_apply f 0 ⟨a • x + b • y, hmem⟩]
    let x' : ↥X := ⟨x, hx⟩
    let y' : ↥X := ⟨y, hy⟩
    let m' : ↥X := ⟨a • x + b • y, hmem⟩
    obtain ⟨ρ, hρ_lt⟩ := geometric_hahn_banach_point_point hxy
    let h₀ : C(↥X, ℝ) := ⟨fun z ↦ ρ z.1, ρ.continuous.comp continuous_subtype_val⟩
    let c : ℝ := max ‖h₀‖ 1
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right ‖h₀‖ 1)
    let h : C(↥X, ℝ) := c⁻¹ • h₀
    have hh_aff : h ∈ continuousAffineSubspace X :=
      (continuousAffineSubspace X).smul_mem _ (by
        simp [h₀])
    have hh_norm : ‖h‖ ≤ 1 := by
      dsimp only [h]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      exact inv_mul_le_one_of_le₀ (le_max_left ‖h₀‖ 1) hc_pos.le
    have hh_diff : h x' ≠ h y' := fun heq ↦ hρ_lt.ne <| by
      change h₀ x' = h₀ y'
      have := congrArg (c * ·) heq
      simpa [h, ContinuousMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc_pos.ne'] using this
    let δ : ℝ := |h x' - h y'| / 3
    have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hh_diff)) (by norm_num)
    obtain ⟨_, ⟨i, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (hg ▸ hDdense ⟨hh_aff, hh_norm⟩) δ hδ
    have hx_dist : |h x' - g i x'| < δ := by
      simpa [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist x').trans_lt hdist
    have hy_dist : |g i y' - h y'| < δ := by
      simpa [Real.dist_eq, abs_sub_comm] using (ContinuousMap.dist_apply_le_dist y').trans_lt hdist
    have hgi_ne : g i x' ≠ g i y' := fun heq ↦ by
      have h1 := abs_sub_le (h x') (g i x') (h y')
      rw [heq] at h1 hx_dist
      dsimp only [δ] at hx_dist hy_dist
      linarith [abs_nonneg (h x' - h y')]
    have hterm_le : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (g n m') ^ 2 ≤
        (1 / 2 : ℝ) ^ (n + 1) * (a * (g n x') ^ 2 + b * (g n y') ^ 2) := fun n ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [(hgB n).1 (x := x') (y := y') ha.le hb.le hab hmem]
      have hid := strict_convex_sq_weighted_diff (u := g n x') (v := g n y') hab
      have hsq_nn : 0 ≤ a * b * (g n x' - g n y') ^ 2 := by positivity
      linarith
    have hterm_lt : (1 / 2 : ℝ) ^ (i + 1) * (g i m') ^ 2 <
        (1 / 2 : ℝ) ^ (i + 1) * (a * (g i x') ^ 2 + b * (g i y') ^ 2) := by
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      rw [(hgB i).1 (x := x') (y := y') ha.le hb.le hab hmem]
      have hid := strict_convex_sq_weighted_diff (u := g i x') (v := g i y') hab
      have hsq_pos : 0 < a * b * (g i x' - g i y') ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hgi_ne))
      linarith
    have hsplit : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (a * (g n x') ^ 2 + b * (g n y') ^ 2)) =
        (fun n : ℕ ↦ a * ((1 / 2 : ℝ) ^ (n + 1) * (g n x') ^ 2) +
          b * ((1 / 2 : ℝ) ^ (n + 1) * (g n y') ^ 2)) := by ext n; ring
    have hsum_rhs : Summable
        (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (a * (g n x') ^ 2 + b * (g n y') ^ 2)) :=
      hsplit ▸ ((hsum_y x').mul_left a).add ((hsum_y y').mul_left b)
    rw [hf_apply m', hf_apply x', hf_apply y', smul_eq_mul, smul_eq_mul]
    refine ((hsum_y m').tsum_lt_tsum hterm_le hterm_lt hsum_rhs).trans_eq ?_
    rw [hsplit, Summable.tsum_add ((hsum_y x').mul_left a) ((hsum_y y').mul_left b),
      tsum_mul_left, tsum_mul_left]

end StrictlyConvex

section BorelExtreme

/-- If `X` is a metrizable compact convex subset of a real topological vector space `E`, then the
set of extreme points of `X` (viewed in `↥X`) is Borel measurable. -/
theorem measurableSet_extremePoints_subtype
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {X : Set E} [TopologicalSpace.MetrizableSpace ↥X] [MeasurableSpace ↥X] [BorelSpace ↥X]
    (hXc : IsCompact X) (hXv : Convex ℝ X) :
    MeasurableSet {y : ↥X | y.1 ∈ X.extremePoints ℝ} := by
  let : MetricSpace ↥X := TopologicalSpace.metrizableSpaceMetric ↥X
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hXc
  let mid : ↥X × ↥X → ↥X := fun p ↦
    ⟨(1 / 2 : ℝ) • p.1.1 + (1 / 2 : ℝ) • p.2.1,
      hXv p.1.2 p.2.2 (by norm_num) (by norm_num) (by norm_num)⟩
  have hmid_cont : Continuous mid := Continuous.subtype_mk
    ((continuous_const.smul (continuous_subtype_val.comp continuous_fst)).add
      (continuous_const.smul (continuous_subtype_val.comp continuous_snd))) _
  let K : ℕ → Set (↥X × ↥X) := fun n ↦ {p : ↥X × ↥X | (1 : ℝ) / (n + 1) ≤ dist p.1 p.2}
  let F : ℕ → Set ↥X := fun n ↦ mid '' K n
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
    ((isCompact_univ.of_isClosed_subset
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
      (Set.subset_univ _)).image hmid_cont).isClosed
  have hcompl : {y : ↥X | y.1 ∈ X.extremePoints ℝ}ᶜ = ⋃ n : ℕ, F n := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, F, Set.mem_image, K]
    constructor
    · intro hx
      rw [mem_extremePoints] at hx; push Not at hx
      obtain ⟨y, hyX, z, hzX, hseg, hne⟩ := hx x.2
      have hyz : y ≠ z := by
        rintro rfl; rw [openSegment_same, Set.mem_singleton_iff] at hseg
        exact hne hseg.symm hseg.symm
      obtain ⟨a, b, ha, hb, hab, hmix⟩ := hseg
      let ε : ℝ := min a b
      have hε : 0 < ε := lt_min ha hb
      let p₁ : ↥X := ⟨(a + ε) • y + (b - ε) • z,
        hXv hyX hzX (by linarith) (sub_nonneg.mpr (min_le_right a b)) (by linarith)⟩
      let q₁ : ↥X := ⟨(a - ε) • y + (b + ε) • z,
        hXv hyX hzX (sub_nonneg.mpr (min_le_left a b)) (by linarith) (by linarith)⟩
      have hpq_ne : p₁ ≠ q₁ := fun heq ↦ by
        have hdiff : p₁.1 - q₁.1 = (2 * ε) • (y - z) := by dsimp only [p₁, q₁]; module
        rw [congrArg Subtype.val heq, sub_self] at hdiff
        rcases smul_eq_zero.mp hdiff.symm with h2ε | hyz0
        · linarith
        · exact hyz (sub_eq_zero.mp hyz0)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hpq_ne)
      refine ⟨n, (p₁, q₁), hn.le, Subtype.ext ?_⟩
      change (1 / 2 : ℝ) • p₁.1 + (1 / 2 : ℝ) • q₁.1 = x.1
      dsimp only [p₁, q₁]
      rw [← hmix]; module
    · rintro ⟨n, ⟨p, q⟩, hdist, hmid_eq⟩ hmem
      have hpq_ne : p ≠ q := fun heq ↦ by
        have h0 : dist p q = 0 := by rw [heq, dist_self]
        have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
        linarith
      have hopen : x.1 ∈ openSegment ℝ p.1 q.1 :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, congrArg Subtype.val hmid_eq⟩
      obtain ⟨hp_eq, hq_eq⟩ := (mem_extremePoints.mp hmem).2 p.1 p.2 q.1 q.2 hopen
      exact hpq_ne (Subtype.ext (hp_eq.trans hq_eq.symm))
  exact MeasurableSet.of_compl
    (hcompl ▸ MeasurableSet.iUnion fun n ↦ (hF_closed n).measurableSet)

end BorelExtreme

section ChoquetTheorem

private lemma choquet_exists_positive_functional
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {X : Set E} (hXc : IsCompact X) (hXv : Convex ℝ X) (x₀' : ↥X) (f : C(↥X, ℝ))
    (hf_conv : ConvexOn ℝ X (Function.extend Subtype.val f 0)) :
    ∃ ρτ : C(↥X, ℝ) →ₗ[ℝ] ℝ,
      (∀ g : C(↥X, ℝ), (∀ y, 0 ≤ g y) → 0 ≤ ρτ g) ∧
      (∀ h ∈ continuousAffineSubspace X, ρτ h = h x₀') ∧
      ρτ f = upperEnvelope X f x₀' ∧
      ∀ g : C(↥X, ℝ), ρτ g ≤ upperEnvelope X g x₀' := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hXc
  have hbdd : ∀ g : C(↥X, ℝ), BddAbove (Set.range g) := fun g ↦
    ⟨‖g‖, Set.forall_mem_range.mpr fun y ↦ g.apply_le_norm y⟩
  let φ : C(↥X, ℝ) → ℝ := fun g ↦ upperEnvelope X g x₀'
  have hφ_hom : ∀ c : ℝ, 0 < c → ∀ g : C(↥X, ℝ), φ (c • g) = c * φ g := fun c hc g ↦ by
    dsimp only [φ]
    rw [ContinuousMap.coe_smul]
    simpa only [Pi.smul_apply, smul_eq_mul] using
      congrFun (upperEnvelope_smul (hbdd g) hc.le) x₀'
  let S : Submodule ℝ C(↥X, ℝ) := continuousAffineSubspace X ⊔ Submodule.span ℝ {f}
  have hdecomp : ∀ g : S, ∃ h ∈ continuousAffineSubspace X, ∃ r : ℝ, h + r • f = g.1 := fun g ↦ by
    obtain ⟨h, hh, k, hk, hsum⟩ := Submodule.mem_sup.mp g.2
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hk
    exact ⟨h, hh, r, by rw [hr, hsum]⟩
  have hτ_unique : ∀ {h₁ h₂ : C(↥X, ℝ)} {r₁ r₂ : ℝ},
      h₁ ∈ continuousAffineSubspace X → h₂ ∈ continuousAffineSubspace X →
      h₁ + r₁ • f = h₂ + r₂ • f →
      h₁ x₀' + r₁ * upperEnvelope X f x₀' = h₂ x₀' + r₂ * upperEnvelope X f x₀' := by
    intro h₁ h₂ r₁ r₂ hh₁ hh₂ heq
    rcases eq_or_ne r₁ r₂ with rfl | hrne
    · rw [add_right_cancel heq]
    · have hsub : (r₁ - r₂) • f = h₂ - h₁ := by
        calc (r₁ - r₂) • f = (h₁ + r₁ • f) - (h₁ + r₂ • f) := by module
          _ = (h₂ + r₂ • f) - (h₁ + r₂ • f) := by rw [heq]
          _ = h₂ - h₁ := by module
      have hfeq : f = (r₁ - r₂)⁻¹ • (h₂ - h₁) := by
        rw [← hsub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hrne), one_smul]
      have hf_aff : f ∈ continuousAffineSubspace X :=
        hfeq ▸ (continuousAffineSubspace X).smul_mem _
          ((continuousAffineSubspace X).sub_mem hh₂ hh₁)
      have hff : upperEnvelope X f x₀' = f x₀' :=
        congrFun (upperEnvelope_of_mem_continuousAffineSubspace hf_aff) x₀'
      have heval := congrArg (fun k : C(↥X, ℝ) ↦ k x₀') heq
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at heval
      rwa [hff]
  let τ_fun : S → ℝ := fun g ↦
    let h := (hdecomp g).choose
    let r := (hdecomp g).choose_spec.2.choose
    h x₀' + r * upperEnvelope X f x₀'
  have hτ_spec : ∀ (g : S) {h : C(↥X, ℝ)} {r : ℝ},
      h ∈ continuousAffineSubspace X → h + r • f = g.1 →
      τ_fun g = h x₀' + r * upperEnvelope X f x₀' := fun g h r hh heq ↦
    hτ_unique (hdecomp g).choose_spec.1 hh
      ((hdecomp g).choose_spec.2.choose_spec.trans heq.symm)
  let τ : C(↥X, ℝ) →ₗ.[ℝ] ℝ :=
    ⟨S, { toFun := τ_fun
          map_add' := fun g₁ g₂ ↦ by
            obtain ⟨h₁, hh₁, r₁, heq₁⟩ := hdecomp g₁
            obtain ⟨h₂, hh₂, r₂, heq₂⟩ := hdecomp g₂
            have hsum : (h₁ + h₂) + (r₁ + r₂) • f = (g₁ + g₂).1 := by
              change _ = g₁.1 + g₂.1; rw [← heq₁, ← heq₂]; module
            rw [hτ_spec g₁ hh₁ heq₁, hτ_spec g₂ hh₂ heq₂,
              hτ_spec (g₁ + g₂) (r := r₁ + r₂) ((continuousAffineSubspace X).add_mem hh₁ hh₂) hsum]
            simp only [ContinuousMap.add_apply]; ring
          map_smul' := fun c g ↦ by
            obtain ⟨h, hh, r, heq⟩ := hdecomp g
            have hsm : (c • h) + (c * r) • f = (c • g).1 := by
              change _ = c • g.1; rw [← heq]; module
            rw [hτ_spec g hh heq, RingHom.id_apply, smul_eq_mul,
              hτ_spec (c • g) (r := c * r) ((continuousAffineSubspace X).smul_mem c hh) hsm]
            simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring }⟩
  have hτ_le : ∀ g : τ.domain, τ g ≤ φ g.1 := fun g ↦ by
    obtain ⟨h, hh, r, heq⟩ := hdecomp g
    change τ_fun g ≤ upperEnvelope X g.1 x₀'
    rw [hτ_spec g hh heq, ← heq]
    have htr : upperEnvelope X (⇑(h + r • f)) x₀' =
        upperEnvelope X (⇑(r • f)) x₀' + h x₀' := by
      have hfun : (⇑(h + r • f) : ↥X → ℝ) = ⇑(r • f) + ⇑h := by ext z; simp [add_comm]
      rw [hfun]
      exact congrFun (upperEnvelope_add_of_mem_continuousAffineSubspace (hbdd (r • f)) hh) x₀'
    rw [htr]
    rcases le_or_gt 0 r with hr | hr
    · have hsm : upperEnvelope X (⇑(r • f)) x₀' = r * upperEnvelope X f x₀' := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun (upperEnvelope_smul (hbdd f) hr) x₀'
      rw [hsm]; linarith
    · have hrf_conc : ConcaveOn ℝ X (Function.extend Subtype.val ⇑(r • f) 0) := by
        rw [concaveOn_iff_convexOn_neg]
        have hneg : -(Function.extend Subtype.val ⇑(r • f) 0) =
            (-r) • Function.extend Subtype.val f 0 := by
          ext z; by_cases hz : z ∈ X
          · simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
            rw [Subtype.coe_injective.extend_apply ⇑(r • f) 0 ⟨z, hz⟩,
              Subtype.coe_injective.extend_apply ⇑f 0 ⟨z, hz⟩,
              ContinuousMap.smul_apply, smul_eq_mul]
            ring
          · simp [Function.extend_apply', hz]
        exact hneg ▸ hf_conv.smul (neg_pos.mpr hr).le
      have hrf_x₀ : upperEnvelope X (⇑(r • f)) x₀' = r * f x₀' := by
        have := congrFun (upperEnvelope_eq_self hXv (hbdd (r • f)) hrf_conc
          (r • f).continuous.upperSemicontinuous) x₀'
        simpa [ContinuousMap.smul_apply, smul_eq_mul] using this
      have hmul : r * upperEnvelope X f x₀' ≤ r * f x₀' :=
        mul_le_mul_of_nonpos_left (le_upperEnvelope (hbdd f) x₀') hr.le
      linarith
  obtain ⟨ρτ, hρτ_ext, hρτ_le⟩ :=
    exists_extension_of_le_sublinear τ φ hφ_hom
      (fun g₁ g₂ ↦ upperEnvelope_add_le (hbdd g₁) (hbdd g₂) x₀') hτ_le
  refine ⟨ρτ, ?_, ?_, ?_, hρτ_le⟩
  · intro g hg
    have hng : upperEnvelope X (-g) x₀' ≤ 0 :=
      upperEnvelope_le_of_le (continuousAffineSubspace X).zero_mem (fun z ↦ by simpa using hg z) x₀'
    have hle0 : ρτ (-g) ≤ 0 := (hρτ_le (-g)).trans hng
    rwa [map_neg, neg_nonpos] at hle0
  · intro h hh
    have hmem : h ∈ τ.domain := Submodule.mem_sup_left hh
    change _ = h x₀'
    exact (hρτ_ext ⟨h, hmem⟩).trans (by
      change τ_fun ⟨h, hmem⟩ = h x₀'
      simpa using hτ_spec ⟨h, hmem⟩ hh (by simp : h + (0 : ℝ) • f = h))
  · have hmem : f ∈ τ.domain := Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)
    exact (hρτ_ext ⟨f, hmem⟩).trans (by
      change τ_fun ⟨f, hmem⟩ = upperEnvelope X f x₀'
      simpa using hτ_spec ⟨f, hmem⟩ (continuousAffineSubspace X).zero_mem
        (by simp : (0 : C(↥X, ℝ)) + (1 : ℝ) • f = f))

/-- **Choquet's theorem**: suppose `X` is a metrizable compact convex subset of a Hausdorff
locally convex topological vector space `E`, and `x₀ ∈ X`. Then there exists a regular Borel
probability measure `μ` on `↥X` which represents `x₀` and is supported by the extreme points
of `X`. -/
theorem choquet_theorem
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {X : Set E} [TopologicalSpace.MetrizableSpace ↥X] [MeasurableSpace ↥X] [BorelSpace ↥X]
    (hXc : IsCompact X) (hXv : Convex ℝ X) {x₀ : E} (hx₀ : x₀ ∈ X) :
    ∃ μ : Measure ↥X, IsChoquetRepresenting X μ x₀ ∧
      IsSupportedBy μ {y : ↥X | y.1 ∈ X.extremePoints ℝ} := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hXc
  let x₀' : ↥X := ⟨x₀, hx₀⟩
  obtain ⟨f, hf_strict⟩ := exists_continuous_strictConvexOn hXc hXv
  obtain ⟨ρτ, hρτ_nonneg, hτ_aff, hρτ_f, _⟩ :=
    choquet_exists_positive_functional hXc hXv x₀' f hf_strict.convexOn
  have hbdd : ∀ g : C(↥X, ℝ), BddAbove (Set.range g) := fun g ↦
    ⟨‖g‖, Set.forall_mem_range.mpr fun y ↦ g.apply_le_norm y⟩
  let Λ : C_c(↥X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g ↦ ρτ g.toContinuousMap
      map_add' := fun g₁ g₂ ↦ map_add ρτ g₁.toContinuousMap g₂.toContinuousMap
      map_smul' := fun c g ↦ map_smul ρτ c g.toContinuousMap
      monotone' := fun g₁ g₂ hle ↦ by
        have hsub : 0 ≤ ρτ (g₂.toContinuousMap - g₁.toContinuousMap) :=
          hρτ_nonneg _ fun y ↦ sub_nonneg.mpr (hle y)
        rwa [map_sub, sub_nonneg] at hsub }
  let μ : Measure ↥X := RealRMK.rieszMeasure Λ
  have hμ_reg : μ.Regular := RealRMK.regular_rieszMeasure Λ
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨(ENNReal.toReal_eq_one_iff (μ Set.univ)).mp ?_⟩
    let oneC : C_c(↥X, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
    have hint1 : ∫ y : ↥X, (1 : ℝ) ∂μ = 1 := by
      calc ∫ y : ↥X, (1 : ℝ) ∂μ = Λ oneC := RealRMK.integral_rieszMeasure Λ oneC
        _ = ρτ 1 := rfl
        _ = (1 : C(↥X, ℝ)) x₀' := hτ_aff 1 (const_mem_continuousAffineSubspace X 1)
        _ = 1 := rfl
    simpa [measureReal_def] using hint1
  have hμ_rep : IsChoquetRepresenting X μ x₀ := by
    refine ⟨hμ_prob, hμ_reg, fun σ ↦ ?_⟩
    let σX : C(↥X, ℝ) := ⟨fun y ↦ σ y.1, σ.continuous.comp continuous_subtype_val⟩
    let σc : C_c(↥X, ℝ) := ⟨σX, HasCompactSupport.of_compactSpace _⟩
    have hσ_aff : σX ∈ continuousAffineSubspace X := by
      simp [σX]
    rw [show (fun y : ↥X ↦ σ y.1) = ⇑σc from rfl, RealRMK.integral_rieszMeasure Λ σc]
    exact (hτ_aff σX hσ_aff).symm
  refine ⟨μ, hμ_rep, ?_⟩
  let F : Set ↥X := {y : ↥X | f y = upperEnvelope X f y}
  have hF_sub : F ⊆ {y : ↥X | y.1 ∈ X.extremePoints ℝ} := fun y hyF ↦ by
    refine ⟨y.2, fun z₁ hz₁ z₂ hz₂ hseg ↦ ?_⟩
    by_contra hne
    have hz₁₂ : z₁ ≠ z₂ := by
      rintro rfl; rw [openSegment_same, Set.mem_singleton_iff] at hseg
      exact hne hseg.symm
    obtain ⟨a, b, ha, hb, hab, hmix⟩ := hseg
    have hstrict := hf_strict.2 hz₁ hz₂ hz₁₂ ha hb hab
    rw [hmix, Subtype.coe_injective.extend_apply f 0 y,
      Subtype.coe_injective.extend_apply f 0 ⟨z₁, hz₁⟩,
      Subtype.coe_injective.extend_apply f 0 ⟨z₂, hz₂⟩] at hstrict
    have hconc := (upperEnvelope_concaveOn hXv (hbdd f)).2 hz₁ hz₂ ha.le hb.le hab
    rw [hmix, Subtype.coe_injective.extend_apply (upperEnvelope X f) 0 y,
      Subtype.coe_injective.extend_apply (upperEnvelope X f) 0 ⟨z₁, hz₁⟩,
      Subtype.coe_injective.extend_apply (upperEnvelope X f) 0 ⟨z₂, hz₂⟩] at hconc
    have hle_env : a • f ⟨z₁, hz₁⟩ + b • f ⟨z₂, hz₂⟩ ≤ upperEnvelope X f y :=
      (add_le_add (mul_le_mul_of_nonneg_left (le_upperEnvelope (hbdd f) ⟨z₁, hz₁⟩) ha.le)
        (mul_le_mul_of_nonneg_left (le_upperEnvelope (hbdd f) ⟨z₂, hz₂⟩) hb.le)).trans hconc
    have hy_eq : f y = upperEnvelope X f y := hyF
    linarith
  have hf_int : Integrable (fun y : ↥X ↦ f y) μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have huf_int : Integrable (upperEnvelope X f) μ := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
      (isBounded_range_upperEnvelope (isCompact_range f.continuous).isBounded)
    refine Integrable.of_bound (measurable_upperEnvelope (hbdd f)).aestronglyMeasurable (max C 0)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hmem : upperEnvelope X f y ∈ Metric.closedBall (0 : ℝ) C := hC ⟨y, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hmem.trans (le_max_left C 0)
  have hint_f : ∫ y : ↥X, f y ∂μ = upperEnvelope X f x₀' :=
    (RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace _⟩).trans hρτ_f
  have hint_uf_le : ∫ y : ↥X, upperEnvelope X f y ∂μ ≤ upperEnvelope X f x₀' := by
    refine le_csInf (upperEnvelope_set_nonempty (hbdd f) x₀') ?_
    rintro _ ⟨h, hh, hle, rfl⟩
    have h_int : Integrable (fun y : ↥X ↦ h y) μ :=
      h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmono := integral_mono huf_int h_int fun y ↦ upperEnvelope_le_of_le hh hle y
    exact hmono.trans_eq
      ((RealRMK.integral_rieszMeasure Λ ⟨h, HasCompactSupport.of_compactSpace _⟩).trans
        (hτ_aff h hh))
  have hdiff_int0 : ∫ y : ↥X, (upperEnvelope X f y - f y) ∂μ = 0 := by
    rw [integral_sub huf_int hf_int, hint_f]
    exact le_antisymm (sub_nonpos.mpr hint_uf_le)
      (sub_nonneg.mpr (hint_f ▸ integral_mono hf_int huf_int fun y ↦ le_upperEnvelope (hbdd f) y))
  have hae0 : (fun y : ↥X ↦ upperEnvelope X f y - f y) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ sub_nonneg.mpr (le_upperEnvelope (hbdd f) y))
      (huf_int.sub hf_int)).mp hdiff_int0
  have hμF : μ Fᶜ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae0] with y hy
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, F, Pi.zero_apply, sub_eq_zero] at hy ⊢
    exact not_not.mpr hy.symm
  exact IsSupportedBy.mono hF_sub hμF

end ChoquetTheorem

/-! ### Non-Vacuity Concrete Witnesses -/

section ConcreteWitnesses

/-- Non-vacuity check for Carathéodory's theorem on `Set.Icc (0 : ℝ) 1`. -/
theorem caratheodory_Icc_zero_one :
    ∃ t : Finset ℝ, (t : Set ℝ) ⊆ ({0, 1} : Set ℝ) ∧ t.card ≤ 2 ∧
      (1 / 3 : ℝ) ∈ convexHull ℝ (t : Set ℝ) := by
  have hmem : (1 / 3 : ℝ) ∈ convexHull ℝ ({0, 1} : Set ℝ) := by
    rw [convexHull_pair, mem_segment_iff_div]
    exact ⟨2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hfin : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ ({0, 1} : Set ℝ))) ≤ 1 := by
    simpa using Submodule.finrank_le (vectorSpan ℝ (convexHull ℝ ({0, 1} : Set ℝ)))
  obtain ⟨t, hts, hcard, ht⟩ := exists_finset_card_le_succ_mem_convexHull
    (E := ({0, 1} : Set ℝ)) (n := Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ ({0, 1} : Set ℝ))))
    rfl hmem
  exact ⟨t, hts, hcard.trans (Nat.add_le_add_right hfin 1), ht⟩

/-- Non-vacuity check for Minkowski's theorem on `Set.Icc (0 : ℝ) 1`. -/
theorem minkowski_Icc_zero_one :
    convexHull ℝ ((Set.Icc (0 : ℝ) 1).extremePoints ℝ) = Set.Icc (0 : ℝ) 1 :=
  convexHull_extremePoints_eq_of_nonempty isCompact_Icc (convex_Icc 0 1) ⟨0, by norm_num⟩

/-- Non-vacuity check for Choquet's theorem on `Set.Icc (0 : ℝ) 1` at `x₀ = 1 / 3`, verifying both
existence of a representing regular probability measure supported on the extreme points `{0, 1}`
and recovery of the unique weights `2 / 3` at `0` and `1 / 3` at `1`. -/
theorem choquet_theorem_Icc_zero_one_third :
    ∃ μ : Measure ↥(Set.Icc (0 : ℝ) 1),
      IsChoquetRepresenting (Set.Icc (0 : ℝ) 1) μ (1 / 3 : ℝ) ∧
      IsSupportedBy μ {y : ↥(Set.Icc (0 : ℝ) 1) | y.1 ∈ (Set.Icc (0 : ℝ) 1).extremePoints ℝ} ∧
      μ {⟨0, by norm_num⟩} = 2 / 3 ∧
      μ {⟨1, by norm_num⟩} = 1 / 3 := by
  obtain ⟨μ, hrep, hsupp⟩ := choquet_theorem (E := ℝ) (X := Set.Icc (0 : ℝ) 1)
    isCompact_Icc (convex_Icc 0 1) (x₀ := 1 / 3) (by norm_num)
  have : IsProbabilityMeasure μ := hrep.isProbabilityMeasure
  let p₀ : ↥(Set.Icc (0 : ℝ) 1) := ⟨0, by norm_num⟩
  let p₁ : ↥(Set.Icc (0 : ℝ) 1) := ⟨1, by norm_num⟩
  have hp01 : p₀ ≠ p₁ := fun h ↦ by
    have := congrArg Subtype.val h; norm_num [p₀, p₁] at this
  have hS_eq : {y : ↥(Set.Icc (0 : ℝ) 1) | y.1 ∈ (Set.Icc (0 : ℝ) 1).extremePoints ℝ} =
      ({p₀, p₁} : Set ↥(Set.Icc (0 : ℝ) 1)) := by
    ext y
    rw [Set.mem_ofPred_eq, Set.extremePoints_Icc (by norm_num : (0 : ℝ) ≤ 1)]
    constructor
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hcomp_zero : μ ({p₀, p₁} : Set ↥(Set.Icc (0 : ℝ) 1))ᶜ = 0 := by
    rw [isSupportedBy_iff, hS_eq] at hsupp
    exact hsupp
  have huniv_eq : μ Set.univ = μ {p₀} + μ {p₁} := by
    have hdisj : Disjoint ({p₀} : Set ↥(Set.Icc (0 : ℝ) 1)) {p₁} :=
      Set.disjoint_singleton.mpr hp01
    have hpair : μ ({p₀, p₁} : Set ↥(Set.Icc (0 : ℝ) 1)) = μ {p₀} + μ {p₁} := by
      rw [Set.insert_eq, measure_union hdisj (measurableSet_singleton p₁)]
    have hadd := measure_add_measure_compl (μ := μ)
      ((measurableSet_singleton p₁).insert p₀)
    simpa [hcomp_zero, hpair] using hadd.symm
  have hsum_one : μ {p₀} + μ {p₁} = 1 := by rw [← huniv_eq, measure_univ]
  have hint_id : (1 / 3 : ℝ) = ∫ y : ↥(Set.Icc (0 : ℝ) 1), y.1 ∂μ :=
    hrep.integral_eq (ContinuousLinearMap.id ℝ ℝ)
  have hint_eq : ∫ y : ↥(Set.Icc (0 : ℝ) 1), y.1 ∂μ = (μ {p₁}).toReal := by
    have hae : (fun y : ↥(Set.Icc (0 : ℝ) 1) ↦ y.1) =ᵐ[μ] ({p₁} : Set _).indicator 1 := by
      have hae_mem : ∀ᵐ y ∂μ, y ∈ ({p₀, p₁} : Set ↥(Set.Icc (0 : ℝ) 1)) := by
        rw [ae_iff]
        exact hcomp_zero
      filter_upwards [hae_mem] with y hy
      rcases hy with rfl | rfl
      · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hp01)]
      · simp [p₁]
    rw [integral_congr_ae hae, integral_indicator_one (measurableSet_singleton p₁)]
    rfl
  have hμ1_real : (μ {p₁}).toReal = 1 / 3 := by linarith [hint_id, hint_eq]
  have hμ1 : μ {p₁} = 1 / 3 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), hμ1_real,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hμ0 : μ {p₀} = 2 / 3 := by
    rw [hμ1] at hsum_one
    have h13 : (1 / 3 : ℝ≥0∞) ≠ ⊤ := by simp
    have hsum23 : (2 / 3 : ℝ≥0∞) + 1 / 3 = 1 := by
      rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]
    calc μ {p₀} = (μ {p₀} + 1 / 3) - 1 / 3 := (ENNReal.add_sub_cancel_right h13).symm
      _ = ((2 / 3 : ℝ≥0∞) + 1 / 3) - 1 / 3 := by rw [hsum_one, hsum23]
      _ = 2 / 3 := ENNReal.add_sub_cancel_right h13
  exact ⟨μ, hrep, hsupp, hμ0, hμ1⟩

end ConcreteWitnesses

end Choquet

end Papers.arxiv_2510_00121

end
