module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Nicolau Almeida, Guram
   Bezhanishvili, Nick Bezhanishvili, "Esakia order-compactifications and locally Esakia
   spaces", arXiv:2512.22042, https://arxiv.org/abs/2512.22042. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2512_22042.PriestleyBases
import Mathlib.Topology.UrysohnsLemma

/-!
# Nachbin Order-Compactification and Strong Order-Zero-Dimensionality

Completely-order-regular spaces, the Nachbin cube embedding, Blatter's characterization of the
existence of order-compactifications, the universal mapping property of the Nachbin
order-compactification $\eta X$ (and its maximality in $\mathcal{K}(X)$), and strong
order-zero-dimensionality from Section 3 of Rodrigo Nicolau Almeida, Guram
Bezhanishvili, and Nick Bezhanishvili, *Esakia order-compactifications and locally Esakia spaces*
(`arXiv:2512.22042v1`), formalized in Lean under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.22042».IsCompletelyOrderRegular`,
  `Papers.«arxiv-2512.22042».IsCompletelyOrderRegular.orderClosedTopology`,
  `Papers.«arxiv-2512.22042».IsTopOrderEmbedding.isCompletelyOrderRegular`,
  `Papers.«arxiv-2512.22042».IsCompletelyOrderRegular.of_compactSpace_orderClosedTopology`,
  `Papers.«arxiv-2512.22042».NachbinSpace.instIsCompletelyOrderRegular`,
  `Papers.«arxiv-2512.22042».IsOrderZeroDimensional.instIsCompletelyOrderRegular`:
  completely-order-regular spaces, pullback along topological order-embeddings, and proofs that
  every Nachbin space and every order-zero-dimensional space is completely-order-regular.
- `Papers.«arxiv-2512.22042».NachbinCube`,
  `Papers.«arxiv-2512.22042».evalNachbinCube`,
  `Papers.«arxiv-2512.22042».IsCompletelyOrderRegular.isTopOrderEmbedding_evalNachbinCube`,
  `Papers.«arxiv-2512.22042».NachbinCarrier`,
  `Papers.«arxiv-2512.22042».nachbinUnit`,
  `Papers.«arxiv-2512.22042».nachbinUnitContinuousOrderHom`,
  `Papers.«arxiv-2512.22042».denseRange_nachbinUnit`,
  `Papers.«arxiv-2512.22042».nachbinCompactification`,
  `Papers.«arxiv-2512.22042».exists_isOrderCompactification_iff_isCompletelyOrderRegular`,
  `Papers.«arxiv-2512.22042».nonempty_orderCompactification_iff_isCompletelyOrderRegular`:
  the Nachbin cube embedding, construction of $\eta X$, and Blatter's characterization of spaces
  admitting an order-compactification.
- `Papers.«arxiv-2512.22042».nachbinLift`,
  `Papers.«arxiv-2512.22042».nachbinLift_nachbinUnit`,
  `Papers.«arxiv-2512.22042».nachbinLift_unique`,
  `Papers.«arxiv-2512.22042».existsUnique_nachbin_extension`,
  `Papers.«arxiv-2512.22042».le_nachbinCompactification`,
  `Papers.«arxiv-2512.22042».OrderCompactificationClass.instOrderTop`:
  universal mapping property of $\eta X$ into arbitrary Nachbin spaces and maximality of $\eta X$
  in $\mathcal{K}(X)$.
- `Papers.«arxiv-2512.22042».AreCompletelyOrderSeparated`,
  `Papers.«arxiv-2512.22042».IsStronglyPriestleySeparated`,
  `Papers.«arxiv-2512.22042».IsStronglyOrderZeroDimensional`,
  `Papers.«arxiv-2512.22042».IsStronglyOrderZeroDimensional.isOrderZeroDimensional`,
  `Papers.«arxiv-2512.22042».nachbin_priestley_tfae`,
  `Papers.«arxiv-2512.22042».stronglyOrderZeroDimensional_tfae`,
  `isStronglyOrderZeroDimensional_iff_banaschewskiPriestley_eq_nachbinCompactification`,
  `Papers.«arxiv-2512.22042».isNOrderCompactification_nachbinCompactification_iff_isNBasis`,
  `Papers.«arxiv-2512.22042».not_isStronglyOrderZeroDimensional_unitInterval`:
  complete order-separation, strong order-zero-dimensionality, equivalence with Priestleyness on
  Nachbin spaces, coincidence $\eta_0 X \cong \eta X$, N-order-compactification criterion for
  $\eta X$, and separation witness `[0, 1]`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2512.22042v1`), Section 3
(lines 336–401 and 502–563):
- Definition 3.4 (lines 336–356): `IsCompletelyOrderRegular`,
  `IsCompletelyOrderRegular.orderClosedTopology`,
  `IsTopOrderEmbedding.isCompletelyOrderRegular`,
  `IsCompletelyOrderRegular.of_compactSpace_orderClosedTopology`,
  `NachbinSpace.instIsCompletelyOrderRegular`,
  `IsOrderZeroDimensional.instIsCompletelyOrderRegular`.
- Theorem 3.5 (Blatter, lines 360–362): `NachbinCube`, `evalNachbinCube`,
  `IsCompletelyOrderRegular.isTopOrderEmbedding_evalNachbinCube`, `NachbinCarrier`, `nachbinUnit`,
  `nachbinCompactification`, `exists_isOrderCompactification_iff_isCompletelyOrderRegular`,
  `nonempty_orderCompactification_iff_isCompletelyOrderRegular`.
- Theorem 3.7 and maximality of $\eta X$ (lines 384–399): `nachbinLift`,
  `nachbinLift_nachbinUnit`, `nachbinLift_unique`, `existsUnique_nachbin_extension`,
  `existsUnique_nachbin_extension_apply`, `le_nachbinCompactification`,
  `OrderCompactificationClass.instOrderTop`,
  `OrderCompactificationClass.top_eq_mk_nachbinCompactification`.
- Definition 3.15 and OZD regularity prose (lines 502–519): `AreCompletelyOrderSeparated`,
  `IsStronglyPriestleySeparated`, `IsStronglyOrderZeroDimensional`,
  `IsStronglyOrderZeroDimensional.isOrderZeroDimensional`.
- Proposition 3.16 (lines 521–541): `nachbin_priestley_tfae`.
- Proposition 3.17 (lines 543–562): `stronglyOrderZeroDimensional_tfae`,
  `isStronglyOrderZeroDimensional_iff_banaschewskiPriestley_eq_nachbinCompactification`,
  `isNOrderCompactification_nachbinCompactification_iff_isNBasis`.
-/

public section

namespace Papers.arxiv_2512_22042

open Set TopologicalSpace Topology
open scoped EsakiaIso unitInterval

universe u v

/-! ### 1. Unit-interval rescaling and clopen-upset indicators -/

section UnitIntervalHelpers

/-- Linearly rescale `ℝ` from `[a, b]` (with `a < b`) onto `[0, 1]`, clamping values `≤ a` to `0`
and values `≥ b` to `1`. -/
noncomputable def rescaleToUnitInterval {a b : ℝ} (hab : a < b) : ℝ →Co Set.Icc (0 : ℝ) 1 where
  toFun t := Set.projIcc 0 1 zero_le_one ((t - a) / (b - a))
  monotone' _ _ hxy :=
    Set.monotone_projIcc zero_le_one
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) (sub_pos.mpr hab).le)
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_const.max
        (continuous_const.min ((continuous_id.sub continuous_const).div_const (b - a))))
      _

lemma rescaleToUnitInterval_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    rescaleToUnitInterval hab t = 0 := by
  apply Set.projIcc_of_le_left zero_le_one
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le

lemma rescaleToUnitInterval_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    rescaleToUnitInterval hab t = 1 := by
  apply Set.projIcc_of_right_le zero_le_one
  exact (one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right ht a)

/-- Linearly rescale `[0, 1]` from `[a, b]` (with `a < b`) onto `[0, 1]`, clamping values `≤ a`
to `0` and values `≥ b` to `1`. -/
noncomputable def rescaleUnitInterval {a b : ℝ} (hab : a < b) :
    Set.Icc (0 : ℝ) 1 →Co Set.Icc (0 : ℝ) 1 :=
  (rescaleToUnitInterval hab).comp ⟨⟨Subtype.val, fun _ _ h ↦ h⟩, continuous_subtype_val⟩

lemma rescaleUnitInterval_of_le {a b : ℝ} (hab : a < b) {t : Set.Icc (0 : ℝ) 1}
    (ht : (t : ℝ) ≤ a) : rescaleUnitInterval hab t = 0 :=
  rescaleToUnitInterval_of_le hab ht

lemma rescaleUnitInterval_of_ge {a b : ℝ} (hab : a < b) {t : Set.Icc (0 : ℝ) 1}
    (ht : b ≤ (t : ℝ)) : rescaleUnitInterval hab t = 1 :=
  rescaleToUnitInterval_of_ge hab ht

/-- Flip an antitone continuous map `g : X → [0, 1]` to the continuous monotone map `1 - g` in
`X →Co [0, 1]`. -/
@[expose] noncomputable def continuousOrderHomOfAntitone {X : Type*} [Preorder X]
    [TopologicalSpace X] (g : X → Set.Icc (0 : ℝ) 1) (hg_cont : Continuous g)
    (hg_anti : Antitone g) : X →Co Set.Icc (0 : ℝ) 1 where
  toFun x := unitInterval.symm (g x)
  monotone' _ _ hab := unitInterval.symm_le_symm.mpr (hg_anti hab)
  continuous_toFun := unitInterval.continuous_symm.comp hg_cont

@[simp, grind =] lemma continuousOrderHomOfAntitone_apply {X : Type*} [Preorder X]
    [TopologicalSpace X] (g : X → Set.Icc (0 : ℝ) 1) (hg_cont : Continuous g)
    (hg_anti : Antitone g) (x : X) :
    continuousOrderHomOfAntitone g hg_cont hg_anti x = unitInterval.symm (g x) := rfl

end UnitIntervalHelpers

section ClopenUpperSetIndicator

variable {X : Type*} [Preorder X] [TopologicalSpace X]

/-- The continuous monotone `{0, 1}`-valued indicator of a clopen upper set `U` into `[0, 1]`. -/
noncomputable def clopenUpperSetIndicatorIcc (U : ClopenUpperSet X) :
    X →Co Set.Icc (0 : ℝ) 1 where
  toFun x := by classical exact if x ∈ U then 1 else 0
  monotone' x y hxy := by
    classical
    dsimp only
    split_ifs with hx hy hy
    · exact le_rfl
    · exact False.elim (hy (U.upper hxy hx))
    · exact unitInterval.nonneg'
    · exact le_rfl
  continuous_toFun := by
    classical
    have heq : (fun x : X ↦ if x ∈ U then (1 : Set.Icc (0 : ℝ) 1) else 0) =
        (fun b : Bool ↦ if b then (1 : Set.Icc (0 : ℝ) 1) else 0) ∘
          (U : Set X).boolIndicator := by
      ext x
      by_cases hx : x ∈ U
      · simp [(U : Set X).mem_iff_boolIndicator x |>.mp hx, hx]
      · simp [(U : Set X).notMem_iff_boolIndicator x |>.mp hx, hx]
    rw [heq]
    exact continuous_of_discreteTopology.comp
      ((continuous_boolIndicator_iff_isClopen (U : Set X)).mpr U.isClopen)

lemma clopenUpperSetIndicatorIcc_of_mem (U : ClopenUpperSet X) {x : X}
    (hx : x ∈ U) : clopenUpperSetIndicatorIcc U x = 1 := by
  classical
  change (if x ∈ U then (1 : Set.Icc (0 : ℝ) 1) else 0) = 1
  split_ifs
  rfl

lemma clopenUpperSetIndicatorIcc_of_notMem (U : ClopenUpperSet X) {x : X}
    (hx : x ∉ U) : clopenUpperSetIndicatorIcc U x = 0 := by
  classical
  change (if x ∈ U then (1 : Set.Icc (0 : ℝ) 1) else 0) = 0
  split_ifs
  rfl

@[simp, grind =] lemma clopenUpperSetIndicatorIcc_eq_one_iff
    (U : ClopenUpperSet X) {x : X} : clopenUpperSetIndicatorIcc U x = 1 ↔ x ∈ U := by
  by_cases hx : x ∈ U
  · simp [clopenUpperSetIndicatorIcc_of_mem U hx, hx]
  · simp [clopenUpperSetIndicatorIcc_of_notMem U hx, hx]

@[simp, grind =] lemma clopenUpperSetIndicatorIcc_eq_zero_iff
    (U : ClopenUpperSet X) {x : X} : clopenUpperSetIndicatorIcc U x = 0 ↔ x ∉ U := by
  by_cases hx : x ∈ U
  · simp [clopenUpperSetIndicatorIcc_of_mem U hx, hx]
  · simp [clopenUpperSetIndicatorIcc_of_notMem U hx, hx]

theorem clopenUpperSetIndicatorIcc_eq_zero_or_one (U : ClopenUpperSet X)
    (x : X) : clopenUpperSetIndicatorIcc U x = 0 ∨ clopenUpperSetIndicatorIcc U x = 1 := by
  by_cases hx : x ∈ U
  · exact Or.inr (clopenUpperSetIndicatorIcc_of_mem U hx)
  · exact Or.inl (clopenUpperSetIndicatorIcc_of_notMem U hx)

end ClopenUpperSetIndicator

/-! ### 2. Completely-order-regular spaces -/

/-- A preordered topological space `X` is *completely-order-regular* if non-related pairs `¬ x ≤ y`
are separated by continuous monotone `[0, 1]`-valued maps and points outside closed sets are
separated from them by a pair of continuous monotone and continuous antitone `[0, 1]`-valued maps.
-/
class IsCompletelyOrderRegular (X : Type*) [Preorder X] [TopologicalSpace X] : Prop where
  /-- If `¬ x ≤ y`, there is a continuous monotone `f : X →Co [0, 1]` with `f y < f x`. -/
  exists_lt_of_not_le : ∀ ⦃x y : X⦄, ¬ x ≤ y → ∃ f : X →Co Set.Icc (0 : ℝ) 1, f y < f x
  /-- If `F` is closed and `x ∉ F`, there exist continuous monotone `f` and continuous antitone
  `g` into `[0, 1]` with `f x = 1`, `g x = 1`, and `f y = 0 ∨ g y = 0` for all `y ∈ F`. -/
  exists_eq_one_eq_zero_of_isClosed :
    ∀ ⦃x : X⦄ ⦃F : Set X⦄, IsClosed F → x ∉ F →
      ∃ (f : X →Co Set.Icc (0 : ℝ) 1) (g : X → Set.Icc (0 : ℝ) 1),
        Continuous g ∧ Antitone g ∧ f x = 1 ∧ g x = 1 ∧ ∀ y ∈ F, f y = 0 ∨ g y = 0

section CompletelyOrderRegularAPI

variable {X Y : Type*} [Preorder X] [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y]

/-- Unfolding characterization of `IsCompletelyOrderRegular`. -/
@[grind =] theorem isCompletelyOrderRegular_iff :
    IsCompletelyOrderRegular X ↔
      (∀ ⦃x y : X⦄, ¬ x ≤ y → ∃ f : X →Co Set.Icc (0 : ℝ) 1, f y < f x) ∧
      (∀ ⦃x : X⦄ ⦃F : Set X⦄, IsClosed F → x ∉ F →
        ∃ (f : X →Co Set.Icc (0 : ℝ) 1) (g : X → Set.Icc (0 : ℝ) 1),
          Continuous g ∧ Antitone g ∧ f x = 1 ∧ g x = 1 ∧ ∀ y ∈ F, f y = 0 ∨ g y = 0) :=
  ⟨fun h ↦ ⟨h.exists_lt_of_not_le, h.exists_eq_one_eq_zero_of_isClosed⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Real-valued coercion characterization of `IsCompletelyOrderRegular`. -/
theorem isCompletelyOrderRegular_iff_coe :
    IsCompletelyOrderRegular X ↔
      (∀ ⦃x y : X⦄, ¬ x ≤ y → ∃ f : X →Co Set.Icc (0 : ℝ) 1, f y < f x) ∧
      (∀ ⦃x : X⦄ ⦃F : Set X⦄, IsClosed F → x ∉ F →
        ∃ (f : X →Co Set.Icc (0 : ℝ) 1) (g : X → Set.Icc (0 : ℝ) 1),
          Continuous g ∧ Antitone g ∧ (f x : ℝ) = 1 ∧ (g x : ℝ) = 1 ∧
            ∀ y ∈ F, (f y : ℝ) = 0 ∨ (g y : ℝ) = 0) := by
  rw [isCompletelyOrderRegular_iff]
  simp only [← Subtype.coe_inj, Set.Icc.coe_one, Set.Icc.coe_zero]

/-- In a completely-order-regular space, any `¬ x ≤ y` is separated by a continuous monotone map
taking value `1` at `x` and `0` at `y`. -/
theorem IsCompletelyOrderRegular.exists_continuousOrderHom_one_zero_of_not_le
    [IsCompletelyOrderRegular X] {x y : X} (hxy : ¬ x ≤ y) :
    ∃ f : X →Co Set.Icc (0 : ℝ) 1, f x = 1 ∧ f y = 0 := by
  obtain ⟨f, hlt⟩ := IsCompletelyOrderRegular.exists_lt_of_not_le hxy
  have hlt' : (f y : ℝ) < (f x : ℝ) := Subtype.coe_lt_coe.mpr hlt
  refine ⟨(rescaleUnitInterval hlt').comp f, ?_, ?_⟩
  · exact rescaleUnitInterval_of_ge hlt' le_rfl
  · exact rescaleUnitInterval_of_le hlt' le_rfl

/-- In a completely-order-regular space, a point `x ∉ F` (`F` closed) is separated from `F` by
two continuous monotone maps `f, h : X →Co [0, 1]` with `f x = 1`, `h x = 0`, and
`f y = 0 ∨ h y = 1` on `F`. -/
theorem IsCompletelyOrderRegular.exists_continuousOrderHom_one_zero_of_isClosed
    [IsCompletelyOrderRegular X] {x : X} {F : Set X} (hF : IsClosed F) (hx : x ∉ F) :
    ∃ f h : X →Co Set.Icc (0 : ℝ) 1,
      f x = 1 ∧ h x = 0 ∧ ∀ y ∈ F, f y = 0 ∨ h y = 1 := by
  obtain ⟨f, g, hg_cont, hg_anti, hfx, hgx, hFfg⟩ :=
    IsCompletelyOrderRegular.exists_eq_one_eq_zero_of_isClosed hF hx
  refine ⟨f, continuousOrderHomOfAntitone g hg_cont hg_anti, hfx, ?_, fun y hy ↦ ?_⟩
  · simp [hgx]
  · exact (hFfg y hy).imp_right fun hgy ↦ by simp [hgy]

/-- Every completely-order-regular preordered space has an order-closed topology. -/
theorem IsCompletelyOrderRegular.orderClosedTopology [IsCompletelyOrderRegular X] :
    OrderClosedTopology X where
  isClosed_le' := by
    rw [← isOpen_compl_iff, isOpen_prod_iff]
    intro x y hxy
    obtain ⟨f, hlt⟩ := IsCompletelyOrderRegular.exists_lt_of_not_le (show ¬ x ≤ y from hxy)
    rw [← Subtype.coe_lt_coe] at hlt
    let m : Set.Icc (0 : ℝ) 1 :=
      ⟨((f y : ℝ) + (f x : ℝ)) / 2, by constructor <;> linarith [(f y).2.1, (f x).2.2]⟩
    have hxm : m < f x := Subtype.coe_lt_coe.mp (by dsimp [m]; linarith)
    have hym : f y < m := Subtype.coe_lt_coe.mp (by dsimp [m]; linarith)
    refine ⟨f ⁻¹' Set.Ioi m, f ⁻¹' Set.Iio m, isOpen_Ioi.preimage f.continuous_toFun,
      isOpen_Iio.preimage f.continuous_toFun, hxm, hym, fun p hp huv ↦ ?_⟩
    exact lt_asymm hp.1 (lt_of_le_of_lt (f.monotone' huv) hp.2)

/-- Complete-order-regularity pulls back along any topological order-embedding. -/
theorem IsTopOrderEmbedding.isCompletelyOrderRegular [IsCompletelyOrderRegular Y] {e : X → Y}
    (he : IsTopOrderEmbedding e) : IsCompletelyOrderRegular X where
  exists_lt_of_not_le x y hxy := by
    obtain ⟨f, hlt⟩ := IsCompletelyOrderRegular.exists_lt_of_not_le ((he.le_iff).not.mp hxy)
    exact ⟨f.comp he.toContinuousOrderHom, hlt⟩
  exists_eq_one_eq_zero_of_isClosed x F hF hxF := by
    have hnotmem : e x ∉ closure (e '' F) := by
      obtain ⟨W, hWo, hWF⟩ := he.isInducing.isOpen_iff.mp hF.isOpen_compl
      have hxW : e x ∈ W := by change x ∈ e ⁻¹' W; rw [hWF]; exact hxF
      intro hxcl
      obtain ⟨_, hzW, z, hzF, rfl⟩ := mem_closure_iff.mp hxcl W hWo hxW
      have hzFc : z ∈ Fᶜ := hWF ▸ hzW
      exact hzFc hzF
    obtain ⟨f, g, hg_cont, hg_anti, hfx, hgx, hcl⟩ :=
      IsCompletelyOrderRegular.exists_eq_one_eq_zero_of_isClosed isClosed_closure hnotmem
    refine ⟨f.comp he.toContinuousOrderHom, g ∘ e, hg_cont.comp he.continuous,
      fun a b hab ↦ hg_anti (he.monotone hab), hfx, hgx, fun y hyF ↦ ?_⟩
    exact hcl (e y) (subset_closure ⟨y, hyF, rfl⟩)

/-- Subspaces of completely-order-regular spaces are completely-order-regular. -/
instance IsCompletelyOrderRegular.instSubtype [IsCompletelyOrderRegular X] (p : X → Prop) :
    IsCompletelyOrderRegular (Subtype p) :=
  IsTopOrderEmbedding.isCompletelyOrderRegular (e := Subtype.val)
    ⟨IsEmbedding.subtypeVal, fun _ _ ↦ Iff.rfl⟩

/-- Every order-zero-dimensional preordered space is completely-order-regular. -/
instance (priority := 100) IsOrderZeroDimensional.instIsCompletelyOrderRegular
    [IsOrderZeroDimensional X] : IsCompletelyOrderRegular X where
  exists_lt_of_not_le x y hxy := by
    obtain ⟨U, hUcl, hUup, hxU, hyU⟩ := exists_isClopen_upper_of_not_le hxy
    let U' := ClopenUpperSet.ofIsClopen U hUcl hUup
    refine ⟨clopenUpperSetIndicatorIcc U', ?_⟩
    rw [clopenUpperSetIndicatorIcc_of_mem U' hxU, clopenUpperSetIndicatorIcc_of_notMem U' hyU]
    exact zero_lt_one
  exists_eq_one_eq_zero_of_isClosed x F hF hxF := by
    obtain ⟨U, V, hxUV, hsub⟩ :=
      IsOrderZeroDimensional.exists_clopenUpperSet_sdiff_of_isOpen hF.isOpen_compl hxF
    refine ⟨clopenUpperSetIndicatorIcc U,
      fun y ↦ unitInterval.symm (clopenUpperSetIndicatorIcc V y),
      unitInterval.continuous_symm.comp (clopenUpperSetIndicatorIcc V).continuous_toFun,
      fun a b hab ↦ unitInterval.symm_le_symm.mpr ((clopenUpperSetIndicatorIcc V).monotone' hab),
      clopenUpperSetIndicatorIcc_of_mem U hxUV.1, ?_, fun y hyF ↦ ?_⟩
    · simp [clopenUpperSetIndicatorIcc_of_notMem V hxUV.2]
    · by_cases hyU : y ∈ U
      · right
        have hyV : y ∈ V := by_contra fun hyV ↦ hsub ⟨hyU, hyV⟩ hyF
        simp [clopenUpperSetIndicatorIcc_of_mem V hyV]
      · exact Or.inl (clopenUpperSetIndicatorIcc_of_notMem U hyU)

end CompletelyOrderRegularAPI

section NachbinCompletelyOrderRegular

variable {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
  [OrderClosedTopology X]

private lemma exists_open_closed_lower_interp {α : Type*} [Preorder α] [TopologicalSpace α]
    [CompactSpace α] [OrderClosedTopology α] {F W : Set α} (hF : IsClosed F) (hLF : IsLowerSet F)
    (hW : IsOpen W) (hLW : IsLowerSet W) (hFW : F ⊆ W) :
    ∃ U C : Set α, IsOpen U ∧ IsLowerSet U ∧ IsClosed C ∧ IsLowerSet C ∧
      F ⊆ U ∧ U ⊆ C ∧ C ⊆ W := by
  obtain ⟨W₁, W₀, hW₁, hW₀, hF₁W₁, hF₀W₀, hW₁W₀⟩ :=
    generalized_tube_lemma hW.isClosed_compl.isCompact hF.isCompact isClosed_le_prod.isOpen_compl
      fun ⟨_, _⟩ ⟨hv, hu⟩ hvu ↦ hv (hLW hvu (hFW hu))
  let U₀ : Set α := (upperClosure W₀ᶜ : Set α)ᶜ
  let U₁ : Set α := (lowerClosure W₁ᶜ : Set α)ᶜ
  have ho₀ : IsOpen U₀ :=
    (isCompact_isClosed_upperClosure hW₀.isClosed_compl.isCompact).isOpen_compl
  have ho₁ : IsOpen U₁ :=
    (isCompact_isClosed_lowerClosure hW₁.isClosed_compl.isCompact).isOpen_compl
  have hl₀ : IsLowerSet U₀ := (UpperSet.upper (upperClosure W₀ᶜ)).compl
  have hu₁ : IsUpperSet U₁ := (LowerSet.lower (lowerClosure W₁ᶜ)).compl
  refine ⟨U₀, U₁ᶜ, ho₀, hl₀, ho₁.isClosed_compl, hu₁.compl, ?_, ?_, ?_⟩
  · exact fun x hx hmem ↦ let ⟨_, hz, hzx⟩ := mem_upperClosure.mp hmem; hz (hF₀W₀ (hLF hzx hx))
  · intro x hx₀ hx₁
    have hxW₀ : x ∈ W₀ := by_contra fun hx ↦ hx₀ (subset_upperClosure hx)
    have hxW₁ : x ∈ W₁ := by_contra fun hx ↦ hx₁ (subset_lowerClosure hx)
    exact hW₁W₀ (Set.mk_mem_prod hxW₁ hxW₀) le_rfl
  · refine Set.compl_subset_comm.mp fun x hx hmem ↦ ?_
    obtain ⟨_, hz, hxz⟩ := mem_lowerClosure.mp hmem
    exact hz (hF₁W₁ (hLW.compl hxz hx))

private lemma exists_continuousOrderHom_Icc_of_compact {α : Type*} [Preorder α]
    [TopologicalSpace α] [CompactSpace α] [OrderClosedTopology α] {F₀ F₁ : Set α}
    (hF₀ : IsClosed F₀) (hL₀ : IsLowerSet F₀) (hF₁ : IsClosed F₁) (hU₁ : IsUpperSet F₁)
    (hd : Disjoint F₀ F₁) :
    ∃ f : ContinuousOrderHom α (Set.Icc (0 : ℝ) 1),
      (∀ x ∈ F₀, f x = 0) ∧ (∀ x ∈ F₁, f x = 1) := by
  let P : Set α → Set α → Prop :=
    fun C U ↦ (∃ L, IsClosed L ∧ IsLowerSet L ∧ C ⊆ L ∧ L ⊆ U) ∧ IsLowerSet U
  let c : Urysohns.CU P :=
    { C := F₀
      U := F₁ᶜ
      P_C_U := ⟨⟨F₀, hF₀, hL₀, Set.Subset.rfl, hd.subset_compl_right⟩, hU₁.compl⟩
      closed_C := hF₀
      open_U := hF₁.isOpen_compl
      subset := hd.subset_compl_right
      hP := by
        rintro c u _ ⟨⟨L, hLcl, hLlow, hcL, hLu⟩, huLow⟩ u_open _
        obtain ⟨v, C', hvOpen, hvLow, hC'cl, hC'low, hLv, hvC', hC'u⟩ :=
          exists_open_closed_lower_interp hLcl hLlow u_open huLow hLu
        have hcl : closure v ⊆ C' := hC'cl.closure_subset_iff.mpr hvC'
        exact ⟨v, hvOpen, hcL.trans hLv, hcl.trans hC'u,
          ⟨⟨L, hLcl, hLlow, hcL, hLv⟩, hvLow⟩, ⟨⟨C', hC'cl, hC'low, hcl, hC'u⟩, huLow⟩⟩ }
  have hmono_approx : ∀ (n : ℕ) (d : Urysohns.CU P), Monotone (d.approx n) := fun n ↦
    Nat.recOn n
      (fun d x y hxy ↦ by
        by_cases hx : x ∈ d.Uᶜ
        · simp only [Urysohns.CU.approx, Set.indicator_of_mem hx,
            Set.indicator_of_mem (d.P_C_U.2.compl hxy hx), Pi.one_apply, le_rfl]
        · rw [Urysohns.CU.approx, Set.indicator_of_notMem hx]
          exact d.approx_nonneg 0 y)
      (fun _ ihn d _ _ hxy ↦ midpoint_le_midpoint (ihn d.left hxy) (ihn d.right hxy))
  have hmono_lim : Monotone c.lim :=
    fun _ _ hxy ↦ ciSup_mono (c.bddAbove_range_approx _) fun n ↦ hmono_approx n c hxy
  refine ⟨⟨⟨fun x ↦ ⟨c.lim x, c.lim_mem_Icc x⟩, fun _ _ hxy ↦ hmono_lim hxy⟩,
    c.continuous_lim.subtype_mk _⟩, fun x hx ↦ Subtype.ext (c.lim_of_mem_C x hx),
    fun x hx ↦ Subtype.ext (c.lim_of_notMem_U x (notMem_compl_iff.mpr hx))⟩

/-- Every compact order-closed partially ordered space (Nachbin space) is completely-order-regular.
-/
theorem IsCompletelyOrderRegular.of_compactSpace_orderClosedTopology :
    IsCompletelyOrderRegular X where
  exists_lt_of_not_le x y hxy := by
    have hd : Disjoint (Set.Iic y) (Set.Ici x) :=
      Set.disjoint_left.mpr fun _ hzy hxz ↦ hxy (hxz.trans hzy)
    obtain ⟨f, hf₀, hf₁⟩ := exists_continuousOrderHom_Icc_of_compact isClosed_Iic (IsLowerSet.Iic y)
      isClosed_Ici (IsUpperSet.Ici x) hd
    exact ⟨f, by rw [hf₁ x le_rfl, hf₀ y le_rfl]; exact zero_lt_one⟩
  exists_eq_one_eq_zero_of_isClosed x F hF hxF := by
    let F₁ : Set X := F ∩ Set.Iic x
    have hF₁cl : IsClosed F₁ := hF.inter isClosed_Iic
    have hdisj₁ : Disjoint (lowerClosure F₁ : Set X) (Set.Ici x) := by
      refine Set.disjoint_left.mpr fun z hz₁ hxz ↦ ?_
      obtain ⟨y, ⟨hyF, hyx⟩, hzy⟩ := mem_lowerClosure.mp hz₁
      exact hxF ((le_antisymm hyx (hxz.trans hzy)) ▸ hyF)
    obtain ⟨f₀, hf₀_low, hf₀_upp⟩ := exists_continuousOrderHom_Icc_of_compact
      (isCompact_isClosed_lowerClosure hF₁cl.isCompact) (LowerSet.lower _) isClosed_Ici
      (IsUpperSet.Ici x) hdisj₁
    have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
    let f : X →Co Set.Icc (0 : ℝ) 1 := (rescaleUnitInterval hhalf).comp f₀
    let V : Set X := {y : X | (f₀ y : ℝ) < 1 / 2}
    have hVo : IsOpen V := isOpen_Iio.preimage (continuous_subtype_val.comp f₀.continuous_toFun)
    let F₂ : Set X := F \ V
    have hF₂cl : IsClosed F₂ := hF.sdiff hVo
    have hdisj₂ : Disjoint (Set.Iic x) (upperClosure F₂ : Set X) := by
      refine Set.disjoint_left.mpr fun z hzx hz₂ ↦ ?_
      obtain ⟨y, ⟨hyF, hyV⟩, hyz⟩ := mem_upperClosure.mp hz₂
      have hy₀ : f₀ y = 0 := hf₀_low y (subset_lowerClosure ⟨hyF, hyz.trans hzx⟩)
      exact hyV (by change (f₀ y : ℝ) < 1 / 2; rw [hy₀]; norm_num)
    obtain ⟨h, hh_low, hh_upp⟩ := exists_continuousOrderHom_Icc_of_compact
      isClosed_Iic (IsLowerSet.Iic x) (isCompact_isClosed_upperClosure hF₂cl.isCompact)
      (UpperSet.upper _) hdisj₂
    let g : X → Set.Icc (0 : ℝ) 1 := fun y ↦ unitInterval.symm (h y)
    refine ⟨f, g, unitInterval.continuous_symm.comp h.continuous_toFun,
      fun a b hab ↦ unitInterval.symm_le_symm.mpr (h.monotone' hab), ?_, ?_, fun y hyF ↦ ?_⟩
    · apply rescaleUnitInterval_of_ge hhalf
      change (1 : ℝ) ≤ (f₀ x : ℝ)
      rw [hf₀_upp x le_rfl]
      exact le_rfl
    · dsimp [g]; rw [hh_low x le_rfl, unitInterval.symm_zero]
    · by_cases hyV : y ∈ V
      · exact Or.inl (rescaleUnitInterval_of_le hhalf (le_of_lt hyV))
      · right
        have hy₁ : h y = 1 := hh_upp y (subset_upperClosure ⟨hyF, hyV⟩)
        dsimp [g]; rw [hy₁, unitInterval.symm_one]

/-- Every Nachbin space is completely-order-regular. -/
instance (priority := 50) NachbinSpace.instIsCompletelyOrderRegular :
    IsCompletelyOrderRegular X :=
  IsCompletelyOrderRegular.of_compactSpace_orderClosedTopology

end NachbinCompletelyOrderRegular

/-- Bundled `IsNachbinSpace` implication into `IsCompletelyOrderRegular`. -/
theorem IsNachbinSpace.isCompletelyOrderRegular {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [h : IsNachbinSpace X] : IsCompletelyOrderRegular X := by
  have := h.compactSpace
  have := h.orderClosed
  exact IsCompletelyOrderRegular.of_compactSpace_orderClosedTopology

/-! ### 3. Nachbin cube, Nachbin order-compactification, and Blatter's theorem -/

/-- The Nachbin cube $[0, 1]^{\mathrm{Hom}(X, [0, 1])}$ of a preordered topological space `X`,
equipped with the product topology and pointwise partial order. -/
abbrev NachbinCube (X : Type u) [Preorder X] [TopologicalSpace X] : Type u :=
  (X →Co Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1

section NachbinCubeAndCarrier

section PreorderSetup

variable {X : Type u} [Preorder X] [TopologicalSpace X]

/-- Canonical evaluation map from `X` into `NachbinCube X`. -/
@[expose] def evalNachbinCube (x : X) : NachbinCube X := fun f ↦ f x

@[simp, grind =] lemma evalNachbinCube_apply (x : X) (f : X →Co Set.Icc (0 : ℝ) 1) :
    evalNachbinCube x f = f x := rfl

@[continuity, fun_prop]
theorem continuous_evalNachbinCube : Continuous (evalNachbinCube (X := X)) :=
  continuous_pi fun f ↦ f.continuous_toFun

theorem monotone_evalNachbinCube : Monotone (evalNachbinCube (X := X)) :=
  fun _ _ hxy f ↦ f.monotone' hxy

/-- When `X` is completely-order-regular, `evalNachbinCube` preserves and reflects the preorder. -/
@[simp, grind =] theorem IsCompletelyOrderRegular.evalNachbinCube_le_iff
    [IsCompletelyOrderRegular X] {x y : X} :
    evalNachbinCube x ≤ evalNachbinCube y ↔ x ≤ y := by
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, fun hxy ↦ monotone_evalNachbinCube hxy⟩
  obtain ⟨f, hlt⟩ := IsCompletelyOrderRegular.exists_lt_of_not_le hnot
  exact lt_irrefl (f y) (lt_of_lt_of_le hlt (h f))

/-- When `X` is completely-order-regular, `evalNachbinCube` is a topological inducing map. -/
theorem IsCompletelyOrderRegular.isInducing_evalNachbinCube [IsCompletelyOrderRegular X] :
    IsInducing (evalNachbinCube (X := X)) := by
  refine ⟨le_antisymm continuous_evalNachbinCube.le_induced (TopologicalSpace.le_def.mpr ?_)⟩
  intro W hW
  rw [isOpen_induced_iff]
  have hcov : ∀ x ∈ W, ∃ f h : X →Co Set.Icc (0 : ℝ) 1,
      f x = 1 ∧ h x = 0 ∧ ∀ y ∈ Wᶜ, f y = 0 ∨ h y = 1 :=
    fun x hx ↦ IsCompletelyOrderRegular.exists_continuousOrderHom_one_zero_of_isClosed
      hW.isClosed_compl (notMem_compl_iff.mpr hx)
  choose f h hfx hhx hcompl using fun p : W ↦ hcov p.1 p.2
  let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hhalf_lt_one : half < 1 := Subtype.coe_lt_coe.mp (by norm_num [half])
  have hzero_lt_half : (0 : Set.Icc (0 : ℝ) 1) < half := Subtype.coe_lt_coe.mp (by norm_num [half])
  refine ⟨⋃ p : W, {q : NachbinCube X | half < q (f p) ∧ q (h p) < half},
    isOpen_iUnion fun p ↦ (isOpen_Ioi.preimage (continuous_apply (f p))).inter
      (isOpen_Iio.preimage (continuous_apply (h p))), ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, evalNachbinCube_apply]
  refine ⟨fun ⟨p, hfp, hhp⟩ ↦ by_contra fun hxW ↦ ?_, fun hxW ↦ ?_⟩
  · rcases hcompl p x hxW with hfy | hhy
    · rw [hfy] at hfp; exact lt_asymm hfp hzero_lt_half
    · rw [hhy] at hhp; exact lt_asymm hhp hhalf_lt_one
  · refine ⟨⟨x, hxW⟩, ?_, ?_⟩
    · rw [hfx ⟨x, hxW⟩]; exact hhalf_lt_one
    · rw [hhx ⟨x, hxW⟩]; exact hzero_lt_half

variable (X) in
/-- Underlying carrier space of the Nachbin order-compactification $\eta X$, defined as the
closure of the image of `evalNachbinCube` in `NachbinCube X`. -/
@[expose] def NachbinCarrier : Type u :=
  closure (Set.range (evalNachbinCube (X := X)))

namespace NachbinCarrier

/-- Inclusion of `NachbinCarrier X` into the ambient `NachbinCube X`. -/
@[expose] def val (z : NachbinCarrier X) : NachbinCube X := Subtype.val z

/-- Membership in `closure (Set.range evalNachbinCube)` for an element of `NachbinCarrier X`. -/
theorem mem_closure (z : NachbinCarrier X) :
    z.val ∈ closure (Set.range (evalNachbinCube (X := X))) := z.2

/-- Construct a point of `NachbinCarrier X` from a point of `NachbinCube X` lying in the closure
of `Set.range evalNachbinCube`. -/
@[expose] def mk (p : NachbinCube X) (hp : p ∈ closure (Set.range (evalNachbinCube (X := X)))) :
    NachbinCarrier X :=
  ⟨p, hp⟩

@[simp, grind =] lemma val_mk (p : NachbinCube X)
    (hp : p ∈ closure (Set.range (evalNachbinCube (X := X)))) : (mk p hp).val = p := rfl

@[ext] theorem ext {p q : NachbinCarrier X} (h : p.val = q.val) : p = q := Subtype.ext h

/-- Pointwise partial order on `NachbinCarrier X` inherited from `NachbinCube X`. -/
instance instPartialOrder : PartialOrder (NachbinCarrier X) :=
  Subtype.partialOrder _

/-- Subspace topology on `NachbinCarrier X` inherited from `NachbinCube X`. -/
instance instTopologicalSpace : TopologicalSpace (NachbinCarrier X) :=
  instTopologicalSpaceSubtype

/-- `NachbinCarrier X` has an order-closed topology. -/
instance instOrderClosedTopology : OrderClosedTopology (NachbinCarrier X) :=
  inferInstanceAs (OrderClosedTopology (closure (Set.range (evalNachbinCube (X := X)))))

/-- `NachbinCarrier X` is compact as a closed subset of the compact cube `NachbinCube X`. -/
instance instCompactSpace : CompactSpace (NachbinCarrier X) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

@[simp, grind =] lemma le_iff {p q : NachbinCarrier X} : p ≤ q ↔ p.val ≤ q.val := Iff.rfl

lemma monotone_val : Monotone (val (X := X)) := fun _ _ h ↦ h

@[continuity, fun_prop]
lemma continuous_val : Continuous (val (X := X)) := continuous_subtype_val

/-- The inclusion `NachbinCarrier.val : NachbinCarrier X → NachbinCube X` is a closed embedding.
-/
theorem isClosedEmbedding_val : IsClosedEmbedding (val (X := X)) :=
  IsClosed.isClosedEmbedding_subtypeVal isClosed_closure

/-- The inclusion `NachbinCarrier.val : NachbinCarrier X → NachbinCube X` is a topological
order-embedding. -/
theorem isTopOrderEmbedding_val : IsTopOrderEmbedding (val (X := X)) :=
  ⟨isClosedEmbedding_val.isEmbedding, fun _ _ ↦ Iff.rfl⟩

end NachbinCarrier

/-- Canonical dense embedding $\eta : X \to \eta X$ into the Nachbin order-compactification. -/
@[expose] def nachbinUnit (x : X) : NachbinCarrier X :=
  NachbinCarrier.mk (evalNachbinCube x) (subset_closure (Set.mem_range_self x))

@[simp, grind =] lemma nachbinUnit_val (x : X) :
    (nachbinUnit x).val = evalNachbinCube x := rfl

@[continuity, fun_prop]
theorem continuous_nachbinUnit : Continuous (nachbinUnit (X := X)) :=
  continuous_evalNachbinCube.subtype_mk _

theorem monotone_nachbinUnit : Monotone (nachbinUnit (X := X)) :=
  fun _ _ hxy ↦ monotone_evalNachbinCube hxy

/-- The Nachbin compactification unit bundled as a continuous monotone map `X →Co NachbinCarrier X`.
-/
@[expose] def nachbinUnitContinuousOrderHom : X →Co NachbinCarrier X :=
  ⟨⟨nachbinUnit, monotone_nachbinUnit⟩, continuous_nachbinUnit⟩

@[simp, grind =] lemma nachbinUnitContinuousOrderHom_apply (x : X) :
    nachbinUnitContinuousOrderHom x = nachbinUnit x := rfl

/-- The image of `nachbinUnit` is dense in `NachbinCarrier X` for every preordered space `X`. -/
theorem denseRange_nachbinUnit : DenseRange (nachbinUnit (X := X)) := by
  intro z
  rw [mem_closure_iff]
  intro U hUo hzU
  obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
  obtain ⟨_, hzW, x, rfl⟩ := mem_closure_iff.mp z.mem_closure W hWo hzU
  exact ⟨nachbinUnit x, hzW, x, rfl⟩

end PreorderSetup

section PartialOrderSetup

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

/-- On a completely-order-regular poset `X`, `evalNachbinCube` is a topological order-embedding.
-/
theorem IsCompletelyOrderRegular.isTopOrderEmbedding_evalNachbinCube
    [IsCompletelyOrderRegular X] : IsTopOrderEmbedding (evalNachbinCube (X := X)) := by
  refine ⟨⟨IsCompletelyOrderRegular.isInducing_evalNachbinCube, fun x y hxy ↦ ?_⟩,
    fun _ _ ↦ IsCompletelyOrderRegular.evalNachbinCube_le_iff.symm⟩
  exact le_antisymm (IsCompletelyOrderRegular.evalNachbinCube_le_iff.mp hxy.le)
    (IsCompletelyOrderRegular.evalNachbinCube_le_iff.mp hxy.ge)

/-- On a completely-order-regular poset `X`, `nachbinUnit` is a topological order-embedding. -/
theorem IsCompletelyOrderRegular.isTopOrderEmbedding_nachbinUnit
    [IsCompletelyOrderRegular X] : IsTopOrderEmbedding (nachbinUnit (X := X)) := by
  have he := IsCompletelyOrderRegular.isTopOrderEmbedding_evalNachbinCube (X := X)
  refine ⟨⟨IsInducing.of_comp continuous_nachbinUnit NachbinCarrier.continuous_val
    he.isInducing, fun x y hxy ↦ he.injective (congrArg NachbinCarrier.val hxy)⟩,
    fun x y ↦ he.le_iff⟩

variable (X) in
/-- The Nachbin order-compactification $\eta X$ of a completely-order-regular poset `X`. -/
@[expose] def nachbinCompactification [IsCompletelyOrderRegular X] : OrderCompactification X where
  carrier := NachbinCarrier X
  emb := nachbinUnit
  isTopOrderEmbedding_emb := IsCompletelyOrderRegular.isTopOrderEmbedding_nachbinUnit
  denseRange_emb := denseRange_nachbinUnit

@[simp, grind =] lemma carrier_nachbinCompactification [IsCompletelyOrderRegular X] :
    (nachbinCompactification X).carrier = NachbinCarrier X := rfl

@[simp, grind =] lemma nachbinCompactification_emb_apply [IsCompletelyOrderRegular X] (x : X) :
    (nachbinCompactification X).emb x = nachbinUnit x := rfl

end PartialOrderSetup

end NachbinCubeAndCarrier

section BlatterTheorem

/-- Every space admitting an order-compactification (in any universe) is completely-order-regular.
-/
theorem IsOrderCompactification.isCompletelyOrderRegular {X : Type u} {Y : Type v} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y}
    (he : IsOrderCompactification e) : IsCompletelyOrderRegular X := by
  have := he.compactSpace
  have := he.orderClosedTopology
  exact he.isTopOrderEmbedding.isCompletelyOrderRegular

/-- **Blatter's Characterization Theorem** (unbundled): a poset `X` admits an
order-compactification if and only if `X` is completely-order-regular. -/
theorem exists_isOrderCompactification_iff_isCompletelyOrderRegular {X : Type u} [PartialOrder X]
    [TopologicalSpace X] :
    (∃ (Y : Type u) (_ : PartialOrder Y) (_ : TopologicalSpace Y) (e : X → Y),
      IsOrderCompactification e) ↔ IsCompletelyOrderRegular X :=
  ⟨fun ⟨_, _, _, _, he⟩ ↦ he.isCompletelyOrderRegular, fun _ ↦
    ⟨NachbinCarrier X, inferInstance, inferInstance, nachbinUnit,
      (nachbinCompactification X).isOrderCompactification_emb⟩⟩

/-- **Blatter's Characterization Theorem** (bundled): `OrderCompactification X` is nonempty if and
only if `X` is completely-order-regular. -/
theorem nonempty_orderCompactification_iff_isCompletelyOrderRegular {X : Type u} [PartialOrder X]
    [TopologicalSpace X] :
    Nonempty (OrderCompactification X) ↔ IsCompletelyOrderRegular X :=
  ⟨fun ⟨C⟩ ↦ C.isOrderCompactification_emb.isCompletelyOrderRegular,
    fun _ ↦ ⟨nachbinCompactification X⟩⟩

end BlatterTheorem

/-! ### 4. Universal mapping property of $\eta X$ and maximality in $\mathcal{K}(X)$ -/

section NachbinUniversalProperty

section GeneralMaps

variable {X : Type u} {Z : Type v} [Preorder X] [TopologicalSpace X] [Preorder Z]
  [TopologicalSpace Z]

/-- Induced continuous monotone map `NachbinCube X →Co NachbinCube Z` pulling back coordinates
along `f : X →Co Z`. -/
@[expose] def nachbinCubeMap (f : X →Co Z) : NachbinCube X →Co NachbinCube Z where
  toFun p h := p (h.comp f)
  monotone' _ _ hpq h := hpq (h.comp f)
  continuous_toFun := continuous_pi fun h ↦ continuous_apply (h.comp f)

@[simp, grind =] lemma nachbinCubeMap_apply (f : X →Co Z) (p : NachbinCube X)
    (h : Z →Co Set.Icc (0 : ℝ) 1) : nachbinCubeMap f p h = p (h.comp f) := rfl

@[simp, grind =] lemma nachbinCubeMap_evalNachbinCube (f : X →Co Z) (x : X) :
    nachbinCubeMap f (evalNachbinCube x) = evalNachbinCube (f x) := rfl

lemma nachbinCubeMap_mem_closure (f : X →Co Z) (p : NachbinCarrier X) :
    nachbinCubeMap f p.val ∈ closure (Set.range (evalNachbinCube (X := Z))) := by
  have himg : nachbinCubeMap f p.val ∈ nachbinCubeMap f ''
      closure (Set.range (evalNachbinCube (X := X))) :=
    ⟨p.val, p.mem_closure, rfl⟩
  refine closure_minimal ?_ isClosed_closure
    (image_closure_subset_closure_image (nachbinCubeMap f).continuous_toFun himg)
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact subset_closure ⟨f x, rfl⟩

/-- Induced continuous monotone map `NachbinCarrier X →Co NachbinCarrier Z` restricting
`nachbinCubeMap f` to the closures of the evaluation images. -/
@[expose] def nachbinCarrierMap (f : X →Co Z) : NachbinCarrier X →Co NachbinCarrier Z where
  toFun p := NachbinCarrier.mk (nachbinCubeMap f p.val) (nachbinCubeMap_mem_closure f p)
  monotone' _ _ hpq h := hpq (h.comp f)
  continuous_toFun :=
    Continuous.subtype_mk
      ((nachbinCubeMap f).continuous_toFun.comp NachbinCarrier.continuous_val)
      (nachbinCubeMap_mem_closure f)

@[simp, grind =] lemma nachbinCarrierMap_nachbinUnit (f : X →Co Z) (x : X) :
    nachbinCarrierMap f (nachbinUnit x) = nachbinUnit (f x) := by
  ext; rfl

end GeneralMaps

section LiftToNachbinSpace

variable {X : Type u} {Z : Type v} [Preorder X] [TopologicalSpace X] [PartialOrder Z]
  [TopologicalSpace Z] [CompactSpace Z] [OrderClosedTopology Z]

/-- On any Nachbin space `Z`, `nachbinUnit : Z → NachbinCarrier Z` is bijective. -/
theorem nachbinUnit_bijective_of_compactSpace :
    Function.Bijective (nachbinUnit (X := Z)) := by
  refine ⟨IsCompletelyOrderRegular.isTopOrderEmbedding_nachbinUnit.injective, fun y ↦ ?_⟩
  have hclosed : IsClosed (Set.range (nachbinUnit (X := Z))) :=
    (isCompact_range continuous_nachbinUnit).isClosed
  have huniv : Set.range (nachbinUnit (X := Z)) = Set.univ := by
    rw [← hclosed.closure_eq, denseRange_nachbinUnit.closure_eq]
  change y ∈ Set.range (nachbinUnit (X := Z))
  rw [huniv]
  exact Set.mem_univ y

variable (Z) in
/-- Canonical order-homeomorphism `Z ≃ₑ NachbinCarrier Z` for a Nachbin space `Z`. -/
@[expose] noncomputable def nachbinUnitIso : Z ≃ₑ NachbinCarrier Z :=
  let e : Z ≃o NachbinCarrier Z :=
    { toEquiv := Equiv.ofBijective nachbinUnit nachbinUnit_bijective_of_compactSpace
      map_rel_iff' := IsCompletelyOrderRegular.isTopOrderEmbedding_nachbinUnit.map_le_iff }
  let h : Z ≃ₜ NachbinCarrier Z :=
    { toEquiv := e.toEquiv
      continuous_toFun := continuous_nachbinUnit
      continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
        (f := e.toEquiv) continuous_nachbinUnit }
  ⟨e, h.continuous_toFun, h.continuous_invFun⟩

@[simp, grind =] lemma nachbinUnitIso_apply (z : Z) :
    nachbinUnitIso Z z = nachbinUnit z := rfl

@[simp, grind =] lemma nachbinUnitIso_symm_nachbinUnit (z : Z) :
    (nachbinUnitIso Z).symm (nachbinUnit z) = z := by
  rw [← nachbinUnitIso_apply, EsakiaIso.symm_apply_apply]

/-- Canonical continuous monotone extension `NachbinCarrier X →Co Z` of `f : X →Co Z` into a
Nachbin space `Z`. -/
noncomputable def nachbinLift (f : X →Co Z) : NachbinCarrier X →Co Z :=
  (nachbinUnitIso Z).symm.toEsakiaHom.toContinuousOrderHom.comp (nachbinCarrierMap f)

@[simp, grind =] theorem nachbinLift_nachbinUnit (f : X →Co Z) (x : X) :
    nachbinLift f (nachbinUnit x) = f x := by
  change (nachbinUnitIso Z).symm (nachbinCarrierMap f (nachbinUnit x)) = f x
  rw [nachbinCarrierMap_nachbinUnit, nachbinUnitIso_symm_nachbinUnit]

omit [CompactSpace Z] in
/-- Uniqueness of continuous extensions from `X` along `nachbinUnit` into any Nachbin space `Z`.
-/
theorem nachbinLift_unique {g₁ g₂ : NachbinCarrier X →Co Z}
    (h : ∀ x : X, g₁ (nachbinUnit x) = g₂ (nachbinUnit x)) : g₁ = g₂ :=
  ContinuousOrderHom.ext fun y ↦
    congrFun (Continuous.ext_on denseRange_nachbinUnit g₁.continuous_toFun g₂.continuous_toFun
      (by rintro _ ⟨x, rfl⟩; exact h x)) y

/-- **Universal Mapping Property of the Nachbin Order-Compactification**: every continuous
monotone map `f : X →Co Z` into a Nachbin space `Z` extends uniquely to `NachbinCarrier X →Co Z`.
-/
theorem existsUnique_nachbin_extension (f : X →Co Z) :
    ∃! g : NachbinCarrier X →Co Z, g.comp nachbinUnitContinuousOrderHom = f :=
  ⟨nachbinLift f, ContinuousOrderHom.ext fun x ↦ nachbinLift_nachbinUnit f x, fun g hg ↦
    nachbinLift_unique fun x ↦ by
      rw [nachbinLift_nachbinUnit]
      exact (ContinuousOrderHom.comp_apply g nachbinUnitContinuousOrderHom x).symm.trans
        (DFunLike.congr_fun hg x)⟩

/-- Pointwise form of the universal mapping property of `NachbinCarrier X`. -/
theorem existsUnique_nachbin_extension_apply (f : X →Co Z) :
    ∃! g : NachbinCarrier X →Co Z, ∀ x : X, g (nachbinUnit x) = f x :=
  ⟨nachbinLift f, nachbinLift_nachbinUnit f, fun _ hg ↦
    nachbinLift_unique fun x ↦ (hg x).trans (nachbinLift_nachbinUnit f x).symm⟩

end LiftToNachbinSpace

section MaximalityInK

variable {X : Type u} [PartialOrder X] [TopologicalSpace X] [IsCompletelyOrderRegular X]

/-- Every order-compactification of `X` is dominated by `nachbinCompactification X`. -/
theorem le_nachbinCompactification (C : OrderCompactification X) :
    C ≤ nachbinCompactification X :=
  ⟨OrderCompactification.Hom.mkOfMapEmb (nachbinLift C.embContinuousOrderHom)
    fun x ↦ nachbinLift_nachbinUnit C.embContinuousOrderHom x⟩

namespace OrderCompactificationClass

/-- `OrderTop` instance on $\mathcal{K}(X)$ witnessed by `nachbinCompactification X`. -/
noncomputable instance instOrderTop : OrderTop (OrderCompactificationClass X) where
  top := mk (nachbinCompactification X)
  le_top := ind fun C ↦ le_nachbinCompactification C

/-- The top element of $\mathcal{K}(X)$ is the equivalence class of `nachbinCompactification X`.
-/
@[simp] theorem top_eq_mk_nachbinCompactification :
    (⊤ : OrderCompactificationClass X) = mk (nachbinCompactification X) := rfl

end OrderCompactificationClass

end MaximalityInK

end NachbinUniversalProperty

/-! ### 5. Strong order-zero-dimensionality and when $\eta_0 X \cong \eta X$ -/

section StrongOrderZeroDimensionality

section Definitions

variable {X : Type*} [Preorder X] [TopologicalSpace X]

/-- Two subsets `A` and `B` of `X` are *completely-order-separated* if `A` is an upset, `B` is a
downset, `A` and `B` are disjoint, and there is a continuous monotone map `f : X →Co [0, 1]`
taking value `1` on `A` and `0` on `B`. -/
@[expose] def AreCompletelyOrderSeparated (A B : Set X) : Prop :=
  IsUpperSet A ∧ IsLowerSet B ∧ Disjoint A B ∧
    ∃ f : X →Co Set.Icc (0 : ℝ) 1, (∀ x ∈ A, (f x : ℝ) = 1) ∧ (∀ x ∈ B, (f x : ℝ) = 0)

lemma areCompletelyOrderSeparated_def (A B : Set X) :
    AreCompletelyOrderSeparated A B =
      (IsUpperSet A ∧ IsLowerSet B ∧ Disjoint A B ∧
        ∃ f : X →Co Set.Icc (0 : ℝ) 1, (∀ x ∈ A, (f x : ℝ) = 1) ∧ (∀ x ∈ B, (f x : ℝ) = 0)) := rfl

@[simp, grind =] theorem areCompletelyOrderSeparated_iff {A B : Set X} :
    AreCompletelyOrderSeparated A B ↔
      IsUpperSet A ∧ IsLowerSet B ∧ Disjoint A B ∧
        ∃ f : X →Co Set.Icc (0 : ℝ) 1, (∀ x ∈ A, (f x : ℝ) = 1) ∧ (∀ x ∈ B, (f x : ℝ) = 0) :=
  Iff.rfl

/-- Construct `AreCompletelyOrderSeparated A B` from an upper set `A`, a lower set `B`, and a
separating continuous monotone map into `[0, 1]` (disjointness is automatic). -/
theorem AreCompletelyOrderSeparated.of_continuousOrderHom {A B : Set X} (hA : IsUpperSet A)
    (hB : IsLowerSet B) (f : X →Co Set.Icc (0 : ℝ) 1) (hfA : ∀ x ∈ A, (f x : ℝ) = 1)
    (hfB : ∀ x ∈ B, (f x : ℝ) = 0) : AreCompletelyOrderSeparated A B :=
  ⟨hA, hB, Set.disjoint_left.mpr fun x hxA hxB ↦ by linarith [hfA x hxA, hfB x hxB], f, hfA, hfB⟩

/-- Superlevel and sublevel sets `{x | b ≤ (f x : ℝ)}` and `{x | (f x : ℝ) ≤ a}` (`a < b`) of any
continuous monotone map `f : X →Co [0, 1]` are completely-order-separated. -/
theorem AreCompletelyOrderSeparated.of_continuousOrderHom_lt (f : X →Co Set.Icc (0 : ℝ) 1)
    {a b : ℝ} (hab : a < b) :
    AreCompletelyOrderSeparated {x : X | b ≤ (f x : ℝ)} {x : X | (f x : ℝ) ≤ a} :=
  AreCompletelyOrderSeparated.of_continuousOrderHom
    (fun _ _ hxy hx ↦ hx.trans (Subtype.coe_le_coe.mpr (f.monotone' hxy)))
    (fun _ _ hxy hy ↦ (Subtype.coe_le_coe.mpr (f.monotone' hxy)).trans hy)
    ((rescaleUnitInterval hab).comp f)
    (fun _ hx ↦ congrArg Subtype.val (rescaleUnitInterval_of_ge hab hx))
    (fun _ hx ↦ congrArg Subtype.val (rescaleUnitInterval_of_le hab hx))

variable (X) in
/-- A preordered topological space `X` satisfies the *strong Priestley separation axiom* if every
pair of completely-order-separated subsets `A, B` is separated by a clopen upper set `U` with
`A ⊆ U` and `B ⊆ Uᶜ`. -/
@[expose] def IsStronglyPriestleySeparated : Prop :=
  ∀ ⦃A B : Set X⦄, AreCompletelyOrderSeparated A B →
    ∃ U : ClopenUpperSet X, A ⊆ U ∧ B ⊆ (U : Set X)ᶜ

lemma isStronglyPriestleySeparated_def :
    IsStronglyPriestleySeparated X =
      ∀ ⦃A B : Set X⦄, AreCompletelyOrderSeparated A B →
        ∃ U : ClopenUpperSet X, A ⊆ U ∧ B ⊆ (U : Set X)ᶜ := rfl

@[simp, grind =] theorem isStronglyPriestleySeparated_iff :
    IsStronglyPriestleySeparated X ↔
      ∀ ⦃A B : Set X⦄, AreCompletelyOrderSeparated A B →
        ∃ U : ClopenUpperSet X, A ⊆ U ∧ B ⊆ (U : Set X)ᶜ := Iff.rfl

variable (X) in
/-- A preordered topological space `X` is *strongly-order-zero-dimensional* if it satisfies the
strong Priestley separation axiom. -/
class IsStronglyOrderZeroDimensional : Prop where
  /-- Every pair of completely-order-separated sets is separated by a clopen upper set. -/
  exists_clopenUpperSet_of_areCompletelyOrderSeparated :
    ∀ ⦃A B : Set X⦄, AreCompletelyOrderSeparated A B →
      ∃ U : ClopenUpperSet X, A ⊆ U ∧ B ⊆ (U : Set X)ᶜ

@[grind =] theorem isStronglyOrderZeroDimensional_iff_isStronglyPriestleySeparated :
    IsStronglyOrderZeroDimensional X ↔ IsStronglyPriestleySeparated X :=
  ⟨fun h ↦ h.exists_clopenUpperSet_of_areCompletelyOrderSeparated, fun h ↦ ⟨h⟩⟩

/-- Every discrete preordered topological space is strongly-order-zero-dimensional. -/
instance (priority := 100) IsStronglyOrderZeroDimensional.of_discreteTopology [DiscreteTopology X] :
    IsStronglyOrderZeroDimensional X where
  exists_clopenUpperSet_of_areCompletelyOrderSeparated _ _ hAB :=
    ⟨ClopenUpperSet.ofIsClopen _ (isClopen_discrete _) hAB.1, Set.Subset.rfl,
      hAB.2.2.1.subset_compl_left⟩

end Definitions

section StronglyZeroDimImpliesZeroDim

variable {X : Type*} [Preorder X] [TopologicalSpace X]

/-- Every completely-order-regular, strongly-order-zero-dimensional preordered space is
order-zero-dimensional. -/
theorem IsStronglyOrderZeroDimensional.isOrderZeroDimensional [IsCompletelyOrderRegular X]
    [IsStronglyOrderZeroDimensional X] : IsOrderZeroDimensional X := by
  have hp : PriestleySpace X := ⟨fun {x y} hxy ↦ by
    obtain ⟨f, hlt⟩ := IsCompletelyOrderRegular.exists_lt_of_not_le hxy
    have hlt' : (f y : ℝ) < (f x : ℝ) := Subtype.coe_lt_coe.mpr hlt
    obtain ⟨U, hAU, hBU⟩ :=
      IsStronglyOrderZeroDimensional.exists_clopenUpperSet_of_areCompletelyOrderSeparated
        (AreCompletelyOrderSeparated.of_continuousOrderHom_lt f hlt')
    exact ⟨U, U.isClopen, U.upper, hAU (le_rfl : (f x : ℝ) ≤ f x),
      fun hyU ↦ hBU (le_rfl : (f y : ℝ) ≤ f y) hyU⟩⟩
  refine @IsOrderZeroDimensional.mk X _ _ hp
    (isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨U, V, rfl⟩; exact (U.isClopen.diff V.isClopen).isOpen) fun x W hxW hW ↦ ?_)
  obtain ⟨f, g, hg_cont, hg_anti, hfx, hgx, hcompl⟩ :=
    IsCompletelyOrderRegular.exists_eq_one_eq_zero_of_isClosed hW.isClosed_compl
      (notMem_compl_iff.mpr hxW)
  let h : X →Co Set.Icc (0 : ℝ) 1 := continuousOrderHomOfAntitone g hg_cont hg_anti
  obtain ⟨U, hA₁U, hB₁U⟩ :=
    IsStronglyOrderZeroDimensional.exists_clopenUpperSet_of_areCompletelyOrderSeparated
      (AreCompletelyOrderSeparated.of_continuousOrderHom_lt f (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨V, hA₂V, hB₂V⟩ :=
    IsStronglyOrderZeroDimensional.exists_clopenUpperSet_of_areCompletelyOrderSeparated
      (AreCompletelyOrderSeparated.of_continuousOrderHom_lt h (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨(U : Set X) \ V, ⟨U, V, rfl⟩, ⟨hA₁U ?_, ?_⟩, fun y hyUV ↦ by_contra fun hyW ↦ ?_⟩
  · change (1 : ℝ) ≤ (f x : ℝ); rw [hfx]; exact le_rfl
  · exact hB₂V (show ((h x : Set.Icc (0 : ℝ) 1) : ℝ) ≤ 0 by simp [h, hgx])
  · rcases hcompl y hyW with hfy | hgy
    · exact hB₁U (show (f y : ℝ) ≤ 1 / 2 by rw [hfy]; norm_num) hyUV.1
    · exact hyUV.2 (hA₂V (show (1 / 2 : ℝ) ≤ ((h y : Set.Icc (0 : ℝ) 1) : ℝ) by
        simp [h, hgy]; norm_num))

end StronglyZeroDimImpliesZeroDim

section NachbinPriestleyTFAE

/-- Every compact Priestley space is strongly-order-zero-dimensional. -/
theorem PriestleySpace.isStronglyOrderZeroDimensional {X : Type*} [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [PriestleySpace X] :
    IsStronglyOrderZeroDimensional X where
  exists_clopenUpperSet_of_areCompletelyOrderSeparated A B := fun ⟨_, _, _, f, hfA, hfB⟩ ↦ by
    let F : Set X := {z : X | (1 : ℝ) ≤ (f z : ℝ)}
    let G : Set X := {z : X | (f z : ℝ) ≤ 0}
    have hFc : IsClosed F :=
      isClosed_le continuous_const (continuous_subtype_val.comp f.continuous_toFun)
    have hGc : IsClosed G :=
      isClosed_le (continuous_subtype_val.comp f.continuous_toFun) continuous_const
    have hFu : IsUpperSet F := fun _ _ hxy hx ↦ hx.trans (Subtype.coe_le_coe.mpr (f.monotone' hxy))
    have hGl : IsLowerSet G := fun _ _ hxy hy ↦ (Subtype.coe_le_coe.mpr (f.monotone' hxy)).trans hy
    have hdisj : Disjoint (upperClosure F : Set X) (lowerClosure G : Set X) := by
      refine Set.disjoint_left.mpr fun z hzF hzG ↦ ?_
      obtain ⟨u, hu, huz⟩ := mem_upperClosure.mp hzF
      obtain ⟨v, hv, hzv⟩ := mem_lowerClosure.mp hzG
      linarith [show (1 : ℝ) ≤ f z from hFu huz hu, show (f z : ℝ) ≤ 0 from hGl hzv hv]
    obtain ⟨U, hFU, hGU⟩ := PriestleySpace.exists_clopenUpperSet_of_disjoint_closed hFc hGc hdisj
    exact ⟨U, fun x hxA ↦ hFU (le_of_eq (hfA x hxA).symm),
      fun x hxB ↦ hGU (le_of_eq (hfB x hxB))⟩

/-- In any Nachbin space, Priestley separation, order-zero-dimensionality, and strong
order-zero-dimensionality are equivalent. -/
theorem nachbin_priestley_tfae {X : Type*} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [OrderClosedTopology X] :
    List.TFAE
      [PriestleySpace X, IsOrderZeroDimensional X, IsStronglyOrderZeroDimensional X] := by
  tfae_have 1 → 3 := fun _ ↦ PriestleySpace.isStronglyOrderZeroDimensional
  tfae_have 3 → 2 := fun _ ↦ IsStronglyOrderZeroDimensional.isOrderZeroDimensional
  tfae_have 2 → 1 := fun h ↦ h.toPriestleySpace
  tfae_finish

end NachbinPriestleyTFAE

section NachbinPriestleyCharacterization

private lemma priestleySpace_nachbinCarrier_of_stronglyOrderZeroDimensional {X : Type u}
    [PartialOrder X] [TopologicalSpace X]
    [IsStronglyOrderZeroDimensional X] : PriestleySpace (NachbinCarrier X) := by
  refine ⟨fun {p q} hnot ↦ ?_⟩
  have hnotval : ¬ p.val ≤ q.val := hnot
  rw [Pi.le_def, not_forall] at hnotval
  obtain ⟨f, hf⟩ := hnotval
  have hlt : (q.val f : ℝ) < (p.val f : ℝ) := lt_of_not_ge (Subtype.coe_le_coe.not.mp hf)
  let r₁ : ℝ := (2 * (q.val f : ℝ) + (p.val f : ℝ)) / 3
  let r₂ : ℝ := ((q.val f : ℝ) + 2 * (p.val f : ℝ)) / 3
  have hqr₁ : (q.val f : ℝ) < r₁ := by dsimp [r₁]; linarith
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂p : r₂ < (p.val f : ℝ) := by dsimp [r₂]; linarith
  obtain ⟨U, hAU, hBU⟩ :=
    IsStronglyOrderZeroDimensional.exists_clopenUpperSet_of_areCompletelyOrderSeparated
      (AreCompletelyOrderSeparated.of_continuousOrderHom_lt f hr₁₂)
  let χ := clopenUpperSetIndicatorIcc U
  let W : Set (NachbinCarrier X) := {z : NachbinCarrier X | z.val χ = 1}
  have hcont_val : ∀ k : X →Co Set.Icc (0 : ℝ) 1,
      Continuous (fun z : NachbinCarrier X ↦ z.val k) :=
    fun k ↦ (continuous_apply k).comp NachbinCarrier.continuous_val
  have hzero_or_one : ∀ z : NachbinCarrier X, z.val χ = 0 ∨ z.val χ = 1 := by
    have hcl : IsClosed {z : NachbinCarrier X | z.val χ ∈ ({0, 1} : Set (Set.Icc (0 : ℝ) 1))} :=
      ((isClosed_singleton.union isClosed_singleton).preimage (hcont_val χ))
    intro z
    exact closure_minimal
      (by rintro _ ⟨x, rfl⟩; exact clopenUpperSetIndicatorIcc_eq_zero_or_one U x)
      hcl (denseRange_nachbinUnit z)
  have hupper_bd : ∀ z : NachbinCarrier X, (z.val f : ℝ) ≤ max r₂ (z.val χ : ℝ) := by
    have hcl : IsClosed {z : NachbinCarrier X | (z.val f : ℝ) ≤ max r₂ (z.val χ : ℝ)} :=
      isClosed_le (continuous_subtype_val.comp (hcont_val f))
        (continuous_const.max (continuous_subtype_val.comp (hcont_val χ)))
    intro z
    refine closure_minimal ?_ hcl (denseRange_nachbinUnit z)
    rintro _ ⟨x, rfl⟩
    by_cases hxU : x ∈ U
    · have hχ1 : (nachbinUnit x).val χ = 1 := clopenUpperSetIndicatorIcc_of_mem U hxU
      change (f x : ℝ) ≤ max r₂ ((nachbinUnit x).val χ : ℝ)
      rw [hχ1, Set.Icc.coe_one]
      exact le_trans (f x).2.2 (le_max_right r₂ 1)
    · have hfxlt : (f x : ℝ) < r₂ := lt_of_not_ge fun hge ↦ hxU (hAU hge)
      exact le_max_of_le_left hfxlt.le
  have hlower_bd : ∀ z : NachbinCarrier X, min r₁ (z.val χ : ℝ) ≤ (z.val f : ℝ) := by
    have hcl : IsClosed {z : NachbinCarrier X | min r₁ (z.val χ : ℝ) ≤ (z.val f : ℝ)} :=
      isClosed_le (continuous_const.min (continuous_subtype_val.comp (hcont_val χ)))
        (continuous_subtype_val.comp (hcont_val f))
    intro z
    refine closure_minimal ?_ hcl (denseRange_nachbinUnit z)
    rintro _ ⟨x, rfl⟩
    by_cases hxU : x ∈ U
    · have hrf : r₁ < (f x : ℝ) := lt_of_not_ge fun hle ↦ hBU hle hxU
      exact le_trans (min_le_left _ _) hrf.le
    · have hχ0 : (nachbinUnit x).val χ = 0 := clopenUpperSetIndicatorIcc_of_notMem U hxU
      exact le_trans (min_le_right r₁ ((nachbinUnit x).val χ : ℝ))
        (by rw [hχ0, Set.Icc.coe_zero]; exact (f x).2.1)
  have hWcl : IsClosed W := isClosed_singleton.preimage (hcont_val χ)
  have hWop : IsOpen W := by
    have hcompl : W = {z : NachbinCarrier X | z.val χ = 0}ᶜ := by
      ext z
      rcases hzero_or_one z with hz | hz <;> simp [W, hz]
    rw [hcompl]
    exact (isClosed_singleton.preimage (hcont_val χ)).isOpen_compl
  have hWup : IsUpperSet W := fun z₁ z₂ hle hz₁ ↦
    le_antisymm (z₂.val χ).2.2 (hz₁ ▸ hle χ)
  refine ⟨W, ⟨hWcl, hWop⟩, hWup, ?_, ?_⟩
  · rcases hzero_or_one p with hp0 | hp1
    · exfalso
      have hpbd := hupper_bd p
      rw [hp0, Set.Icc.coe_zero] at hpbd
      exact (max_lt hr₂p (lt_of_le_of_lt (q.val f).2.1 hlt)).not_ge hpbd
    · exact hp1
  · intro hq1
    have hqbd := hlower_bd q
    change q.val χ = 1 at hq1
    rw [hq1, Set.Icc.coe_one] at hqbd
    exact (lt_min hqr₁ (lt_of_lt_of_le hlt (p.val f).2.2)).not_ge hqbd

private lemma stronglyOrderZeroDimensional_of_priestleySpace_nachbinCarrier {X : Type u}
    [PartialOrder X] [TopologicalSpace X] [PriestleySpace (NachbinCarrier X)] :
    IsStronglyOrderZeroDimensional X where
  exists_clopenUpperSet_of_areCompletelyOrderSeparated A B hAB := by
    obtain ⟨_, _, _, f, hfA, hfB⟩ := hAB
    let g : NachbinCarrier X →Co Set.Icc (0 : ℝ) 1 := nachbinLift f
    have hmono : IsStronglyOrderZeroDimensional (NachbinCarrier X) :=
      PriestleySpace.isStronglyOrderZeroDimensional
    let A' : Set (NachbinCarrier X) := {z : NachbinCarrier X | (1 : ℝ) ≤ (g z : ℝ)}
    let B' : Set (NachbinCarrier X) := {z : NachbinCarrier X | (g z : ℝ) ≤ 0}
    have hsep : AreCompletelyOrderSeparated A' B' :=
      AreCompletelyOrderSeparated.of_continuousOrderHom
        (fun _ _ hxy hx ↦ hx.trans (Subtype.coe_le_coe.mpr (g.monotone' hxy)))
        (fun _ _ hxy hy ↦ (Subtype.coe_le_coe.mpr (g.monotone' hxy)).trans hy)
        g (fun z hz ↦ le_antisymm (g z).2.2 hz) (fun z hz ↦ le_antisymm hz (g z).2.1)
    obtain ⟨W, hAW, hBW⟩ :=
      @IsStronglyOrderZeroDimensional.exists_clopenUpperSet_of_areCompletelyOrderSeparated
        (NachbinCarrier X) _ _ hmono A' B' hsep
    refine ⟨ClopenUpperSet.comap nachbinUnitContinuousOrderHom W, fun x hxA ↦ hAW ?_,
      fun x hxB ↦ hBW ?_⟩
    · change (1 : ℝ) ≤ (g (nachbinUnit x) : ℝ)
      rw [nachbinLift_nachbinUnit, hfA x hxA]
    · change (g (nachbinUnit x) : ℝ) ≤ 0
      rw [nachbinLift_nachbinUnit, hfB x hxB]

private noncomputable def priestleySpectrumEquivNachbinCarrier {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [PriestleySpace (NachbinCarrier X)] :
    {e : PriestleySpectrum (ClopenUpperSet X) ≃ₑ NachbinCarrier X //
      ∀ x : X, e (evalPriestleySpectrum x) = nachbinUnit x} := by
  let φ : PriestleySpectrum (ClopenUpperSet X) →Co NachbinCarrier X :=
    (evalPriestleyIso (NachbinCarrier X)).symm.toEsakiaHom.toContinuousOrderHom.comp
      (PriestleySpectrum.comap (ClopenUpperSet.comap nachbinUnitContinuousOrderHom))
  have hφ : ∀ x : X, φ (evalPriestleySpectrum x) = nachbinUnit x := fun x ↦ by
    change (evalPriestleyIso (NachbinCarrier X)).symm
      (PriestleySpectrum.comap (ClopenUpperSet.comap nachbinUnitContinuousOrderHom)
        (evalPriestleySpectrum x)) = nachbinUnit x
    rw [comap_comap_evalPriestleySpectrum, nachbinUnitContinuousOrderHom_apply,
      ← evalPriestleyIso_apply, EsakiaIso.symm_apply_apply]
  let ψ : NachbinCarrier X →Co PriestleySpectrum (ClopenUpperSet X) :=
    nachbinLift evalPriestleyContinuousOrderHom
  have hψ : ∀ x : X, ψ (nachbinUnit x) = evalPriestleySpectrum x := fun x ↦
    nachbinLift_nachbinUnit evalPriestleyContinuousOrderHom x
  have hφψ : ∀ z : NachbinCarrier X, φ (ψ z) = z := fun z ↦
    congrFun (Continuous.ext_on denseRange_nachbinUnit
      (φ.continuous_toFun.comp ψ.continuous_toFun) continuous_id
      (by rintro _ ⟨x, rfl⟩; simp [hψ x, hφ x])) z
  have hψφ : ∀ P : PriestleySpectrum (ClopenUpperSet X), ψ (φ P) = P := fun P ↦
    congrFun (Continuous.ext_on denseRange_evalPriestleySpectrum
      (ψ.continuous_toFun.comp φ.continuous_toFun) continuous_id
      (by rintro _ ⟨x, rfl⟩; simp [hφ x, hψ x])) P
  refine ⟨⟨⟨⟨φ, ψ, hψφ, hφψ⟩, fun {P Q} ↦
    ⟨fun hPQ ↦ hψφ P ▸ hψφ Q ▸ ψ.monotone' hPQ, fun hPQ ↦ φ.monotone' hPQ⟩⟩,
    φ.continuous_toFun, ψ.continuous_toFun⟩, hφ⟩

/-- Characterization of strong order-zero-dimensionality for a partially ordered topological space
`X` in terms of Priestleyness of `NachbinCarrier X` and order-homeomorphism
`PriestleySpectrum (ClopenUpperSet X) ≃ₑ NachbinCarrier X` (when `X` is completely-order-regular,
`NachbinCarrier X` is the Nachbin order-compactification $\eta X$). -/
theorem stronglyOrderZeroDimensional_tfae {X : Type u} [PartialOrder X] [TopologicalSpace X] :
    List.TFAE
      [IsStronglyOrderZeroDimensional X,
        PriestleySpace (NachbinCarrier X),
        ∃ e : PriestleySpectrum (ClopenUpperSet X) ≃ₑ NachbinCarrier X,
          ∀ x : X, e (evalPriestleySpectrum x) = nachbinUnit x,
        Nonempty (PriestleySpectrum (ClopenUpperSet X) ≃ₑ NachbinCarrier X)] := by
  tfae_have 1 → 2 := fun _ ↦ priestleySpace_nachbinCarrier_of_stronglyOrderZeroDimensional
  tfae_have 2 → 3 := fun _ ↦
    let ⟨e, he⟩ := priestleySpectrumEquivNachbinCarrier (X := X)
    ⟨e, he⟩
  tfae_have 3 → 4 := fun ⟨e, _⟩ ↦ ⟨e⟩
  tfae_have 4 → 2 := fun ⟨e⟩ ↦ (isTopOrderEmbedding_esakiaIso e.symm).priestleySpace
  tfae_have 2 → 1 := fun _ ↦ stronglyOrderZeroDimensional_of_priestleySpace_nachbinCarrier
  tfae_finish

/-- For an order-zero-dimensional poset `X`, `X` is strongly-order-zero-dimensional if and only if
its Banaschewski–Priestley compactification $\eta_0 X$ equals its Nachbin compactification
$\eta X$ in $\mathcal{K}(X)$. -/
theorem isStronglyOrderZeroDimensional_iff_banaschewskiPriestley_eq_nachbinCompactification
    {X : Type u} [PartialOrder X] [TopologicalSpace X] [IsOrderZeroDimensional X] :
    IsStronglyOrderZeroDimensional X ↔
      OrderCompactificationClass.mk (OrderCompactification.banaschewskiPriestley X) =
        OrderCompactificationClass.mk (nachbinCompactification X) := by
  rw [OrderCompactificationClass.mk_eq_mk_iff]
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hp : PriestleySpace (NachbinCarrier X) :=
      @priestleySpace_nachbinCarrier_of_stronglyOrderZeroDimensional X _ _ h
    obtain ⟨e, he⟩ := @priestleySpectrumEquivNachbinCarrier X _ _ hp
    exact ⟨OrderCompactification.Equiv.mkOfMapEmb e he⟩
  · let e' : PriestleySpectrum (ClopenUpperSet X) ≃ₑ NachbinCarrier X := e.toEsakiaIso
    have hp : PriestleySpace (NachbinCarrier X) :=
      (isTopOrderEmbedding_esakiaIso e'.symm).priestleySpace
    exact @stronglyOrderZeroDimensional_of_priestleySpace_nachbinCarrier X _ _ hp

/-- Equivalent order-compactifications simultaneously satisfy `IsNOrderCompactification`. -/
theorem OrderCompactification.Equiv.isNOrderCompactification_iff
    {X : Type u} [PartialOrder X] [TopologicalSpace X]
    {C₁ C₂ : OrderCompactification X} (e : C₁.Equiv C₂) :
    IsNOrderCompactification C₁.emb ↔ IsNOrderCompactification C₂.emb := by
  have imp {A B : OrderCompactification X} (φ : A.Equiv B)
      (hA : IsNOrderCompactification A.emb) : IsNOrderCompactification B.emb := by
    rw [isNOrderCompactification_iff_subset_closure] at hA ⊢
    refine ⟨B.isOrderCompactification_emb, fun pq hpq ↦ ?_⟩
    have hle : φ.symm pq.1 ≤ φ.symm pq.2 := φ.symm.toEsakiaIso.map_le_map_iff.mpr hpq
    have hcont : Continuous (Prod.map (φ : A → B) (φ : A → B)) :=
      φ.toEsakiaIso.continuous_toFun.prodMap φ.toEsakiaIso.continuous_toFun
    have hmem : Prod.map (φ : A → B) (φ : A → B) (φ.symm pq.1, φ.symm pq.2) ∈
        closure (Prod.map (φ : A → B) (φ : A → B) ''
          (Prod.map A.emb A.emb '' {ab : X × X | ab.1 ≤ ab.2})) :=
      image_closure_subset_closure_image hcont ⟨_, hA.2 hle, rfl⟩
    have hpq_eq : Prod.map (φ : A → B) (φ : A → B) (φ.symm pq.1, φ.symm pq.2) = pq :=
      Prod.ext (φ.apply_symm_apply pq.1) (φ.apply_symm_apply pq.2)
    have hset : Prod.map (φ : A → B) (φ : A → B) ''
        (Prod.map A.emb A.emb '' {ab : X × X | ab.1 ≤ ab.2}) =
        Prod.map B.emb B.emb '' {ab : X × X | ab.1 ≤ ab.2} := by
      rw [← Set.image_comp]; congr 1; ext ⟨a, b⟩ <;> simp [φ.map_emb]
    rwa [hpq_eq, hset] at hmem
  exact ⟨imp e, imp e.symm⟩

/-- For an order-zero-dimensional and strongly-order-zero-dimensional poset `X` (where
$\eta X \cong \eta_0 X$), the Nachbin order-compactification $\eta X$ is an
N-order-compactification if and only if $\mathsf{ClopUp}(X)$ is an N-basis. -/
theorem isNOrderCompactification_nachbinCompactification_iff_isNBasis
    {X : Type u} [PartialOrder X] [TopologicalSpace X] [IsOrderZeroDimensional X]
    [IsStronglyOrderZeroDimensional X] :
    IsNOrderCompactification (nachbinCompactification X).emb ↔
      (PriestleyBasis.clopenUpperSetPriestleyBasis X).IsNBasis := by
  have heq := (isStronglyOrderZeroDimensional_iff_banaschewskiPriestley_eq_nachbinCompactification
    (X := X)).mp ‹IsStronglyOrderZeroDimensional X›
  obtain ⟨e⟩ := OrderCompactificationClass.mk_eq_mk_iff.mp heq
  rw [← e.isNOrderCompactification_iff]
  change IsNOrderCompactification (PriestleyOrderCompactification.etaZero X).emb ↔ _
  rw [PriestleyOrderCompactification.isNOrderCompactification_iff_isNBasis,
    PriestleyOrderCompactification.priestleyBasis_etaZero]

end NachbinPriestleyCharacterization

end StrongOrderZeroDimensionality

/-! ### 6. Concrete non-vacuity and separation benchmarks -/

section SeparationWitnesses

/-- The compact unit interval `[0, 1]` is completely-order-regular. -/
theorem isCompletelyOrderRegular_unitInterval :
    IsCompletelyOrderRegular (Set.Icc (0 : ℝ) 1) :=
  inferInstance

/-- The compact unit interval `[0, 1]` is not strongly-order-zero-dimensional, separating
complete-order-regularity from strong-order-zero-dimensionality. -/
theorem not_isStronglyOrderZeroDimensional_unitInterval :
    ¬ IsStronglyOrderZeroDimensional (Set.Icc (0 : ℝ) 1) := fun h ↦ by
  have hp : PriestleySpace (Set.Icc (0 : ℝ) 1) :=
    (@IsStronglyOrderZeroDimensional.isOrderZeroDimensional (Set.Icc (0 : ℝ) 1) _ _
      inferInstance h).toPriestleySpace
  have : TotallySeparatedSpace (Set.Icc (0 : ℝ) 1) := PriestleySpace.toTotallySeparatedSpace
  exact not_subsingleton (Set.Icc (0 : ℝ) 1) subsingleton_of_preconnected_totallyDisconnected

/-- The compact Cantor poset cube `ℕ → Bool` is strongly-order-zero-dimensional. -/
theorem isStronglyOrderZeroDimensional_nat_bool :
    IsStronglyOrderZeroDimensional (ℕ → Bool) := by
  have hp : PriestleySpace (ℕ → Bool) := ⟨fun {x y} hxy ↦ by
    rw [Pi.le_def, not_forall] at hxy
    obtain ⟨i, hi⟩ := hxy
    obtain ⟨U, hcl, hup, hx, hy⟩ := exists_isClopen_upper_of_not_le hi
    exact ⟨Function.eval i ⁻¹' U, hcl.preimage (continuous_apply i),
      hup.preimage (fun _ _ h ↦ h i), hx, hy⟩⟩
  exact PriestleySpace.isStronglyOrderZeroDimensional

end SeparationWitnesses

end Papers.arxiv_2512_22042
