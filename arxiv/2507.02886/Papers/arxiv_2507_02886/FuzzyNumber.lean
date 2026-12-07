module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Kim Nhung Dang, Benedikt Peterseim,
   Milan Lopuhaä-Zwakenberg, Mariëlle Stoelinga, "Fuzzy Fault Trees: the Fast and the Formal",
   arXiv:2507.02886 (v2), https://arxiv.org/abs/2507.02886v2, DOI:
   https://doi.org/10.1007/978-3-032-05792-1_14. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.CompositionalInference
public import PaperLib.Logic.ManyValued.FuzzyNumber
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.CompleteLatticeIntervals

import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Tactic

/-!
# Fuzzy Elements, Fuzzy Numbers, and Zadeh's Extension Principle

This module formalizes Section 3 (and the finite-support fuzzy probability notation from Section 5)
of *Fuzzy Fault Trees: the Fast and the Formal* (`arXiv:2507.02886v2`) on the canonical
`PaperLib` carrier `FuzzySet.LFuzzySet unitInterval` under standard Lean axioms:

1. **Fuzzy elements and classes of fuzzy numbers**:
   `FuzzyElem X` (`FuzzySet.LFuzzySet unitInterval X`), `FuzzyNumber` (`FuzzyElem ℝ`), crisp and
   finite-support constructors `FuzzyElem.crisp` (bridged to `crispFuzzySet`) and
   `FuzzyElem.ofFinSupport`, domain conversions `FuzzyElem.toRealFuzzy`,
   `FuzzyElem.restrictUnitInterval`, and `FuzzyElem.restrictSet`, and parametrized fuzzy-number
   families `trap`, `tri` (bridged to `FuzzySet.triangularMembership` and
   `FuzzySet.IsAdmissibleFuzzySet`), `intervalFuzzy`, and `gauss` (`0 < d`).
2. **Zadeh's extension principle, disjoint-block composition, and fuzzy arithmetic**:
   `zadehExt` (bridged to `FuzzySet.zadehExtensionMembership`), `zadehExt₁` (bridged to
   `FuzzySet.LFuzzySet.map`), `zadehExt₂`, `zadehExtFin`, crisp preservation `zadehExt_crisp`,
   reindexing equivalences, unconditional disjoint-block composition (`zadehExt_comp_sigma`,
   `zadehExt_comp_partition`), and Zadeh-extended arithmetic operations (`fuzzyAdd`, `fuzzySub`,
   `fuzzyMul`, `fuzzyProd`, `fuzzyUnitCompl`, `fuzzyUnitProd`).

## Main declarations

- `Papers.arxiv_2507_02886.FuzzyElem`, `Papers.arxiv_2507_02886.FuzzyNumber`,
  `Papers.arxiv_2507_02886.FuzzyElem.crisp`, `Papers.arxiv_2507_02886.FuzzyElem.ofFinSupport`,
  `Papers.arxiv_2507_02886.FuzzyElem.toRealFuzzy`,
  `Papers.arxiv_2507_02886.FuzzyElem.restrictUnitInterval`,
  `Papers.arxiv_2507_02886.trap`, `Papers.arxiv_2507_02886.tri`,
  `Papers.arxiv_2507_02886.intervalFuzzy`, `Papers.arxiv_2507_02886.gauss`
- `Papers.arxiv_2507_02886.zadehExt`, `Papers.arxiv_2507_02886.zadehExt₁`,
  `Papers.arxiv_2507_02886.zadehExt₂`, `Papers.arxiv_2507_02886.zadehExtFin`,
  `Papers.arxiv_2507_02886.zadehExt₁_eq_map`,
  `Papers.arxiv_2507_02886.coe_zadehExt_eq_zadehExtensionMembership`,
  `Papers.arxiv_2507_02886.zadehExt_comp_sigma`,
  `Papers.arxiv_2507_02886.zadehExt_comp_partition`
- `Papers.arxiv_2507_02886.fuzzyAdd`, `Papers.arxiv_2507_02886.fuzzySub`,
  `Papers.arxiv_2507_02886.fuzzyMul`, `Papers.arxiv_2507_02886.fuzzyProd`,
  `Papers.arxiv_2507_02886.fuzzyUnitCompl`, `Papers.arxiv_2507_02886.fuzzyUnitProd`,
  `Papers.arxiv_2507_02886.toRealFuzzy_fuzzyUnitCompl`,
  `Papers.arxiv_2507_02886.toRealFuzzy_fuzzyUnitProd`

## Source correspondence

- `sections/fuzzy_theory.tex`, `\label{sec:fundamentals_fuzzy}` (lines 32–68): `FuzzyElem`,
  `FuzzyNumber`, `trap`, `tri`, `coe_tri_eq_triangularMembership`, `intervalFuzzy`, `gauss`.
- `sections/fuzzy_theory.tex`, `\label{def:extension_principle}` (lines 94–166): `zadehExt`,
  `zadehExt₁`, `zadehExt₂`, `zadehExtFin`, `zadehExt₁_eq_map`,
  `coe_zadehExt_eq_zadehExtensionMembership`, `zadehExt_apply_of_notMem_range`,
  `zadehExt₁_apply_of_injective`, `zadehExt_crisp`, `zadehExt_comp_sigma`,
  `zadehExt_comp_partition`, `fuzzyAdd`, `fuzzySub`, `fuzzyMul`, `fuzzyProd`, `fuzzyUnitCompl`,
  `fuzzyUnitProd`.
- `sections/calculation.tex` (lines 44, 51–60): `FuzzyElem.crisp`, `FuzzyElem.ofFinSupport`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_02886

/-! ### 1. Fuzzy elements and classes of fuzzy numbers -/

/-- A fuzzy element of a type `X` ($\mathbf{F}(X)$), represented on the canonical
`unitInterval`-valued $L$-fuzzy set carrier `FuzzySet.LFuzzySet unitInterval X`. -/
abbrev FuzzyElem (X : Type*) : Type _ := FuzzySet.LFuzzySet unitInterval X

/-- A fuzzy number is a fuzzy element of `ℝ`, i.e., `FuzzySet.LFuzzySet unitInterval ℝ`. -/
abbrev FuzzyNumber : Type := FuzzyElem ℝ

/-- Pointwise extensionality for `FuzzyElem X`. -/
theorem FuzzyElem.ext {X : Type*} {x y : FuzzyElem X} (h : ∀ a, x a = y a) : x = y :=
  FuzzySet.LFuzzySet.ext (funext h)

/-- The crisp fuzzy element concentrated at `c : X`, assigning `1` at `c` and `0` elsewhere. -/
noncomputable def FuzzyElem.crisp {X : Type*} (c : X) : FuzzyElem X :=
  ⟨fun x ↦ @ite _ (x = c) (Classical.propDecidable _) 1 0⟩

theorem FuzzyElem.crisp_def {X : Type*} (c : X) :
    FuzzyElem.crisp c = ⟨fun x ↦ @ite _ (x = c) (Classical.propDecidable _) 1 0⟩ := by rfl

/-- Evaluation of `FuzzyElem.crisp` as an `if`-expression under any `Decidable` instance. -/
theorem FuzzyElem.crisp_apply_eq_ite {X : Type*} (c x : X) [Decidable (x = c)] :
    FuzzyElem.crisp c x = if x = c then 1 else 0 := by
  change @ite _ (x = c) (Classical.propDecidable _) 1 0 = if x = c then 1 else 0; congr

@[simp, grind =]
theorem FuzzyElem.crisp_self {X : Type*} (c : X) : FuzzyElem.crisp c c = 1 := by
  classical
  simp [FuzzyElem.crisp_apply_eq_ite]

theorem FuzzyElem.crisp_of_ne {X : Type*} {c x : X} (h : x ≠ c) : FuzzyElem.crisp c x = 0 := by
  classical
  rw [FuzzyElem.crisp_apply_eq_ite]; split_ifs with hEq
  · exact (h hEq).elim
  · rfl

/-- Bridge to `crispFuzzySet` from `PaperLib.Logic.ManyValued.CompositionalInference`:
`FuzzyElem.crisp c` has membership function `crispFuzzySet {c}`. -/
theorem FuzzyElem.coe_crisp_eq_crispFuzzySet {X : Type*} (c : X) :
    ⇑(FuzzyElem.crisp c) = crispFuzzySet ({c} : Set X) := by
  classical
  funext x
  rw [FuzzyElem.crisp_apply_eq_ite, crispFuzzySet_apply]
  simp

/-- Every `FuzzyElem.crisp c` is both crisp (`IsCrispFuzzySet`) and normal (`IsNormalFuzzySet`). -/
theorem FuzzyElem.isCrisp_and_isNormal_crisp {X : Type*} (c : X) :
    IsCrispFuzzySet ⇑(FuzzyElem.crisp c) ∧ IsNormalFuzzySet ⇑(FuzzyElem.crisp c) := by
  rw [FuzzyElem.coe_crisp_eq_crispFuzzySet]
  exact ⟨isCrispFuzzySet_crispFuzzySet {c},
    isNormalFuzzySet_crispFuzzySet_iff.mpr (Set.singleton_nonempty c)⟩

/-- A fuzzy element specified by a finite list of `(value, degree)` pairs, assigning the listed
membership degree on listed points and `0` elsewhere. -/
noncomputable def FuzzyElem.ofFinSupport {X : Type*} : List (X × unitInterval) → FuzzyElem X
  | [] => ⟨fun _ ↦ 0⟩
  | (x₀, a₀) :: tail =>
      ⟨fun x ↦ @ite _ (x = x₀) (Classical.propDecidable _) a₀ (ofFinSupport tail x)⟩

@[simp, grind =] theorem FuzzyElem.ofFinSupport_nil {X : Type*} (x : X) :
    FuzzyElem.ofFinSupport ([] : List (X × unitInterval)) x = 0 := by rfl

theorem FuzzyElem.ofFinSupport_cons {X : Type*} (p : X × unitInterval)
    (tail : List (X × unitInterval)) (x : X) [Decidable (x = p.1)] :
    FuzzyElem.ofFinSupport (p :: tail) x =
      if x = p.1 then p.2 else FuzzyElem.ofFinSupport tail x := by
  rcases p with ⟨x₀, a₀⟩
  change @ite _ (x = x₀) (Classical.propDecidable _) a₀ (ofFinSupport tail x) =
    if x = x₀ then a₀ else ofFinSupport tail x
  congr

/-- Outside the listed first-coordinate support, `FuzzyElem.ofFinSupport` evaluates to `0`. -/
theorem FuzzyElem.ofFinSupport_apply_of_notMem {X : Type*} {l : List (X × unitInterval)} {x : X}
    (hx : x ∉ l.map Prod.fst) : FuzzyElem.ofFinSupport l x = 0 := by
  classical
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.map_cons, List.mem_cons, not_or] at hx
    rw [FuzzyElem.ofFinSupport_cons]; split_ifs with hEq
    · exact (hx.1 hEq).elim
    · exact ih hx.2

/-- When first coordinates are pairwise distinct, `FuzzyElem.ofFinSupport l` evaluates to `a`
whenever `(x, a) ∈ l`. -/
theorem FuzzyElem.ofFinSupport_apply_of_mem {X : Type*} {l : List (X × unitInterval)} {x : X}
    {a : unitInterval} (hnodup : (l.map Prod.fst).Nodup) (hmem : (x, a) ∈ l) :
    FuzzyElem.ofFinSupport l x = a := by
  classical
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup; rw [List.mem_cons] at hmem
    rw [FuzzyElem.ofFinSupport_cons]; rcases hmem with rfl | htl
    · simp
    · split_ifs with hEq
      · exact (hnodup.1 (hEq ▸ List.mem_map_of_mem htl)).elim
      · exact ih hnodup.2 htl

@[simp] theorem FuzzyElem.ofFinSupport_singleton_one {X : Type*} (c : X) :
    FuzzyElem.ofFinSupport [(c, (1 : unitInterval))] = FuzzyElem.crisp c := by
  classical
  refine FuzzyElem.ext fun x ↦ ?_
  rw [FuzzyElem.ofFinSupport_cons, FuzzyElem.ofFinSupport_nil, FuzzyElem.crisp_apply_eq_ite]

/-- Extends a fuzzy element of `[0, 1]` to a `FuzzyNumber` on `ℝ` by zero outside `[0, 1]`. -/
noncomputable def FuzzyElem.toRealFuzzy (μ : FuzzyElem unitInterval) : FuzzyNumber :=
  ⟨fun t ↦ if ht : t ∈ unitInterval then μ ⟨t, ht⟩ else 0⟩

theorem FuzzyElem.toRealFuzzy_def (μ : FuzzyElem unitInterval) :
    FuzzyElem.toRealFuzzy μ = ⟨fun t ↦ if ht : t ∈ unitInterval then μ ⟨t, ht⟩ else 0⟩ := by rfl

/-- Restricts a `FuzzyNumber` on `ℝ` to a fuzzy element of `unitInterval`. -/
def FuzzyElem.restrictUnitInterval (μ : FuzzyNumber) : FuzzyElem unitInterval := ⟨fun x ↦ μ x.1⟩

@[simp, grind =] theorem FuzzyElem.restrictUnitInterval_apply (μ : FuzzyNumber)
    (x : unitInterval) : FuzzyElem.restrictUnitInterval μ x = μ x.1 := by rfl

theorem FuzzyElem.toRealFuzzy_of_mem (μ : FuzzyElem unitInterval) {t : ℝ} (ht : t ∈ unitInterval) :
    FuzzyElem.toRealFuzzy μ t = μ ⟨t, ht⟩ := by
  rw [FuzzyElem.toRealFuzzy_def, FuzzySet.LFuzzySet.mk_apply]; split_ifs; rfl

@[simp, grind =] theorem FuzzyElem.toRealFuzzy_coe (μ : FuzzyElem unitInterval)
    (x : unitInterval) : FuzzyElem.toRealFuzzy μ (x : ℝ) = μ x :=
  FuzzyElem.toRealFuzzy_of_mem μ x.2

@[simp] theorem FuzzyElem.toRealFuzzy_of_notMem (μ : FuzzyElem unitInterval) {t : ℝ}
    (ht : t ∉ unitInterval) : FuzzyElem.toRealFuzzy μ t = 0 := by
  rw [FuzzyElem.toRealFuzzy_def, FuzzySet.LFuzzySet.mk_apply]
  exact dite_eq_right_iff.mpr fun hmem ↦ (ht hmem).elim

@[simp, grind =] theorem FuzzyElem.restrictUnitInterval_toRealFuzzy
    (μ : FuzzyElem unitInterval) : FuzzyElem.restrictUnitInterval (FuzzyElem.toRealFuzzy μ) = μ :=
  FuzzyElem.ext fun x ↦ FuzzyElem.toRealFuzzy_coe μ x

@[simp] theorem FuzzyElem.toRealFuzzy_crisp (c : unitInterval) :
    FuzzyElem.toRealFuzzy (FuzzyElem.crisp c) = FuzzyElem.crisp (c : ℝ) := by
  classical
  refine FuzzyElem.ext fun t ↦ ?_
  by_cases ht : t ∈ unitInterval
  · rw [FuzzyElem.toRealFuzzy_of_mem _ ht, FuzzyElem.crisp_apply_eq_ite,
      FuzzyElem.crisp_apply_eq_ite]; simp [Subtype.ext_iff]
  · rw [FuzzyElem.toRealFuzzy_of_notMem _ ht, FuzzyElem.crisp_of_ne]
    exact fun hEq ↦ ht (hEq ▸ c.2)

/-- Restricts a `FuzzyNumber` on `ℝ` to any subset `I : Set ℝ`. -/
def FuzzyElem.restrictSet (x : FuzzyNumber) (I : Set ℝ) : FuzzyElem I := ⟨fun t ↦ x t.1⟩

@[simp, grind =] theorem FuzzyElem.restrictSet_apply (x : FuzzyNumber) (I : Set ℝ) (t : I) :
    FuzzyElem.restrictSet x I t = x t.1 := by rfl

@[simp] theorem FuzzyElem.restrictSet_toRealFuzzy_unitInterval (μ : FuzzyElem unitInterval) :
    FuzzyElem.restrictSet (FuzzyElem.toRealFuzzy μ) unitInterval = μ :=
  FuzzyElem.ext fun t ↦ FuzzyElem.toRealFuzzy_coe μ t

/-- The trapezoidal fuzzy number with parameters `a ≤ b ≤ c ≤ d`: equal to `1` on `[b, c]`,
`(x - a) / (b - a)` on `(a, b)`, `(d - x) / (d - c)` on `(c, d)`, and `0` elsewhere. -/
noncomputable def trap (a b c d : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : FuzzyNumber :=
  ⟨fun x ↦
    if (Set.projIcc b c hbc x : ℝ) = x then 1
    else if h₁ : a < x ∧ x < b then
      ⟨(x - a) / (b - a), unitInterval.div_mem (sub_nonneg.mpr h₁.1.le)
        (sub_nonneg.mpr hab) (sub_le_sub_right h₁.2.le a)⟩
    else if h₂ : c < x ∧ x < d then
      ⟨(d - x) / (d - c), unitInterval.div_mem (sub_nonneg.mpr h₂.2.le)
        (sub_nonneg.mpr hcd) (sub_le_sub_left h₂.1.le d)⟩
    else 0⟩

/-- Real-valued piecewise formula for `trap`. -/
theorem coe_trap_eq (a b c d : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (x : ℝ) :
    (trap a b c d hab hbc hcd x : ℝ) =
      if b ≤ x ∧ x ≤ c then 1
      else if a < x ∧ x < b then (x - a) / (b - a)
      else if c < x ∧ x < d then (d - x) / (d - c) else 0 := by
  have hproj : (Set.projIcc b c hbc x : ℝ) = x ↔ b ≤ x ∧ x ≤ c :=
    ⟨fun h ↦ h ▸ (Set.projIcc b c hbc x).2, fun h ↦ by simp [Set.projIcc_of_mem hbc h]⟩
  dsimp only [trap]
  by_cases hp : (Set.projIcc b c hbc x : ℝ) = x
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hp).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h (hproj.mp hp)).elim)]; rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hp h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hp (hproj.mpr h)).elim)]
    split_ifs <;> rfl

theorem trap_apply_of_mem_Icc {a b c d x : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hbx : b ≤ x) (hxc : x ≤ c) : trap a b c d hab hbc hcd x = 1 := by
  refine Subtype.ext ?_; rw [coe_trap_eq]; split_ifs with h
  · rfl
  all_goals exact (h ⟨hbx, hxc⟩).elim

theorem coe_trap_of_mem_Ioo_left {a b c d x : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hax : a < x) (hxb : x < b) : (trap a b c d hab hbc hcd x : ℝ) = (x - a) / (b - a) := by
  rw [coe_trap_eq]; split_ifs with h₁ h₂
  · linarith [h₁.1]
  · rfl
  all_goals exact (h₂ ⟨hax, hxb⟩).elim

theorem coe_trap_of_mem_Ioo_right {a b c d x : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hcx : c < x) (hxd : x < d) : (trap a b c d hab hbc hcd x : ℝ) = (d - x) / (d - c) := by
  rw [coe_trap_eq]; split_ifs with h₁ h₂ h₃
  · linarith [h₁.2]
  · linarith [h₂.2]
  · rfl
  · exact (h₃ ⟨hcx, hxd⟩).elim

theorem trap_apply_of_lt_left {a b c d x : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hx : x < a) : trap a b c d hab hbc hcd x = 0 := by
  refine Subtype.ext ?_; rw [coe_trap_eq]; split_ifs with h₁ h₂ h₃ <;> first | rfl | linarith

theorem trap_apply_of_gt_right {a b c d x : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hx : d < x) : trap a b c d hab hbc hcd x = 0 := by
  refine Subtype.ext ?_; rw [coe_trap_eq]; split_ifs with h₁ h₂ h₃ <;> first | rfl | linarith

/-- The triangular fuzzy number $\triangle_{a,b,d} := \mathsf{trap}_{a,b,b,d}$ for `a ≤ b ≤ d`. -/
noncomputable def tri (a b d : ℝ) (hab : a ≤ b) (hbd : b ≤ d) : FuzzyNumber :=
  trap a b b d hab le_rfl hbd

theorem tri_def (a b d : ℝ) (hab : a ≤ b) (hbd : b ≤ d) :
    tri a b d hab hbd = trap a b b d hab le_rfl hbd := by rfl

/-- Bridge to `FuzzySet.triangularMembership` (`PaperLib.Logic.ManyValued.FuzzyNumber`) when
`a < b` and `b < d` (while `tri` also extends cleanly to degenerate `a ≤ b ≤ d`). -/
theorem coe_tri_eq_triangularMembership {a b d : ℝ} (hab : a < b) (hbd : b < d) (x : ℝ) :
    (tri a b d hab.le hbd.le x : ℝ) = FuzzySet.triangularMembership a b d x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdb : 0 < d - b := sub_pos.mpr hbd
  rw [tri_def, coe_trap_eq, FuzzySet.triangularMembership_apply]
  split_ifs with h₁ h₂ h₃
  · obtain rfl : x = b := le_antisymm h₁.2 h₁.1
    rw [div_self hba.ne', div_self hdb.ne', min_self, max_eq_right zero_le_one]
  · have hleft_le_one : (x - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith [h₂.2])
    have hone_le_right : 1 ≤ (d - x) / (d - b) := (one_le_div hdb).mpr (by linarith [h₂.2])
    rw [min_eq_left (hleft_le_one.trans hone_le_right),
      max_eq_right (div_nonneg (by linarith [h₂.1]) hba.le)]
  · have hright_le_one : (d - x) / (d - b) ≤ 1 := (div_le_one hdb).mpr (by linarith [h₃.1])
    have hone_le_left : 1 ≤ (x - a) / (b - a) := (one_le_div hba).mpr (by linarith [h₃.1])
    rw [min_eq_right (hright_le_one.trans hone_le_left),
      max_eq_right (div_nonneg (by linarith [h₃.2]) hdb.le)]
  · symm
    refine max_eq_left ?_
    rcases lt_or_ge x b with hxb | hbx
    · have hxa : x ≤ a := le_of_not_gt fun hax ↦ h₂ ⟨hax, hxb⟩
      exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)
    · have hbx_lt : b < x := lt_of_le_of_ne hbx fun hEq ↦ h₁ ⟨hbx, hEq.symm.le⟩
      have hdx : d ≤ x := le_of_not_gt fun hxd ↦ h₃ ⟨hbx_lt, hxd⟩
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hdb.le)

/-- Every non-degenerate triangular fuzzy number (`a < b < d`) defines an admissible fuzzy set
(`FuzzySet.IsAdmissibleFuzzySet`) on `[a, d]`. -/
theorem isAdmissibleFuzzySet_tri {a b d : ℝ} (hab : a < b) (hbd : b < d) :
    FuzzySet.IsAdmissibleFuzzySet (fun x ↦ (tri a b d hab.le hbd.le x : ℝ)) (Set.Icc a d) := by
  have hEq : (fun x ↦ (tri a b d hab.le hbd.le x : ℝ)) = FuzzySet.triangularMembership a b d :=
    funext (coe_tri_eq_triangularMembership hab hbd)
  rw [hEq]
  exact FuzzySet.isAdmissibleFuzzySet_triangularMembership hab hbd

/-- The interval fuzzy number $\mathbb{1}_{[a,b]} := \mathsf{trap}_{a,a,b,b}$ for `a ≤ b`. -/
noncomputable def intervalFuzzy (a b : ℝ) (hab : a ≤ b) : FuzzyNumber :=
  trap a a b b le_rfl hab le_rfl

theorem intervalFuzzy_def (a b : ℝ) (hab : a ≤ b) :
    intervalFuzzy a b hab = trap a a b b le_rfl hab le_rfl := by rfl

theorem coe_intervalFuzzy (a b : ℝ) (hab : a ≤ b) (x : ℝ) :
    (intervalFuzzy a b hab x : ℝ) = if x ∈ Set.Icc a b then 1 else 0 := by
  rw [intervalFuzzy_def, coe_trap_eq]
  by_cases hx : x ∈ Set.Icc a b
  · have hx' : a ≤ x ∧ x ≤ b := Set.mem_Icc.mp hx
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hx').elim), ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]
  · have hx' : ¬(a ≤ x ∧ x ≤ b) := fun h ↦ hx (Set.mem_Icc.mpr h)
    rw [ite_eq_right_iff.mpr (fun h ↦ (hx' h).elim), ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]
    split_ifs with h₂ h₃
    · linarith [h₂.1, h₂.2]
    · linarith [h₃.1, h₃.2]
    · rfl

@[simp] theorem intervalFuzzy_of_mem {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) :
    intervalFuzzy a b hab x = 1 := trap_apply_of_mem_Icc le_rfl hab le_rfl hx.1 hx.2

theorem intervalFuzzy_of_notMem {a b x : ℝ} (hab : a ≤ b) (hx : x ∉ Set.Icc a b) :
    intervalFuzzy a b hab x = 0 := by
  refine Subtype.ext ?_; rw [coe_intervalFuzzy, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]; rfl

/-- The Gaussian fuzzy number $\mathsf{gauss}_{m,d}[x] = \exp(-(x - m)^2 / (2d^2))$ with mean `m`
and positive standard deviation `d` (`0 < d`, avoiding division by zero). -/
noncomputable def gauss (m d : ℝ) (hd : 0 < d) : FuzzyNumber :=
  ⟨fun x ↦ ⟨Real.exp (-(x - m) ^ 2 / (2 * d ^ 2)), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr <|
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (mul_pos two_pos (sq_pos_of_pos hd)).le⟩⟩

@[simp, grind =] theorem coe_gauss (m d : ℝ) (hd : 0 < d) (x : ℝ) :
    (gauss m d hd x : ℝ) = Real.exp (-(x - m) ^ 2 / (2 * d ^ 2)) := by rfl

@[simp] theorem gauss_self (m d : ℝ) (hd : 0 < d) : gauss m d hd m = 1 := by
  ext; simp

/-! ### 2. Zadeh's extension principle, disjoint composition, and fuzzy arithmetic -/

/-- Zadeh's extension principle for an arbitrary family `X : ι → Type*`, lifting
`f : (∀ i, X i) → Y` to `(∀ i, FuzzyElem (X i)) → FuzzyElem Y`. -/
noncomputable def zadehExt {ι : Type*} {X : ι → Type*} {Y : Type*}
    (f : (∀ i, X i) → Y) (x : ∀ i, FuzzyElem (X i)) : FuzzyElem Y :=
  ⟨fun y ↦ ⨆ (v : ∀ i, X i) (_ : f v = y), ⨅ i, x i (v i)⟩

@[simp, grind =] theorem zadehExt_apply {ι : Type*} {X : ι → Type*} {Y : Type*}
    (f : (∀ i, X i) → Y) (x : ∀ i, FuzzyElem (X i)) (y : Y) :
    zadehExt f x y = ⨆ (v : ∀ i, X i) (_ : f v = y), ⨅ i, x i (v i) := by rfl

/-- Unary Zadeh extension lifting `f : X → Y` to `FuzzyElem X → FuzzyElem Y`. -/
noncomputable def zadehExt₁ {X Y : Type*} (f : X → Y) (x : FuzzyElem X) : FuzzyElem Y :=
  ⟨fun y ↦ ⨆ (a : X) (_ : f a = y), x a⟩

@[simp, grind =] theorem zadehExt₁_apply {X Y : Type*} (f : X → Y) (x : FuzzyElem X) (y : Y) :
    zadehExt₁ f x y = ⨆ (a : X) (_ : f a = y), x a := by rfl

/-- Bridge to `FuzzySet.LFuzzySet.map` (`PaperLib.Logic.ManyValued.FuzzySet`): unary Zadeh
extension `zadehExt₁ f x` coincides with `x.map f`. -/
theorem zadehExt₁_eq_map {X Y : Type*} (f : X → Y) (x : FuzzyElem X) :
    zadehExt₁ f x = x.map f := by
  refine FuzzyElem.ext fun y ↦ ?_
  rw [zadehExt₁_apply, FuzzySet.LFuzzySet.map_apply]
  exact le_antisymm
    (iSup₂_le fun a ha ↦ le_sSup ⟨a, ha, rfl⟩)
    (sSup_le fun _ ⟨a, ha, had⟩ ↦ had ▸ le_iSup₂_of_le a ha le_rfl)

/-- Binary Zadeh extension lifting `f : X₁ → X₂ → Y` via `⊓`. -/
noncomputable def zadehExt₂ {X₁ X₂ Y : Type*} (f : X₁ → X₂ → Y)
    (x₁ : FuzzyElem X₁) (x₂ : FuzzyElem X₂) : FuzzyElem Y :=
  ⟨fun y ↦ ⨆ (a₁ : X₁) (a₂ : X₂) (_ : f a₁ a₂ = y), x₁ a₁ ⊓ x₂ a₂⟩

@[simp, grind =] theorem zadehExt₂_apply {X₁ X₂ Y : Type*} (f : X₁ → X₂ → Y)
    (x₁ : FuzzyElem X₁) (x₂ : FuzzyElem X₂) (y : Y) :
    zadehExt₂ f x₁ x₂ y = ⨆ (a₁ : X₁) (a₂ : X₂) (_ : f a₁ a₂ = y), x₁ a₁ ⊓ x₂ a₂ := by rfl

/-- `Fin n`-indexed specialization of Zadeh's extension principle. -/
noncomputable def zadehExtFin {n : ℕ} {X : Fin n → Type*} {Y : Type*}
    (f : (∀ i, X i) → Y) (x : ∀ i, FuzzyElem (X i)) : FuzzyElem Y := zadehExt f x

@[simp, grind =] theorem zadehExtFin_apply {n : ℕ} {X : Fin n → Type*} {Y : Type*}
    (f : (∀ i, X i) → Y) (x : ∀ i, FuzzyElem (X i)) (y : Y) :
    zadehExtFin f x y = zadehExt f x y := by rfl

theorem zadehExtFin_eq_zadehExt {n : ℕ} {X : Fin n → Type*} {Y : Type*}
    (f : (∀ i, X i) → Y) (x : ∀ i, FuzzyElem (X i)) :
    zadehExtFin f x = zadehExt f x := by rfl

/-- Bridge to `FuzzySet.zadehExtensionMembership` (`PaperLib.Logic.ManyValued.FuzzySet`) on any
finite nonempty index type `ι`. -/
theorem coe_zadehExt_eq_zadehExtensionMembership {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : ι → Type*} {Y : Type*} (f : (∀ i, X i) → Y) (x : ∀ i, FuzzyElem (X i)) (y : Y) :
    (zadehExt f x y : ℝ) =
      FuzzySet.zadehExtensionMembership (fun i a ↦ (x i a : ℝ)) (fun _ ↦ Set.univ) f y := by
  have hinf : ∀ v : ∀ i, X i,
      ((⨅ i, x i (v i) : unitInterval) : ℝ) =
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (x i (v i) : ℝ)) := fun v ↦ by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ x i (v i))
    have h1 : (⨅ i, x i (v i) : unitInterval) = x i₀ (v i₀) :=
      le_antisymm (iInf_le _ i₀)
        (le_iInf fun i ↦ hi₀ ▸ Finset.inf'_le _ (Finset.mem_univ i))
    refine le_antisymm
      (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ Subtype.coe_le_coe.mpr (iInf_le _ i)) ?_
    rw [h1]
    exact Finset.inf'_le (fun i ↦ (x i (v i) : ℝ)) (Finset.mem_univ i₀)
  rw [FuzzySet.zadehExtensionMembership_apply]
  have hpi : (Set.pi Set.univ fun i : ι ↦ (Set.univ : Set (X i))) = Set.univ := by ext; simp
  rw [hpi]
  by_cases hne : ((Set.univ : Set (∀ i, X i)) ∩ f ⁻¹' {y}).Nonempty
  · rw [FuzzySet.extensionMembership_of_nonempty hne, Set.univ_inter]
    obtain ⟨v₀, hv₀⟩ := hne
    have hv₀' : f v₀ = y := hv₀.2
    let S : Set unitInterval := (fun v : ∀ i, X i ↦ ⨅ i, x i (v i)) '' (f ⁻¹' {y})
    have hS_ne : S.Nonempty := ⟨⨅ i, x i (v₀ i), v₀, hv₀', rfl⟩
    have hsup_eq : zadehExt f x y = sSup S := by
      rw [zadehExt_apply]
      exact le_antisymm
        (iSup₂_le fun v hv ↦ le_sSup ⟨v, hv, rfl⟩)
        (sSup_le fun _ ⟨v, hv, hvd⟩ ↦ hvd ▸ le_iSup₂_of_le v hv le_rfl)
    rw [hsup_eq, Set.Icc.coe_sSup zero_le_one hS_ne, Set.image_image]
    simp_rw [hinf]
  · rw [FuzzySet.extensionMembership_of_not_nonempty hne]
    have hempty : ∀ v : ∀ i, X i, f v ≠ y := fun v hv ↦ hne ⟨v, trivial, hv⟩
    have hbot : zadehExt f x y = (0 : unitInterval) := by
      rw [zadehExt_apply]
      change (⨆ (v : ∀ i, X i) (_ : f v = y), ⨅ i, x i (v i)) = (⊥ : unitInterval)
      rw [iSup_eq_bot]; intro v; rw [iSup_eq_bot]; intro hv; exact (hempty v hv).elim
    rw [hbot]; rfl

theorem zadehExt₁_eq_zadehExt {X Y : Type*} (f : X → Y) (x : FuzzyElem X) :
    zadehExt₁ f x = zadehExt (fun v : Fin 1 → X ↦ f (v 0)) (fun _ ↦ x) := by
  refine FuzzyElem.ext fun y ↦ le_antisymm ?_ ?_
  · exact iSup₂_le fun a ha ↦ le_iSup₂_of_le (fun _ ↦ a) ha (le_iInf fun _ ↦ le_rfl)
  · exact iSup₂_le fun v hv ↦ le_iSup₂_of_le (v 0) hv (iInf_le _ 0)

private theorem iInf_fin2_unitInterval (g : Fin 2 → unitInterval) : (⨅ i, g i) = g 0 ⊓ g 1 := by
  refine le_antisymm (le_inf (iInf_le g 0) (iInf_le g 1)) (le_iInf fun i ↦ ?_)
  fin_cases i
  · exact inf_le_left
  · exact inf_le_right

theorem zadehExt₂_eq_zadehExt_fin2 {X Y : Type*} (f : X → X → Y) (x₁ x₂ : FuzzyElem X) :
    zadehExt₂ f x₁ x₂ = zadehExt (fun v : Fin 2 → X ↦ f (v 0) (v 1)) ![x₁, x₂] := by
  refine FuzzyElem.ext fun y ↦ le_antisymm ?_ ?_
  · refine iSup₂_le fun a₁ a₂ ↦ iSup_le fun h ↦ le_iSup₂_of_le ![a₁, a₂] h ?_
    rw [iInf_fin2_unitInterval]; rfl
  · refine iSup₂_le fun v hv ↦ le_iSup_of_le (v 0) <| le_iSup_of_le (v 1) <| le_iSup_of_le hv ?_
    rw [iInf_fin2_unitInterval]; rfl

theorem zadehExt_apply_of_notMem_range {ι : Type*} {X : ι → Type*} {Y : Type*}
    {f : (∀ i, X i) → Y} (x : ∀ i, FuzzyElem (X i)) {y : Y} (hy : y ∉ Set.range f) :
    zadehExt f x y = 0 := by
  rw [zadehExt_apply]
  change (⨆ (v : ∀ i, X i) (_ : f v = y), ⨅ i, x i (v i)) = (⊥ : unitInterval)
  rw [iSup_eq_bot]; intro v; rw [iSup_eq_bot]; intro hv; exact (hy ⟨v, hv⟩).elim

theorem zadehExt₁_apply_of_injective {X Y : Type*} {f : X → Y} (hf : Function.Injective f)
    (x : FuzzyElem X) (a : X) : zadehExt₁ f x (f a) = x a := by
  rw [zadehExt₁_apply]
  exact le_antisymm (iSup₂_le fun a' ha' ↦ hf ha' ▸ le_rfl) (le_iSup₂_of_le a rfl le_rfl)

/-- Zadeh's extension principle maps crisp inputs `crisp (v i)` to `crisp (f v)`. -/
@[simp] theorem zadehExt_crisp {ι : Type*} {X : ι → Type*} {Y : Type*}
    (f : (∀ i, X i) → Y) (v : ∀ i, X i) :
    zadehExt f (fun i ↦ FuzzyElem.crisp (v i)) = FuzzyElem.crisp (f v) := by
  classical
  refine FuzzyElem.ext fun y ↦ ?_
  rw [zadehExt_apply, FuzzyElem.crisp_apply_eq_ite]; split_ifs with hy
  · subst hy
    exact le_antisymm unitInterval.le_one' (le_iSup₂_of_le v rfl (le_iInf fun _ ↦ by simp))
  · refine le_antisymm (iSup₂_le fun u hu ↦ ?_) unitInterval.nonneg'
    have huv : u ≠ v := fun hEq ↦ hy (hu ▸ hEq ▸ rfl)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
    exact (iInf_le _ i).trans (by rw [FuzzyElem.crisp_of_ne hi])

@[simp] theorem zadehExt₁_crisp {X Y : Type*} (f : X → Y) (c : X) :
    zadehExt₁ f (FuzzyElem.crisp c) = FuzzyElem.crisp (f c) := by
  rw [zadehExt₁_eq_zadehExt, zadehExt_crisp]

@[simp] theorem zadehExt₂_crisp {X₁ X₂ Y : Type*} (f : X₁ → X₂ → Y) (c₁ : X₁) (c₂ : X₂) :
    zadehExt₂ f (FuzzyElem.crisp c₁) (FuzzyElem.crisp c₂) = FuzzyElem.crisp (f c₁ c₂) := by
  classical
  refine FuzzyElem.ext fun y ↦ ?_
  rw [zadehExt₂_apply, FuzzyElem.crisp_apply_eq_ite]; split_ifs with hy
  · subst hy; exact le_antisymm unitInterval.le_one'
      (le_iSup_of_le c₁ <| le_iSup_of_le c₂ <| le_iSup_of_le rfl (by simp))
  · refine le_antisymm (iSup₂_le fun a₁ a₂ ↦ iSup_le fun hu ↦ ?_) unitInterval.nonneg'
    by_cases h1 : a₁ = c₁
    · have h2 : a₂ ≠ c₂ := fun hEq ↦ hy (hu ▸ h1 ▸ hEq ▸ rfl)
      rw [FuzzyElem.crisp_of_ne h2]; exact inf_le_right
    · rw [FuzzyElem.crisp_of_ne h1]; exact inf_le_left

/-- Reindexing `zadehExt` along an equivalence `e : ι' ≃ ι` on dependent domain families. -/
theorem zadehExt_reindex_pi {ι ι' : Type*} {X : ι → Type*} {Y : Type*}
    (e : ι' ≃ ι) (f : (∀ i, X i) → Y) (x : ∀ i, FuzzyElem (X i)) :
    zadehExt (fun u ↦ f (Equiv.piCongrLeft X e u)) (fun i' ↦ x (e i')) = zadehExt f x := by
  refine FuzzyElem.ext fun y ↦ ?_; rw [zadehExt_apply, zadehExt_apply]; refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u hu ↦ le_iSup₂_of_le (Equiv.piCongrLeft X e u) hu (le_iInf fun i ↦ ?_)
    obtain ⟨i', rfl⟩ := e.surjective i
    simpa only [Equiv.piCongrLeft_apply_apply] using iInf_le (fun j' ↦ x (e j') (u j')) i'
  · refine iSup₂_le fun v hv ↦
      le_iSup₂_of_le ((Equiv.piCongrLeft X e).symm v) (by simpa using hv) ?_
    exact le_iInf fun i' ↦ iInf_le (fun i ↦ x i (v i)) (e i')

/-- Reindexing `zadehExt` along an equivalence `e : ι' ≃ ι` on a homogeneous domain `X`. -/
theorem zadehExt_reindex {ι ι' X Y : Type*} (e : ι' ≃ ι) (f : (ι → X) → Y)
    (x : ι → FuzzyElem X) :
    zadehExt (fun u ↦ f (u ∘ e.symm)) (fun i' ↦ x (e i')) = zadehExt f x := by
  have hEq : (fun u : ι' → X ↦ f (u ∘ e.symm)) =
      fun u ↦ f (Equiv.piCongrLeft (fun _ ↦ X) e u) := by
    funext u; congr 1; funext i; obtain ⟨i', rfl⟩ := e.surjective i; simp
  rw [hEq]; exact zadehExt_reindex_pi e f x

/-- Unconditional disjoint-block composition theorem for Zadeh's extension principle over
`Σ k, J k`. -/
theorem zadehExt_comp_sigma {κ : Type*} {J : κ → Type*} {X : ∀ k, J k → Type*}
    {Y : κ → Type*} {Z : Type*} (h : ∀ k, (∀ j, X k j) → Y k) (G : (∀ k, Y k) → Z)
    (x : ∀ k j, FuzzyElem (X k j)) :
    zadehExt G (fun k ↦ zadehExt (h k) (fun j ↦ x k j)) =
      zadehExt (fun (u : ∀ p : Σ k, J k, X p.1 p.2) ↦ G (fun k ↦ h k (fun j ↦ u ⟨k, j⟩)))
        (fun p ↦ x p.1 p.2) := by
  refine FuzzyElem.ext fun z ↦ ?_; simp only [zadehExt_apply]; refine le_antisymm ?_ ?_
  · refine iSup₂_le fun y hy ↦ ?_
    have hbi : ∀ k, (⨆ (w : ∀ j, X k j) (_ : h k w = y k), ⨅ j, x k j (w j)) =
        ⨆ (w : {w : ∀ j, X k j // h k w = y k}), ⨅ j, x k j (w.1 j) := fun k ↦ iSup_subtype'
    have hdist :
        (⨅ k, ⨆ (w : ∀ j, X k j) (_ : h k w = y k), ⨅ j, x k j (w j)) =
          ⨆ W : ∀ k, {w : ∀ j, X k j // h k w = y k}, ⨅ k, ⨅ j, x k j ((W k).1 j) := by
      simp_rw [hbi]; exact iInf_iSup_eq
    rw [hdist]; refine iSup_le fun W ↦ ?_
    let u : ∀ p : Σ k, J k, X p.1 p.2 := fun p ↦ (W p.1).1 p.2
    have hW : (fun k ↦ h k (fun j ↦ u ⟨k, j⟩)) = y := funext fun k ↦ (W k).2
    refine le_iSup₂_of_le u (hW ▸ hy) ?_; rw [iInf_sigma]
  · refine iSup₂_le fun u hu ↦ le_iSup₂_of_le (fun k ↦ h k (fun j ↦ u ⟨k, j⟩)) hu ?_
    exact le_iInf fun k ↦ le_iSup₂_of_le (fun j ↦ u ⟨k, j⟩) rfl <|
      le_iInf fun j ↦ iInf_le (fun p : Σ k, J k ↦ x p.1 p.2 (u p)) ⟨k, j⟩

/-- Partition-indexed disjoint-block composition for Zadeh's extension principle along
`e : (Σ k, J k) ≃ ι`. -/
theorem zadehExt_comp_partition {κ ι : Type*} {J : κ → Type*} {X : ι → Type*}
    {Y : κ → Type*} {Z : Type*} (e : (Σ k, J k) ≃ ι)
    (h : ∀ k, (∀ j, X (e ⟨k, j⟩)) → Y k) (G : (∀ k, Y k) → Z)
    (x : ∀ i, FuzzyElem (X i)) :
    zadehExt G (fun k ↦ zadehExt (h k) (fun j ↦ x (e ⟨k, j⟩))) =
      zadehExt (fun v ↦ G (fun k ↦ h k (fun j ↦ v (e ⟨k, j⟩)))) x := by
  rw [zadehExt_comp_sigma]
  have hcongr :
      (fun u : ∀ p : Σ k, J k, X (e p) ↦ G (fun k ↦ h k (fun j ↦ u ⟨k, j⟩))) =
        fun u ↦ G (fun k ↦ h k (fun j ↦ Equiv.piCongrLeft X e u (e ⟨k, j⟩))) := by
    funext u; congr 1; funext k; congr 1; funext j
    exact (Equiv.piCongrLeft_apply_apply X e u ⟨k, j⟩).symm
  rw [hcongr]
  exact zadehExt_reindex_pi e (fun v ↦ G (fun k ↦ h k (fun j ↦ v (e ⟨k, j⟩)))) x

/-- Zadeh-extended addition of two fuzzy numbers on `ℝ`. -/
noncomputable def fuzzyAdd (x y : FuzzyNumber) : FuzzyNumber := zadehExt₂ (· + · : ℝ → ℝ → ℝ) x y
theorem fuzzyAdd_def (x y : FuzzyNumber) :
    fuzzyAdd x y = zadehExt₂ (· + · : ℝ → ℝ → ℝ) x y := by rfl

/-- Zadeh-extended subtraction of two fuzzy numbers on `ℝ`. -/
noncomputable def fuzzySub (x y : FuzzyNumber) : FuzzyNumber := zadehExt₂ (· - · : ℝ → ℝ → ℝ) x y
theorem fuzzySub_def (x y : FuzzyNumber) :
    fuzzySub x y = zadehExt₂ (· - · : ℝ → ℝ → ℝ) x y := by rfl

/-- Zadeh-extended multiplication of two fuzzy numbers on `ℝ`. -/
noncomputable def fuzzyMul (x y : FuzzyNumber) : FuzzyNumber := zadehExt₂ (· * · : ℝ → ℝ → ℝ) x y
theorem fuzzyMul_def (x y : FuzzyNumber) :
    fuzzyMul x y = zadehExt₂ (· * · : ℝ → ℝ → ℝ) x y := by rfl

/-- Zadeh-extended finite product of an indexed family of fuzzy numbers on `ℝ`. -/
noncomputable def fuzzyProd {ι : Type*} [Fintype ι] (x : ι → FuzzyNumber) : FuzzyNumber :=
  zadehExt (fun v : ι → ℝ ↦ ∏ i, v i) x
theorem fuzzyProd_def {ι : Type*} [Fintype ι] (x : ι → FuzzyNumber) :
    fuzzyProd x = zadehExt (fun v : ι → ℝ ↦ ∏ i, v i) x := by rfl

/-- Zadeh-extended probability complement `z ↦ 1 - z` on fuzzy elements of `unitInterval`. -/
noncomputable def fuzzyUnitCompl (x : FuzzyElem unitInterval) : FuzzyElem unitInterval :=
  zadehExt₁ unitInterval.symm x
theorem fuzzyUnitCompl_def (x : FuzzyElem unitInterval) :
    fuzzyUnitCompl x = zadehExt₁ unitInterval.symm x := by rfl

@[simp, grind =] theorem fuzzyUnitCompl_apply (x : FuzzyElem unitInterval) (z : unitInterval) :
    fuzzyUnitCompl x z = x (unitInterval.symm z) := by
  rw [fuzzyUnitCompl_def]
  have h := zadehExt₁_apply_of_injective unitInterval.symm_bijective.injective
    x (unitInterval.symm z)
  rwa [unitInterval.symm_symm] at h

/-- Zadeh-extended finite product of an indexed family of fuzzy elements of `unitInterval`. -/
noncomputable def fuzzyUnitProd {ι : Type*} [Fintype ι]
    (x : ι → FuzzyElem unitInterval) : FuzzyElem unitInterval :=
  zadehExt (fun v : ι → unitInterval ↦ ∏ i, v i) x
theorem fuzzyUnitProd_def {ι : Type*} [Fintype ι] (x : ι → FuzzyElem unitInterval) :
    fuzzyUnitProd x = zadehExt (fun v : ι → unitInterval ↦ ∏ i, v i) x := by rfl

@[simp] theorem fuzzySub_crisp_left (c : ℝ) (x : FuzzyNumber) (y : ℝ) :
    fuzzySub (FuzzyElem.crisp c) x y = x (c - y) := by
  classical
  rw [fuzzySub_def, zadehExt₂_apply]; refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a₁ a₂ ↦ iSup_le fun h ↦ ?_
    rw [FuzzyElem.crisp_apply_eq_ite]; split_ifs with hc
    · rw [hc] at h; have ha₂ : a₂ = c - y := by linarith
      subst ha₂; exact inf_le_right
    · exact inf_le_of_left_le unitInterval.nonneg'
  · refine le_iSup_of_le c <| le_iSup_of_le (c - y) <| le_iSup_of_le (by ring) ?_
    rw [FuzzyElem.crisp_self]; exact le_inf unitInterval.le_one' le_rfl

theorem toRealFuzzy_fuzzyUnitCompl (x : FuzzyElem unitInterval) :
    FuzzyElem.toRealFuzzy (fuzzyUnitCompl x) =
      fuzzySub (FuzzyElem.crisp 1) (FuzzyElem.toRealFuzzy x) := by
  refine FuzzyElem.ext fun y ↦ ?_; rw [fuzzySub_crisp_left]
  by_cases hy : y ∈ unitInterval
  · rw [FuzzyElem.toRealFuzzy_of_mem _ hy, fuzzyUnitCompl_apply]
    exact (FuzzyElem.toRealFuzzy_coe x (unitInterval.symm ⟨y, hy⟩)).symm
  · have hy' : 1 - y ∉ unitInterval := fun hmem ↦ hy (Set.Icc.mem_iff_one_sub_mem.mpr hmem)
    rw [FuzzyElem.toRealFuzzy_of_notMem _ hy, FuzzyElem.toRealFuzzy_of_notMem _ hy']

theorem toRealFuzzy_zadehExt {ι : Type*} {f : (ι → unitInterval) → unitInterval}
    {f_R : (ι → ℝ) → ℝ} (hcompat : ∀ v : ι → unitInterval, f_R (fun i ↦ (v i : ℝ)) = (f v : ℝ))
    (p : ι → FuzzyElem unitInterval) :
    FuzzyElem.toRealFuzzy (zadehExt f p) = zadehExt f_R (fun i ↦ FuzzyElem.toRealFuzzy (p i)) := by
  refine FuzzyElem.ext fun y ↦ le_antisymm ?_ ?_
  · by_cases hy : y ∈ unitInterval
    · rw [FuzzyElem.toRealFuzzy_of_mem _ hy, zadehExt_apply, zadehExt_apply]
      refine iSup₂_le fun v hv ↦ ?_
      have hw : f_R (fun i ↦ (v i : ℝ)) = y := by rw [hcompat v, hv]
      refine le_iSup₂_of_le (fun i ↦ (v i : ℝ)) hw (le_iInf fun i ↦ ?_)
      exact (iInf_le (fun j ↦ p j (v j)) i).trans_eq (FuzzyElem.toRealFuzzy_coe (p i) (v i)).symm
    · rw [FuzzyElem.toRealFuzzy_of_notMem _ hy]; exact unitInterval.nonneg'
  · rw [zadehExt_apply]; refine iSup₂_le fun w hw ↦ ?_
    by_cases hall : ∀ i, w i ∈ unitInterval
    · let v : ι → unitInterval := fun i ↦ ⟨w i, hall i⟩
      have hy_eq : (f v : ℝ) = y := (hcompat v).symm.trans hw
      rw [FuzzyElem.toRealFuzzy_of_mem _ (hy_eq ▸ (f v).2), zadehExt_apply]
      refine le_iSup₂_of_le v (Subtype.ext hy_eq) (le_iInf fun i ↦ ?_)
      exact (iInf_le (fun j ↦ FuzzyElem.toRealFuzzy (p j) (w j)) i).trans_eq
        (FuzzyElem.toRealFuzzy_of_mem (p i) (hall i))
    · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      refine (iInf_le (fun i ↦ FuzzyElem.toRealFuzzy (p i) (w i)) i₀).trans ?_
      rw [FuzzyElem.toRealFuzzy_of_notMem (p i₀) hi₀]; exact unitInterval.nonneg'

theorem toRealFuzzy_fuzzyUnitProd {ι : Type*} [Fintype ι] (x : ι → FuzzyElem unitInterval) :
    FuzzyElem.toRealFuzzy (fuzzyUnitProd x) = fuzzyProd (fun i ↦ FuzzyElem.toRealFuzzy (x i)) := by
  rw [fuzzyUnitProd_def, fuzzyProd_def]
  exact toRealFuzzy_zadehExt
    (fun v ↦ (map_prod unitInterval.submonoid.subtype v Finset.univ).symm) x

end Papers.arxiv_2507_02886
