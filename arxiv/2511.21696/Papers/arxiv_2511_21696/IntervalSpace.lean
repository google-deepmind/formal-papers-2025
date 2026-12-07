module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Muhammad Aamir Ali, Yanrong An,
   "New Interval Calculus with Application to Interval Differential Equations", arXiv:2511.21696
   (v1), https://arxiv.org/abs/2511.21696. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

import Mathlib.Data.List.TFAE
import Mathlib.Tactic.Positivity

/-!
# The Space of Non-Degenerate Intervals, Orderings, Addition, and Scalar Multiplication

This module formalizes Section 2 (through Subsection 2.2.2) of Liu, Ali, and An, *New Interval
Calculus with Application to Interval Differential Equations* (`arXiv:2511.21696v1`):

- `RI`: non-degenerate closed intervals $[a_l, a_r]$ with $a_l < a_r$, center-radius presentation
  $\langle a_c; a_w\rangle$ (`RI.c`, `RI.w`, `RI.ofCR`), and injective bridge `RI.toRealInterval`
  to canonical `NumericalAnalysis.RealInterval` (excluding degenerate singletons $[x, x]$).
- Orderings: lexicographic total
  order (`LinearOrder RI`) characterized by $\phi(\overline{a}, \overline{b}) \le 0$ (`RI.phi`),
  center-radius partial order `RI.preceq` ($\preccurlyeq$), and interval inclusion `RI.subinterval`
  ($\subseteq$), together with the 6-way equivalence and comparison examples.
- Addition and scalar multiplication, equipping `RI` with `AddCommGroup RI`,
  `IsOrderedAddMonoid RI`, and `Module ℝ RI`, and proving exact comparisons and numerical
  examples against Moore interval operations $\oplus$ and $\odot$.

## Main declarations

- `Papers.arxiv_2511_21696.RI`, `RI.c`, `RI.w`, `RI.ofCR`, `RI.toRealInterval`,
  `RI.singleton_notMem_range_toRealInterval`.
- `Papers.arxiv_2511_21696.RI.phi`, `RI.le_iff_phi_nonpos`, `RI.preceq`, `RI.prec`,
  `RI.preceq_le`, `RI.exists_le_not_preceq`, `RI.subinterval`, `RI.ssubinterval`, `RI.eq_tfae`.
- `Papers.arxiv_2511_21696.RI.instAddCommGroup`, `RI.instIsOrderedAddMonoid`,
  `RI.instModuleReal`, `RI.existsUnique_endpoints_add`, `RI.existsUnique_zero`,
  `RI.existsUnique_neg`, `RI.add_vs_mooreAdd`, `RI.existsUnique_endpoints_smul`,
  `RI.smul_le_smul_of_nonneg`, `RI.smul_le_smul_of_nonpos`, `RI.finset_linearCombination`,
  `RI.smul_vs_mooreSmul`.

## Source correspondence

Corresponds to `New_interval_operator.tex` (L142–569):
- L144–159: `RI`, `RI.c`, `RI.w`, `RI.ofCR`, `RI.singleton_notMem_range_toRealInterval`.
- Definition 2.1 (L164–213): `RI.instLinearOrder`, `RI.phi`, `RI.le_iff_phi_nonpos`,
  `example_orderings_phi`.
- Definition 2.4–L252: `RI.preceq`, `RI.prec`, `RI.preceq_le`, `RI.exists_le_not_preceq`,
  `RI.subinterval`, `RI.ssubinterval`, `RI.eq_tfae`.
- Definition 2.9–Proposition 2.12 (L260–388): addition, `RI.existsUnique_endpoints_add`,
  `RI.existsUnique_zero`, `RI.existsUnique_neg`, `RI.add_vs_mooreAdd`, `example_add_moore`.
- Definition 2.14–Example 2.20 (L392–563): scalar multiplication, `RI.existsUnique_endpoints_smul`,
  `RI.instModuleReal`, `RI.smul_le_smul_of_nonneg`, `RI.smul_le_smul_of_nonpos`,
  `RI.neg_eq_neg_one_smul`, `RI.finset_linearCombination`, `RI.smul_vs_mooreSmul`,
  `example_smul_moore`.

## Formalization Notes

None in Subsections 2.1–2.2.2 (`arXiv:2511.21696v1`). (Note that Proposition 2.16 (5)
uses strict `k < 0` for order reversal and `k ≥ 0` for order preservation, with equality at
`k = 0` giving `0 • a = 0 = 0 • b`.)
-/

public section

namespace Papers.arxiv_2511_21696

open Real
open NumericalAnalysis (RealInterval)

noncomputable section

/-- Non-degenerate real closed interval `[lo, hi]` with `lo < hi`. Degenerate singleton intervals
`[x, x]` are excluded by the strict inequality `lt : lo < hi`. -/
@[ext]
structure RI where
  /-- Left endpoint `a_l`. -/
  lo : ℝ
  /-- Right endpoint `a_r`. -/
  hi : ℝ
  /-- Strict non-degeneracy condition `a_l < a_r`. -/
  lt : lo < hi

namespace RI

/-- Embed a non-degenerate interval `a : RI` into canonical `NumericalAnalysis.RealInterval`. -/
@[expose]
def toRealInterval (a : RI) : RealInterval := ⟨a.lo, a.hi, a.lt.le⟩

@[simp]
theorem toRealInterval_lo (a : RI) : a.toRealInterval.lo = a.lo := rfl

@[simp]
theorem toRealInterval_hi (a : RI) : a.toRealInterval.hi = a.hi := rfl

theorem toRealInterval_injective : Function.Injective toRealInterval := fun a b h ↦ by
  ext
  · exact congrArg RealInterval.lo h
  · exact congrArg RealInterval.hi h

/-- Degenerate real singletons `[x, x]` do not belong to `RI`. -/
theorem singleton_notMem_range_toRealInterval (x : ℝ) :
    RealInterval.singleton x ∉ Set.range toRealInterval := by
  rintro ⟨a, ha⟩
  have hlo : a.lo = x := congrArg RealInterval.lo ha
  have hhi : a.hi = x := congrArg RealInterval.hi ha
  have hlt : a.lo < a.hi := a.lt
  rw [hlo, hhi] at hlt
  exact lt_irrefl x hlt

/-- Center `(a_l + a_r) / 2` of an interval number. -/
@[expose]
def c (a : RI) : ℝ := (a.lo + a.hi) / 2

/-- Radius `(a_r - a_l) / 2` of an interval number. -/
@[expose]
def w (a : RI) : ℝ := (a.hi - a.lo) / 2

theorem c_def (a : RI) : a.c = (a.lo + a.hi) / 2 := rfl

theorem w_def (a : RI) : a.w = (a.hi - a.lo) / 2 := rfl

@[simp]
theorem toRealInterval_mid (a : RI) : a.toRealInterval.mid = a.c := rfl

@[simp]
theorem toRealInterval_rad (a : RI) : a.toRealInterval.rad = a.w := rfl

/-- The radius `a.w` of any `a : RI` is strictly positive. -/
theorem w_pos (a : RI) : 0 < a.w := by
  rw [w_def]
  linarith [a.lt]

theorem w_ne_zero (a : RI) : a.w ≠ 0 := a.w_pos.ne'

theorem lo_eq_c_sub_w (a : RI) : a.lo = a.c - a.w := by
  rw [a.c_def, a.w_def]; ring

theorem hi_eq_c_add_w (a : RI) : a.hi = a.c + a.w := by
  rw [a.c_def, a.w_def]; ring

/-- Construct an interval `⟨c; w⟩ = [c - w, c + w]` from center `c` and positive radius `w`. -/
@[expose]
def ofCR (c w : ℝ) (hw : 0 < w) : RI := ⟨c - w, c + w, by linarith⟩

@[simp]
theorem ofCR_lo (c w : ℝ) (hw : 0 < w) : (ofCR c w hw).lo = c - w := rfl

@[simp]
theorem ofCR_hi (c w : ℝ) (hw : 0 < w) : (ofCR c w hw).hi = c + w := rfl

@[simp]
theorem ofCR_c (c w : ℝ) (hw : 0 < w) : (ofCR c w hw).c = c := by
  rw [c_def, ofCR_lo, ofCR_hi]; ring

@[simp]
theorem ofCR_w (c w : ℝ) (hw : 0 < w) : (ofCR c w hw).w = w := by
  rw [w_def, ofCR_lo, ofCR_hi]; ring

@[simp]
theorem ofCR_c_w (a : RI) : ofCR a.c a.w a.w_pos = a := by
  ext <;> simp [lo_eq_c_sub_w, hi_eq_c_add_w]

/-- Center-radius extensionality for `RI`. -/
theorem ext_cr {a b : RI} (hc : a.c = b.c) (hw : a.w = b.w) : a = b := by
  ext
  · rw [lo_eq_c_sub_w, b.lo_eq_c_sub_w, hc, hw]
  · rw [hi_eq_c_add_w, b.hi_eq_c_add_w, hc, hw]

theorem ext_cr_iff (a b : RI) : a = b ↔ a.c = b.c ∧ a.w = b.w :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hc, hw⟩ ↦ ext_cr hc hw⟩

/-! ### Subsection 2.1: Orderings -/

/-- Strict lexicographic total order `<` on `RI`: center first, then radius. -/
instance instLT : LT RI where
  lt a b := a.c < b.c ∨ (a.c = b.c ∧ a.w < b.w)

/-- Lexicographic total order `≤` on `RI`: `<` or equality. -/
instance instLE : LE RI where
  le a b := a.c < b.c ∨ (a.c = b.c ∧ a.w ≤ b.w)

theorem lt_iff {a b : RI} : a < b ↔ a.c < b.c ∨ (a.c = b.c ∧ a.w < b.w) := Iff.rfl

theorem le_iff {a b : RI} : a ≤ b ↔ a.c < b.c ∨ (a.c = b.c ∧ a.w ≤ b.w) := Iff.rfl

theorem le_iff_lt_or_eq {a b : RI} : a ≤ b ↔ a < b ∨ a = b := by
  constructor
  · rintro (hc | ⟨hc, hw⟩)
    · exact Or.inl (Or.inl hc)
    · rcases hw.lt_or_eq with hlt | heq
      · exact Or.inl (Or.inr ⟨hc, hlt⟩)
      · exact Or.inr (ext_cr hc heq)
  · rintro ((hc | ⟨hc, hw⟩) | rfl)
    · exact Or.inl hc
    · exact Or.inr ⟨hc, hw.le⟩
    · exact Or.inr ⟨rfl, le_rfl⟩

noncomputable instance instLinearOrder : LinearOrder RI where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with hac | ⟨hac, haw⟩ <;> rcases hbc with hbc | ⟨hbc, hbw⟩
    · exact Or.inl (hac.trans hbc)
    · exact Or.inl (hbc ▸ hac)
    · exact Or.inl (hac ▸ hbc)
    · exact Or.inr ⟨hac.trans hbc, haw.trans hbw⟩
  le_antisymm a b hab hba := by
    rcases hab with hab | ⟨hab, haw⟩ <;> rcases hba with hba | ⟨hba, hbw⟩
    · exact absurd (hab.trans hba) (lt_irrefl _)
    · exact absurd (hba ▸ hab) (lt_irrefl _)
    · exact absurd (hab ▸ hba) (lt_irrefl _)
    · exact ext_cr hab (le_antisymm haw hbw)
  le_total a b := by
    rcases lt_trichotomy a.c b.c with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a.w b.w with haw | hbw
      · exact Or.inl (Or.inr ⟨heq, haw⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hbw⟩)
    · exact Or.inr (Or.inl hgt)
  lt_iff_le_not_ge a b := by
    constructor
    · rintro (hc | ⟨hc, hw⟩)
      · refine ⟨Or.inl hc, ?_⟩
        rintro (hba | ⟨hba, _⟩) <;> linarith
      · refine ⟨Or.inr ⟨hc, hw.le⟩, ?_⟩
        rintro (hba | ⟨_, hbw⟩) <;> linarith
    · rintro ⟨hab, hba⟩
      rcases hab with hc | ⟨hc, hw⟩
      · exact Or.inl hc
      · rcases hw.lt_or_eq with hlt | heq
        · exact Or.inr ⟨hc, hlt⟩
        · exact absurd (Or.inr ⟨hc.symm, heq.symm.le⟩) hba
  toDecidableLE a b := by classical exact inferInstance

/-- Comparison indicator `\phi(\bar a, \bar b)` from equation `(phi)`. -/
@[expose]
def phi (a b : RI) : ℝ :=
  (a.c - b.c) + (1 - Real.sign |a.c - b.c|) * (a.w / b.w - 1)

theorem phi_def (a b : RI) :
    phi a b = (a.c - b.c) + (1 - Real.sign |a.c - b.c|) * (a.w / b.w - 1) := rfl

/-- Characterization of `a ≤ b` via `phi a b ≤ 0`. -/
theorem le_iff_phi_nonpos (a b : RI) : a ≤ b ↔ phi a b ≤ 0 := by
  rw [phi_def, le_iff]
  by_cases hc : a.c = b.c
  · rw [hc]
    have hsign : Real.sign |b.c - b.c| = 0 := by simp
    rw [hsign]
    have hbw : 0 < b.w := b.w_pos
    simp only [sub_self, sub_zero, zero_add, one_mul, sub_nonpos, div_le_one hbw,
      lt_self_iff_false, false_or, true_and]
  · have hpos : 0 < |a.c - b.c| := abs_pos.mpr (sub_ne_zero.mpr hc)
    have hsign : Real.sign |a.c - b.c| = 1 := Real.sign_of_pos hpos
    rw [hsign, sub_self, zero_mul, add_zero, sub_nonpos]
    constructor
    · rintro (hlt | ⟨heq, _⟩)
      · exact hlt.le
      · exact absurd heq hc
    · intro hle
      exact Or.inl (lt_of_le_of_ne hle hc)

/-- Numerical example following Lemma `phi` (`a = [0, 3], b = [1, 2], c = [3, 4]`). -/
theorem example_orderings_phi :
    let a : RI := ⟨0, 3, by norm_num⟩
    let b : RI := ⟨1, 2, by norm_num⟩
    let c : RI := ⟨3, 4, by norm_num⟩
    phi a b = 2 ∧ 0 < phi a b ∧ phi a c = -2 ∧ phi a c < 0 ∧ b < a ∧ a < c := by
  intro a b c
  have hac : a.c = 3 / 2 := by rw [c_def]; norm_num
  have haw : a.w = 3 / 2 := by rw [w_def]; norm_num
  have hbc : b.c = 3 / 2 := by rw [c_def]; norm_num
  have hbw : b.w = 1 / 2 := by rw [w_def]; norm_num
  have hcc : c.c = 7 / 2 := by rw [c_def]; norm_num
  have hcw : c.w = 1 / 2 := by rw [w_def]; norm_num
  have hphi_ab : phi a b = 2 := by
    rw [phi_def, hac, hbc, haw, hbw]
    norm_num
  have hphi_ac : phi a c = -2 := by
    have hs : Real.sign (2 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
    rw [phi_def, hac, hcc, haw, hcw]
    norm_num [hs]
  refine ⟨hphi_ab, by linarith, hphi_ac, by linarith, ?_, ?_⟩
  · exact Or.inr ⟨by rw [hbc, hac], by rw [hbw, haw]; norm_num⟩
  · exact Or.inl (by rw [hac, hcc]; norm_num)

/-- Center-radius partial order `a ≼ b` (`a.c ≤ b.c ∧ a.w ≤ b.w`). -/
@[expose]
def preceq (a b : RI) : Prop := a.c ≤ b.c ∧ a.w ≤ b.w

/-- Strict center-radius partial order `a ≺ b` (`a ≼ b ∧ a ≠ b`). -/
@[expose]
def prec (a b : RI) : Prop := preceq a b ∧ a ≠ b

/-- Center-radius partial order notation `a ≼ b`. -/
scoped[Papers.arxiv_2511_21696] infix:50 " ≼ " => RI.preceq
/-- Strict center-radius partial order notation `a ≺ b`. -/
scoped[Papers.arxiv_2511_21696] infix:50 " ≺ " => RI.prec

theorem preceq_iff (a b : RI) : a ≼ b ↔ a.c ≤ b.c ∧ a.w ≤ b.w := Iff.rfl

theorem prec_iff (a b : RI) : a ≺ b ↔ (a ≼ b) ∧ a ≠ b := Iff.rfl

theorem preceq_refl (a : RI) : a ≼ a := ⟨le_rfl, le_rfl⟩

theorem preceq_trans {a b c : RI} (hab : a ≼ b) (hbc : b ≼ c) : a ≼ c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

theorem preceq_antisymm {a b : RI} (hab : a ≼ b) (hba : b ≼ a) : a = b :=
  ext_cr (le_antisymm hab.1 hba.1) (le_antisymm hab.2 hba.2)

/-- Lemma 2.5: `a ≼ b` implies `a ≤ b`. -/
theorem preceq_le {a b : RI} (h : a ≼ b) : a ≤ b := by
  rcases h.1.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, h.2⟩

/-- Strictness witness for Lemma 2.5: `[0, 4] ≤ [2, 3]` yet
`¬ ([0, 4] ≼ [2, 3])`. -/
theorem exists_le_not_preceq : ∃ a b : RI, a ≤ b ∧ ¬ (a ≼ b) := by
  refine ⟨⟨0, 4, by norm_num⟩, ⟨2, 3, by norm_num⟩, ?_, ?_⟩
  · exact Or.inl (by rw [c_def, c_def]; norm_num)
  · intro h
    have hw : (⟨0, 4, by norm_num⟩ : RI).w ≤ (⟨2, 3, by norm_num⟩ : RI).w := h.2
    rw [w_def, w_def] at hw
    norm_num at hw

/-- Interval inclusion partial order `a ⊆ᵢ b` (`b.lo ≤ a.lo ∧ a.hi ≤ b.hi`). -/
@[expose]
def subinterval (a b : RI) : Prop := b.lo ≤ a.lo ∧ a.hi ≤ b.hi

/-- Strict interval inclusion `a ⊂ᵢ b` (`a ⊆ᵢ b ∧ a ≠ b`). -/
@[expose]
def ssubinterval (a b : RI) : Prop := subinterval a b ∧ a ≠ b

/-- Interval inclusion notation `a ⊆ᵢ b`. -/
scoped[Papers.arxiv_2511_21696] infix:50 " ⊆ᵢ " => RI.subinterval
/-- Strict interval inclusion notation `a ⊂ᵢ b`. -/
scoped[Papers.arxiv_2511_21696] infix:50 " ⊂ᵢ " => RI.ssubinterval

theorem subinterval_iff (a b : RI) : a ⊆ᵢ b ↔ b.lo ≤ a.lo ∧ a.hi ≤ b.hi := Iff.rfl

theorem ssubinterval_iff (a b : RI) : a ⊂ᵢ b ↔ (a ⊆ᵢ b) ∧ a ≠ b := Iff.rfl

theorem subinterval_iff_mem {a b : RI} :
    a ⊆ᵢ b ↔ ∀ x : ℝ, a.toRealInterval.mem x → b.toRealInterval.mem x := by
  constructor
  · intro hab x hx
    exact ⟨hab.1.trans hx.1, hx.2.trans hab.2⟩
  · intro h
    exact ⟨(h a.lo a.toRealInterval.mem_lo).1, (h a.hi a.toRealInterval.mem_hi).2⟩

theorem subinterval_refl (a : RI) : a ⊆ᵢ a := ⟨le_rfl, le_rfl⟩

theorem subinterval_trans {a b c : RI} (hab : a ⊆ᵢ b) (hbc : b ⊆ᵢ c) : a ⊆ᵢ c :=
  ⟨hbc.1.trans hab.1, hab.2.trans hbc.2⟩

theorem subinterval_antisymm {a b : RI} (hab : a ⊆ᵢ b) (hba : b ⊆ᵢ a) : a = b :=
  RI.ext (le_antisymm hba.1 hab.1) (le_antisymm hab.2 hba.2)

/-- Equivalent characterizations of equality in `RI` (Section 2.1 Proposition). -/
theorem eq_tfae (a b : RI) :
    List.TFAE
      [a = b,
       a.c = b.c ∧ a.w = b.w,
       a.lo = b.lo ∧ a.hi = b.hi,
       a ≤ b ∧ b ≤ a,
       a ⊆ᵢ b ∧ b ⊆ᵢ a,
       a ≼ b ∧ b ≼ a] := by
  tfae_have 1 ↔ 2 := ext_cr_iff a b
  tfae_have 1 ↔ 3 := ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ RI.ext h1 h2⟩
  tfae_have 1 ↔ 4 := ⟨fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
  tfae_have 1 ↔ 5 :=
    ⟨fun h ↦ h ▸ ⟨subinterval_refl a, subinterval_refl a⟩,
     fun ⟨h1, h2⟩ ↦ subinterval_antisymm h1 h2⟩
  tfae_have 1 ↔ 6 :=
    ⟨fun h ↦ h ▸ ⟨preceq_refl a, preceq_refl a⟩, fun ⟨h1, h2⟩ ↦ preceq_antisymm h1 h2⟩
  tfae_finish

/-! ### Subsection 2.2.1–2.2.2: Addition, Subtraction Primitive, and Scalar Multiplication -/

/-- Interval addition `\bar a + \bar b = \langle a_c + b_c; a_w b_w\rangle`. -/
instance instAdd : Add RI where
  add a b := ofCR (a.c + b.c) (a.w * b.w) (mul_pos a.w_pos b.w_pos)

/-- Zero interval `\bar 0 = \langle 0; 1\rangle = [-1, 1]`. -/
instance instZero : Zero RI where
  zero := ofCR 0 1 zero_lt_one

/-- Additive inverse `-\bar a = \langle -a_c; a_w^{-1}\rangle`. -/
instance instNeg : Neg RI where
  neg a := ofCR (-a.c) a.w⁻¹ (inv_pos.mpr a.w_pos)

/-- Interval subtraction `\bar a - \bar b = \langle a_c - b_c; a_w / b_w\rangle`. -/
instance instSub : Sub RI where
  sub a b := ofCR (a.c - b.c) (a.w / b.w) (div_pos a.w_pos b.w_pos)

/-- Scalar multiplication `k \cdot \bar a = \langle k a_c; a_w^k\rangle`. -/
instance instSMulReal : SMul ℝ RI where
  smul k a := ofCR (k * a.c) (a.w ^ k) (Real.rpow_pos_of_pos a.w_pos k)

@[simp]
theorem add_c (a b : RI) : (a + b).c = a.c + b.c := ofCR_c _ _ _

@[simp]
theorem add_w (a b : RI) : (a + b).w = a.w * b.w := ofCR_w _ _ _

@[simp]
theorem zero_c : (0 : RI).c = 0 := ofCR_c 0 1 zero_lt_one

@[simp]
theorem zero_w : (0 : RI).w = 1 := ofCR_w 0 1 zero_lt_one

@[simp]
theorem zero_lo : (0 : RI).lo = -1 := by rw [lo_eq_c_sub_w, zero_c, zero_w]; norm_num

@[simp]
theorem zero_hi : (0 : RI).hi = 1 := by rw [hi_eq_c_add_w, zero_c, zero_w]; norm_num

@[simp]
theorem neg_c (a : RI) : (-a).c = -a.c := ofCR_c (-a.c) a.w⁻¹ (inv_pos.mpr a.w_pos)

@[simp]
theorem neg_w (a : RI) : (-a).w = a.w⁻¹ := ofCR_w (-a.c) a.w⁻¹ (inv_pos.mpr a.w_pos)

@[simp]
theorem sub_c (a b : RI) : (a - b).c = a.c - b.c := ofCR_c _ _ _

@[simp]
theorem sub_w (a b : RI) : (a - b).w = a.w / b.w := ofCR_w _ _ _

@[simp]
theorem smul_c (k : ℝ) (a : RI) : (k • a).c = k * a.c :=
  ofCR_c (k * a.c) (a.w ^ k) (Real.rpow_pos_of_pos a.w_pos k)

@[simp]
theorem smul_w (k : ℝ) (a : RI) : (k • a).w = a.w ^ k :=
  ofCR_w (k * a.c) (a.w ^ k) (Real.rpow_pos_of_pos a.w_pos k)

theorem add_def (a b : RI) : a + b = ofCR (a.c + b.c) (a.w * b.w) (mul_pos a.w_pos b.w_pos) :=
  rfl

theorem smul_def (k : ℝ) (a : RI) :
    k • a = ofCR (k * a.c) (a.w ^ k) (Real.rpow_pos_of_pos a.w_pos k) :=
  rfl

/-- Explicit endpoint formula for `a + b` (Lemma following Definition 2.9). -/
theorem existsUnique_endpoints_add (a b : RI) :
    ∃! c : RI, c = a + b ∧
      c.lo = (2 * (a.lo + a.hi + b.lo + b.hi) - (a.hi - a.lo) * (b.hi - b.lo)) / 4 ∧
      c.hi = (2 * (a.lo + a.hi + b.lo + b.hi) + (a.hi - a.lo) * (b.hi - b.lo)) / 4 := by
  refine ⟨a + b, ⟨rfl, ?_, ?_⟩, fun d hd ↦ hd.1⟩
  · rw [lo_eq_c_sub_w, add_c, add_w, a.c_def, b.c_def, a.w_def, b.w_def]; ring
  · rw [hi_eq_c_add_w, add_c, add_w, a.c_def, b.c_def, a.w_def, b.w_def]; ring

noncomputable instance instAddCommGroup : AddCommGroup RI where
  add_assoc a b c := by apply ext_cr <;> simp [add_assoc, mul_assoc]
  zero_add a := by apply ext_cr <;> simp
  add_zero a := by apply ext_cr <;> simp
  neg_add_cancel a := by
    apply ext_cr
    · simp
    · simp [inv_mul_cancel₀ a.w_ne_zero]
  add_comm a b := by apply ext_cr <;> simp [add_comm, mul_comm]
  sub_eq_add_neg a b := by apply ext_cr <;> simp [sub_eq_add_neg, div_eq_mul_inv]
  nsmul n a := (n : ℝ) • a
  nsmul_zero a := by
    change ((0 : ℕ) : ℝ) • a = 0
    apply ext_cr <;> simp
  nsmul_succ n a := by
    change ((n + 1 : ℕ) : ℝ) • a = ((n : ℕ) : ℝ) • a + a
    apply ext_cr
    · simp only [smul_c, add_c]; push_cast; ring
    · simp only [smul_w, add_w]; push_cast; rw [Real.rpow_add a.w_pos, Real.rpow_one]
  zsmul k a := (k : ℝ) • a
  zsmul_zero' a := by
    change ((0 : ℤ) : ℝ) • a = 0
    apply ext_cr <;> simp
  zsmul_succ' n a := by
    change ((n.succ : ℤ) : ℝ) • a = ((n : ℤ) : ℝ) • a + a
    apply ext_cr
    · simp only [smul_c, add_c]; push_cast; ring
    · simp only [smul_w, add_w]; push_cast; rw [Real.rpow_add a.w_pos, Real.rpow_one]
  zsmul_neg' n a := by
    change ((Int.negSucc n : ℤ) : ℝ) • a = -(((n.succ : ℤ) : ℝ) • a)
    apply ext_cr
    · simp only [smul_c, neg_c]; push_cast; ring
    · simp only [smul_w, neg_w]
      rw [Int.cast_negSucc, Real.rpow_neg a.w_pos.le]; push_cast; rfl

/-- Ordered additive group instance (Proposition 2.11 (5)–(6)). -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid RI where
  add_le_add_left a b hab c := by
    rcases hab with hlt | ⟨heq, hw⟩
    · exact Or.inl (by simpa [add_c] using add_lt_add_left hlt c.c)
    · exact Or.inr ⟨by simp [heq], by
        simpa [add_w] using mul_le_mul_of_nonneg_right hw c.w_pos.le⟩

/-- Proposition 2.11 (3): unique additive identity `⟨0; 1⟩ = [-1, 1]`. -/
theorem existsUnique_zero :
    (∃! z : RI, ∀ a : RI, a + z = a) ∧
      (0 : RI) = ofCR 0 1 zero_lt_one ∧ (0 : RI) = ⟨-1, 1, by norm_num⟩ ∧
      ∀ a : RI, a + (0 : RI) = a :=
  ⟨⟨0, add_zero, fun z hz ↦ (zero_add z).symm.trans (hz 0)⟩,
    rfl, RI.ext (by simp) (by simp), add_zero⟩

/-- Proposition 2.11 (4): unique additive inverse `-a = ⟨-a_c; a_w⁻¹⟩`. -/
theorem existsUnique_neg (a : RI) :
    (∃! e : RI, a + e = 0) ∧ a + (-a) = 0 ∧
      -a = ofCR (-a.c) a.w⁻¹ (inv_pos.mpr a.w_pos) :=
  ⟨⟨-a, add_neg_cancel a, fun _ he ↦ eq_neg_of_add_eq_zero_right he⟩,
    add_neg_cancel a, rfl⟩

/-- Proposition 2.11 (5): `a + c ≤ b + c ↔ a ≤ b`. -/
theorem add_le_add_iff_right_p1 (a b c : RI) : a + c ≤ b + c ↔ a ≤ b :=
  add_le_add_iff_right c

/-- Proposition 2.11 (6): `a ≤ b → c ≤ d → a + c ≤ b + d`. -/
theorem add_le_add_p1 {a b c d : RI} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  add_le_add hab hcd

/-- Interval inclusion relation on `NumericalAnalysis.RealInterval`. -/
@[expose]
def realIntervalSubset (I J : RealInterval) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

/-- Strict interval inclusion relation on `NumericalAnalysis.RealInterval`. -/
@[expose]
def realIntervalSSubset (I J : RealInterval) : Prop := realIntervalSubset I J ∧ I ≠ J

theorem realIntervalSubset_iff (I J : RealInterval) :
    realIntervalSubset I J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Iff.rfl

theorem realIntervalSSubset_iff (I J : RealInterval) :
    realIntervalSSubset I J ↔ (realIntervalSubset I J) ∧ I ≠ J := Iff.rfl

@[simp]
theorem toRealInterval_subinterval_iff (a b : RI) :
    realIntervalSubset a.toRealInterval b.toRealInterval ↔ a ⊆ᵢ b := Iff.rfl

@[simp]
theorem toRealInterval_ssubinterval_iff (a b : RI) :
    realIntervalSSubset a.toRealInterval b.toRealInterval ↔ a ⊂ᵢ b := by
  simp only [realIntervalSSubset, ssubinterval, toRealInterval_subinterval_iff, ne_eq,
    toRealInterval_injective.eq_iff]

private theorem realIntervalSSubset_of_mid_eq_rad_lt {I J : RealInterval}
    (hmid : I.mid = J.mid) (hrad : I.rad < J.rad) : realIntervalSSubset I J := by
  refine ⟨⟨?_, ?_⟩, fun h ↦ by linarith [congrArg RealInterval.rad h]⟩
  · rw [I.lo_eq_mid_sub_rad, J.lo_eq_mid_sub_rad, hmid]; linarith
  · rw [I.hi_eq_mid_add_rad, J.hi_eq_mid_add_rad, hmid]; linarith

/-- Proposition 2.12 comparing `c = a + b` with Moore addition `d = a ⊕ b`
(`RealInterval.add`). -/
theorem add_vs_mooreAdd (a b : RI) :
    let c := (a + b).toRealInterval
    let d := a.toRealInterval.add b.toRealInterval
    (a.w⁻¹ + b.w⁻¹ = 1 → c = d) ∧
    (a.w⁻¹ + b.w⁻¹ < 1 → realIntervalSSubset d c) ∧
    (1 < a.w⁻¹ + b.w⁻¹ → realIntervalSSubset c d) := by
  intro c d
  have haw : 0 < a.w := a.w_pos
  have hbw : 0 < b.w := b.w_pos
  have hmid_c : c.mid = a.c + b.c := by simp [c]
  have hmid_d : d.mid = a.c + b.c := by simp [d, RealInterval.mid_add]
  have hrad_c : c.rad = a.w * b.w := by simp [c]
  have hrad_d : d.rad = a.w + b.w := by simp [d, RealInterval.rad_add]
  have hdiff : (a.w⁻¹ + b.w⁻¹ - 1) * (a.w * b.w) = a.w + b.w - a.w * b.w := by
    field_simp [haw.ne', hbw.ne']
    ring
  refine ⟨fun h1 ↦ ?_, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hrad : c.rad = d.rad := by
      rw [hrad_c, hrad_d]
      nlinarith [hdiff, h1]
    ext
    · rw [c.lo_eq_mid_sub_rad, d.lo_eq_mid_sub_rad, hmid_c, hmid_d, hrad]
    · rw [c.hi_eq_mid_add_rad, d.hi_eq_mid_add_rad, hmid_c, hmid_d, hrad]
  · refine realIntervalSSubset_of_mid_eq_rad_lt (hmid_d.trans hmid_c.symm) ?_
    rw [hrad_d, hrad_c]
    have hprod : (a.w⁻¹ + b.w⁻¹ - 1) * (a.w * b.w) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (mul_pos haw hbw)
    linarith
  · refine realIntervalSSubset_of_mid_eq_rad_lt (hmid_c.trans hmid_d.symm) ?_
    rw [hrad_c, hrad_d]
    have hprod : 0 < (a.w⁻¹ + b.w⁻¹ - 1) * (a.w * b.w) :=
      mul_pos (sub_pos.mpr hgt) (mul_pos haw hbw)
    linarith

/-- Numerical example following Proposition 2.12. -/
theorem example_add_moore :
    let a : RI := ⟨-5, -1, by norm_num⟩
    let b₁ : RI := ⟨1, 3, by norm_num⟩
    let b₂ : RI := ⟨1, 5, by norm_num⟩
    let b₃ : RI := ⟨1, 7, by norm_num⟩
    (a + b₁ = ⟨-3, 1, by norm_num⟩ ∧
      a + b₂ = ⟨-4, 4, by norm_num⟩ ∧
      a + b₃ = ⟨-5, 7, by norm_num⟩) ∧
    (a.toRealInterval.add b₁.toRealInterval = ⟨-4, 2, by norm_num⟩ ∧
      a.toRealInterval.add b₂.toRealInterval = ⟨-4, 4, by norm_num⟩ ∧
      a.toRealInterval.add b₃.toRealInterval = ⟨-4, 6, by norm_num⟩) := by
  intro a b₁ b₂ b₃
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · apply ext_cr
    · rw [add_c, c_def, c_def, c_def]; norm_num
    · rw [add_w, w_def, w_def, w_def]; norm_num
  · apply ext_cr
    · rw [add_c, c_def, c_def, c_def]; norm_num
    · rw [add_w, w_def, w_def, w_def]; norm_num
  · apply ext_cr
    · rw [add_c, c_def, c_def, c_def]; norm_num
    · rw [add_w, w_def, w_def, w_def]; norm_num
  · ext <;> simp [RealInterval.add_lo, RealInterval.add_hi] <;> norm_num
  · ext <;> simp [RealInterval.add_lo, RealInterval.add_hi] <;> norm_num
  · ext <;> simp [RealInterval.add_lo, RealInterval.add_hi] <;> norm_num

/-- Explicit endpoint formula for `k • a` (Lemma following Definition 2.14). -/
theorem existsUnique_endpoints_smul (k : ℝ) (a : RI) :
    ∃! c : RI, c = k • a ∧ c.lo = k * a.c - a.w ^ k ∧ c.hi = k * a.c + a.w ^ k :=
  ⟨k • a, ⟨rfl, rfl, rfl⟩, fun _ hc ↦ hc.1⟩

noncomputable instance instModuleReal : Module ℝ RI where
  one_smul a := by apply ext_cr <;> simp
  mul_smul k l a := by
    apply ext_cr
    · simp [mul_assoc]
    · simp only [smul_w]
      rw [← Real.rpow_mul a.w_pos.le, mul_comm k l]
  smul_zero k := by apply ext_cr <;> simp
  smul_add k a b := by
    apply ext_cr
    · simp [mul_add]
    · simp [Real.mul_rpow a.w_pos.le b.w_pos.le]
  add_smul k l a := by
    apply ext_cr
    · simp [add_mul]
    · simp [Real.rpow_add a.w_pos]
  zero_smul a := by apply ext_cr <;> simp

/-- Proposition 2.16 (5), non-negative scalar case. -/
theorem smul_le_smul_of_nonneg {k : ℝ} (hk : 0 ≤ k) {a b : RI} (hab : a ≤ b) :
    k • a ≤ k • b := by
  rcases hab with hlt | ⟨heq, hw⟩
  · rcases hk.eq_or_lt with rfl | hkpos
    · simp
    · exact Or.inl (by simpa [smul_c] using mul_lt_mul_of_pos_left hlt hkpos)
  · exact Or.inr ⟨by simp [heq], by
      simpa [smul_w] using Real.rpow_le_rpow a.w_pos.le hw hk⟩

/-- Proposition 2.16 (5), negative scalar case. -/
theorem smul_le_smul_of_nonpos {k : ℝ} (hk : k < 0) {a b : RI} (hab : a ≤ b) :
    k • b ≤ k • a := by
  rcases hab with hlt | ⟨heq, hw⟩
  · exact Or.inl (by simpa [smul_c] using mul_lt_mul_of_neg_left hlt hk)
  · refine Or.inr ⟨by simp [heq], ?_⟩
    simp only [smul_w]
    rw [← neg_neg k, Real.rpow_neg b.w_pos.le, Real.rpow_neg a.w_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos a.w_pos _)
      (Real.rpow_le_rpow a.w_pos.le hw (neg_pos.mpr hk).le)

/-- Remark 2.17: `-a = (-1 : ℝ) • a`. -/
theorem neg_eq_neg_one_smul (a : RI) : -a = (-1 : ℝ) • a := by
  apply ext_cr <;> simp [neg_c a, neg_w a]

/-- Finite linear combination formula `\sum_{i \in s} k_i \bar a_i` (Proposition following
Remark 2.17). -/
theorem finset_linearCombination {ι : Type*} (s : Finset ι) (k : ι → ℝ) (a : ι → RI) :
    ∑ i ∈ s, k i • a i =
      ofCR (∑ i ∈ s, k i * (a i).c) (∏ i ∈ s, (a i).w ^ k i)
        (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (a i).w_pos (k i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply ext_cr <;> simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ih]
      apply ext_cr <;> simp [Finset.sum_insert hi, Finset.prod_insert hi]

/-- Proposition 2.19 comparing `c = k • a` with Moore scalar multiplication
`d = k ⊙ a` (`RealInterval.smul`). -/
theorem smul_vs_mooreSmul (k : ℝ) (a : RI) :
    let c := (k • a).toRealInterval
    let d := RealInterval.smul k a.toRealInterval
    (|k| * a.w = a.w ^ k → c = d) ∧
    (|k| * a.w < a.w ^ k → realIntervalSSubset d c) ∧
    (a.w ^ k < |k| * a.w → realIntervalSSubset c d) := by
  intro c d
  have hmid_c : c.mid = k * a.c := by simp [c]
  have hmid_d : d.mid = k * a.c := by simp [d, RealInterval.mid_smul]
  have hrad_c : c.rad = a.w ^ k := by simp [c]
  have hrad_d : d.rad = |k| * a.w := by simp [d, RealInterval.rad_smul]
  refine ⟨fun heq ↦ ?_, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hrad : c.rad = d.rad := by rw [hrad_c, hrad_d, heq]
    ext
    · rw [c.lo_eq_mid_sub_rad, d.lo_eq_mid_sub_rad, hmid_c, hmid_d, hrad]
    · rw [c.hi_eq_mid_add_rad, d.hi_eq_mid_add_rad, hmid_c, hmid_d, hrad]
  · refine realIntervalSSubset_of_mid_eq_rad_lt (hmid_d.trans hmid_c.symm) ?_
    rwa [hrad_d, hrad_c]
  · refine realIntervalSSubset_of_mid_eq_rad_lt (hmid_c.trans hmid_d.symm) ?_
    rwa [hrad_c, hrad_d]

/-- Numerical verification of all 34 cases in Example 2.20 for `a₁ = [-2, -1]`,
`a₂ = [1, 5]`, and `a₃ = [1, 9]`. -/
theorem example_smul_moore :
    let a₁ : RI := ⟨-2, -1, by norm_num⟩
    let a₂ : RI := ⟨1, 5, by norm_num⟩
    let a₃ : RI := ⟨1, 9, by norm_num⟩
    ((-1 : ℝ) • a₁ = ⟨-1 / 2, 7 / 2, by norm_num⟩ ∧
      (0 : ℝ) • a₁ = ⟨-1, 1, by norm_num⟩ ∧
      ((1 / 2 : ℝ) • a₁).lo = -3 / 4 - Real.sqrt 2 / 2 ∧
      ((1 / 2 : ℝ) • a₁).hi = -3 / 4 + Real.sqrt 2 / 2 ∧
      (1 : ℝ) • a₁ = a₁ ∧
      (2 : ℝ) • a₁ = ⟨-13 / 4, -11 / 4, by norm_num⟩ ∧
      RealInterval.smul (-1) a₁.toRealInterval = ⟨1, 2, by norm_num⟩ ∧
      RealInterval.smul 0 a₁.toRealInterval = RealInterval.singleton 0 ∧
      RealInterval.smul (1 / 2) a₁.toRealInterval = ⟨-1, -1 / 2, by norm_num⟩ ∧
      RealInterval.smul 1 a₁.toRealInterval = a₁.toRealInterval ∧
      RealInterval.smul 2 a₁.toRealInterval = ⟨-4, -2, by norm_num⟩) ∧
    ((-1 : ℝ) • a₂ = ⟨-7 / 2, -5 / 2, by norm_num⟩ ∧
      (0 : ℝ) • a₂ = ⟨-1, 1, by norm_num⟩ ∧
      (1 : ℝ) • a₂ = a₂ ∧
      ((3 / 2 : ℝ) • a₂).lo = 9 / 2 - 2 * Real.sqrt 2 ∧
      ((3 / 2 : ℝ) • a₂).hi = 9 / 2 + 2 * Real.sqrt 2 ∧
      (2 : ℝ) • a₂ = ⟨2, 10, by norm_num⟩ ∧
      (3 : ℝ) • a₂ = ⟨1, 17, by norm_num⟩ ∧
      RealInterval.smul (-1) a₂.toRealInterval = ⟨-5, -1, by norm_num⟩ ∧
      RealInterval.smul 0 a₂.toRealInterval = RealInterval.singleton 0 ∧
      RealInterval.smul 1 a₂.toRealInterval = a₂.toRealInterval ∧
      RealInterval.smul (3 / 2) a₂.toRealInterval = ⟨3 / 2, 15 / 2, by norm_num⟩ ∧
      RealInterval.smul 2 a₂.toRealInterval = ⟨2, 10, by norm_num⟩ ∧
      RealInterval.smul 3 a₂.toRealInterval = ⟨3, 15, by norm_num⟩) ∧
    ((-1 / 2 : ℝ) • a₃ = ⟨-3, -2, by norm_num⟩ ∧
      (0 : ℝ) • a₃ = ⟨-1, 1, by norm_num⟩ ∧
      (1 / 2 : ℝ) • a₃ = ⟨1 / 2, 9 / 2, by norm_num⟩ ∧
      ((3 / 4 : ℝ) • a₃).lo = 15 / 4 - 2 * Real.sqrt 2 ∧
      ((3 / 4 : ℝ) • a₃).hi = 15 / 4 + 2 * Real.sqrt 2 ∧
      (1 : ℝ) • a₃ = a₃ ∧
      (2 : ℝ) • a₃ = ⟨-6, 26, by norm_num⟩ ∧
      RealInterval.smul (-1 / 2) a₃.toRealInterval = ⟨-9 / 2, -1 / 2, by norm_num⟩ ∧
      RealInterval.smul 0 a₃.toRealInterval = RealInterval.singleton 0 ∧
      RealInterval.smul (1 / 2) a₃.toRealInterval = ⟨1 / 2, 9 / 2, by norm_num⟩ ∧
      RealInterval.smul (3 / 4) a₃.toRealInterval = ⟨3 / 4, 27 / 4, by norm_num⟩ ∧
      RealInterval.smul 1 a₃.toRealInterval = a₃.toRealInterval ∧
      RealInterval.smul 2 a₃.toRealInterval = ⟨2, 18, by norm_num⟩) := by
  intro a₁ a₂ a₃
  have hsqrt_half : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp; linarith
  have hpow2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hpow4_34 : (4 : ℝ) ^ (3 / 4 : ℝ) = 2 * Real.sqrt 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    nth_rw 1 [h4]
    rw [← Real.rpow_mul (by norm_num)]
    have hexp : (2 : ℝ) * (3 / 4) = 3 / 2 := by norm_num
    rw [hexp, hpow2_32]
  have hpow4_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow4_neg_half : (4 : ℝ) ^ (-1 / 2 : ℝ) = 1 / 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num), hpow4_half]
    norm_num
  have hzero_smul : ∀ x : RI, (0 : ℝ) • x = ⟨-1, 1, by norm_num⟩ := fun x ↦ by
    apply ext_cr <;> simp [c_def, w_def]
  have hm_zero_smul : ∀ x : RI, RealInterval.smul 0 x.toRealInterval = RealInterval.singleton 0 :=
    fun x ↦ by ext <;> simp
  have hm_one_smul : ∀ x : RI, RealInterval.smul 1 x.toRealInterval = x.toRealInterval :=
    fun x ↦ by ext <;> simp [x.lt.le]
  refine ⟨⟨?_, hzero_smul a₁, ?_, ?_, one_smul ℝ a₁, ?_, ?_, hm_zero_smul a₁, ?_,
      hm_one_smul a₁, ?_⟩,
    ⟨?_, hzero_smul a₂, one_smul ℝ a₂, ?_, ?_, ?_, ?_, ?_, hm_zero_smul a₂, hm_one_smul a₂,
      ?_, ?_, ?_⟩,
    ⟨?_, hzero_smul a₃, ?_, ?_, ?_, one_smul ℝ a₃, ?_, ?_, hm_zero_smul a₃, ?_, ?_,
      hm_one_smul a₃, ?_⟩⟩
  · apply ext_cr
    · rw [smul_c, c_def, c_def]; norm_num
    · rw [smul_w, w_def, w_def]; norm_num [Real.rpow_neg_one]
  · rw [lo_eq_c_sub_w, smul_c, smul_w, c_def, w_def]; norm_num [hsqrt_half]
  · rw [hi_eq_c_add_w, smul_c, smul_w, c_def, w_def]; norm_num [hsqrt_half]
  · apply ext_cr
    · rw [smul_c, c_def, c_def]; norm_num
    · rw [smul_w, w_def, w_def]; norm_num
  · ext <;> simp <;> norm_num
  · ext <;> simp <;> norm_num
  · ext <;> simp <;> norm_num
  · apply ext_cr
    · rw [smul_c, c_def, c_def]; norm_num
    · rw [smul_w, w_def, w_def]; norm_num [Real.rpow_neg_one]
  · rw [lo_eq_c_sub_w, smul_c, smul_w, c_def, w_def]; norm_num [hpow2_32]
  · rw [hi_eq_c_add_w, smul_c, smul_w, c_def, w_def]; norm_num [hpow2_32]
  · apply ext_cr
    · rw [smul_c, c_def, c_def]; norm_num
    · rw [smul_w, w_def, w_def]; norm_num
  · apply ext_cr
    · rw [smul_c, c_def, c_def]; norm_num
    · rw [smul_w, w_def, w_def]; norm_num
  · ext <;> simp <;> norm_num
  · ext <;> simp <;> norm_num
  · ext <;> simp <;> norm_num
  · ext <;> simp <;> norm_num
  · apply ext_cr
    · rw [smul_c, c_def, c_def]; norm_num
    · rw [smul_w, w_def, w_def]; norm_num [hpow4_neg_half]
  · apply ext_cr
    · rw [smul_c, c_def, c_def]; norm_num
    · rw [smul_w, w_def, w_def]; norm_num [hpow4_half]
  · rw [lo_eq_c_sub_w, smul_c, smul_w, c_def, w_def]; norm_num [hpow4_34]
  · rw [hi_eq_c_add_w, smul_c, smul_w, c_def, w_def]; norm_num [hpow4_34]
  · apply ext_cr
    · rw [smul_c, c_def, c_def]; norm_num
    · rw [smul_w, w_def, w_def]; norm_num
  · ext <;> simp <;> norm_num
  · ext <;> simp <;> norm_num
  · ext <;> simp <;> norm_num
  · ext <;> simp <;> norm_num

end RI

end

end Papers.arxiv_2511_21696
