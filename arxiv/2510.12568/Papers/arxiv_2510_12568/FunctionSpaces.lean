module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilek Söylemez, Mehmet Ünver, "On
   Korovkin-type theorems including exponential test functions on infinite intervals through
   power series convergence", arXiv:2510.12568, https://arxiv.org/abs/2510.12568. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

/-!
# Function Spaces on `[0, ∞)` and Exponential Test Functions

This module formalizes the half-line function spaces, Banach-lattice structures, completeness
result, exponential test functions, and compactified uniform-continuity estimates from Section 2
and Sections 3–5 of `arXiv:2510.12568`.

## Main declarations

* `HalfLine`: the closed half-line `[0, ∞)` realized as `Set.Ici (0 : ℝ)`.
* `BoundedHalfLineFun`: the space `B[0, ∞)` of bounded real-valued functions on `[0, ∞)` with
  supremum norm, realized as `lp (fun _ : HalfLine ↦ ℝ) ∞`.
* `ConvAtInftyFun`: predicate asserting existence of a finite limit as `ξ → ∞` along `[0, ∞)`.
* `BConv`: the closed Banach sublattice `B_*[0, ∞) ⊆ B[0, ∞)` of bounded functions admitting a
  finite limit at infinity, equipped with `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`,
  `Lattice`, `IsOrderedAddMonoid`, `PosSMulMono ℝ`, `HasSolidNorm`, `HasAMNorm`, constant elements
  `bConvConst`, unit `1`, and limit functional `bConvLim` / `bConvLimPLM` / `bConvLimCLM`.
* `isClosed_bConv`, `instCompleteSpaceBConv`: completeness of `B_*[0, ∞)` as a closed subspace of
  `B[0, ∞)`.
* `CConv`: the closed Banach sublattice `C_*[0, ∞) ⊆ C_b([0, ∞), ℝ)` of bounded continuous
  functions admitting a finite limit at infinity, with `isClosed_cConv`, `instCompleteSpaceCConv`,
  `cConvOfContinuousTendsto`, `cConvLim`, and the positive isometric embedding
  `cConvToBConv : CConv →ₚ[ℝ] BConv`.
* `expTestFun`, `expTestFunB`, `korovkinQuadFun`: the exponential test functions `φ_ν(t) = e^{-ν t}`
  in `C_*[0, ∞)` and `B_*[0, ∞)` together with the quadratic test function `(e^{-t} - e^{-ξ})^2`.
* `extendToUnitInterval`, `uniformContinuous_exp_cConv`, `abs_sub_le_add_mul_exp_sub_sq`:
  continuous extension of `φ ∈ C_*[0, ∞)` to `[0, 1]` via `u = e^{-t}`, uniform continuity in
  `e^{-t}`, and the quadratic Korovkin oscillation bound.

## Source correspondence

* Section 2, Eq. (2.1) (`main.tex:183`): `BoundedHalfLineFun`,
  `ConvAtInftyFun`, `BConv`, `CConv`, `cConvToBConv`.
* Section 2, Proposition 1 (`main.tex:190-193`): `isClosed_bConv`, `instCompleteSpaceBConv`.
* Section 3, Theorem 2 (`main.tex:241-256`), Eq. (3.4) (`main.tex:301`), and Section 4, Theorem 4
  (`main.tex:664-687`), Eq. (4.12) (`main.tex:705`): `expTestFun`, `expTestFunB`,
  `korovkinQuadFun`, `extendToUnitInterval`, `uniformContinuous_exp_cConv`,
  `abs_sub_le_add_mul_exp_sub_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal BoundedContinuousFunction

namespace Papers.arxiv_2510_12568

/-! ### 1. The Half-Line `[0, ∞)`, Bounded Functions `B[0, ∞)`, and Limits at Infinity -/

/-- The closed half-line `[0, ∞)` in `ℝ`. -/
@[nolint defsWithUnderscore]
abbrev HalfLine : Type := Set.Ici (0 : ℝ)

/-- The basepoint `0` in `[0, ∞)`. -/
@[expose, nolint defsWithUnderscore] def halfLineZero : HalfLine := ⟨0, le_rfl⟩

@[simp, grind =] theorem halfLineZero_val : (halfLineZero : ℝ) = 0 := rfl

/-- The space `B[0, ∞)` of bounded real-valued functions on `[0, ∞)` under the supremum norm. -/
@[nolint defsWithUnderscore]
abbrev BoundedHalfLineFun : Type := lp (fun _ : HalfLine ↦ ℝ) ∞

/-- The constant function `ξ ↦ c` as an element of `BoundedHalfLineFun`. -/
@[expose, nolint defsWithUnderscore] def constHalfLine (c : ℝ) : BoundedHalfLineFun :=
  ⟨fun _ ↦ c, memℓp_infty ⟨|c|, by rintro _ ⟨_, rfl⟩; simp [Real.norm_eq_abs]⟩⟩

@[simp, grind =] theorem constHalfLine_apply (c : ℝ) (t : HalfLine) : constHalfLine c t = c := rfl
@[simp] theorem constHalfLine_zero : constHalfLine 0 = 0 := by ext t; rfl
@[simp] theorem constHalfLine_one : constHalfLine 1 = 1 := by ext t; rfl

theorem constHalfLine_eq_smul_one (c : ℝ) :
    constHalfLine c = c • (1 : BoundedHalfLineFun) := by
  ext t; simp

@[simp]
theorem norm_constHalfLine (c : ℝ) : ‖constHalfLine c‖ = |c| := by
  have : Nonempty HalfLine := ⟨halfLineZero⟩
  rw [lp.norm_eq_ciSup]
  simp [Real.norm_eq_abs]

/-- Construct an element of `BoundedHalfLineFun` from a function bounded in absolute value by `C`.
-/
@[expose, nolint defsWithUnderscore] def boundedHalfLineFunOfAbsLe (f : HalfLine → ℝ) (C : ℝ)
    (hC : ∀ t : HalfLine, |f t| ≤ C) : BoundedHalfLineFun :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨t, rfl⟩; exact (Real.norm_eq_abs _).trans_le (hC t)⟩⟩

@[simp, grind =]
theorem boundedHalfLineFunOfAbsLe_apply (f : HalfLine → ℝ) (C : ℝ) (hC : ∀ t, |f t| ≤ C)
    (t : HalfLine) : boundedHalfLineFunOfAbsLe f C hC t = f t := rfl

theorem boundedHalfLineFun_norm_eq_ciSup (f : BoundedHalfLineFun) :
    ‖f‖ = ⨆ t : HalfLine, |f t| := by
  rw [lp.norm_eq_ciSup]
  simp only [Real.norm_eq_abs]

theorem boundedHalfLineFun_abs_apply_le_norm (f : BoundedHalfLineFun) (t : HalfLine) :
    |f t| ≤ ‖f‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f t

theorem boundedHalfLineFun_norm_le_iff {f : BoundedHalfLineFun} {C : ℝ} :
    ‖f‖ ≤ C ↔ ∀ t : HalfLine, |f t| ≤ C := by
  refine ⟨fun h t ↦ (boundedHalfLineFun_abs_apply_le_norm f t).trans h, fun h ↦ ?_⟩
  have hC : 0 ≤ C := (abs_nonneg (f halfLineZero)).trans (h halfLineZero)
  exact lp.norm_le_of_forall_le hC fun t ↦ (Real.norm_eq_abs _).trans_le (h t)

theorem norm_boundedHalfLineFunOfAbsLe_le (f : HalfLine → ℝ) (C : ℝ) (hC : ∀ t, |f t| ≤ C) :
    ‖boundedHalfLineFunOfAbsLe f C hC‖ ≤ C :=
  boundedHalfLineFun_norm_le_iff.mpr hC

/-- A real-valued function `f` on `[0, ∞)` satisfies `ConvAtInftyFun f` if it admits a finite
limit as `ξ → ∞` along `[0, ∞)`. -/
@[expose, nolint defsWithUnderscore] def ConvAtInftyFun (f : HalfLine → ℝ) : Prop :=
  ∃ l : ℝ, Tendsto f (Filter.comap Subtype.val atTop) (𝓝 l)

/-- Definitional unfolding of `ConvAtInftyFun`. -/
theorem convAtInftyFun_def (f : HalfLine → ℝ) :
    ConvAtInftyFun f ↔ ∃ l : ℝ, Tendsto f (Filter.comap Subtype.val atTop) (𝓝 l) :=
  Iff.rfl

theorem comap_halfLine_eq_atTop :
    Filter.comap (Subtype.val : HalfLine → ℝ) atTop = atTop :=
  (Filter.atTop_Ici_eq (0 : ℝ)).symm

theorem tendsto_comap_halfLine_neBot :
    (Filter.comap (Subtype.val : HalfLine → ℝ) atTop).NeBot := by
  rw [comap_halfLine_eq_atTop]
  infer_instance

theorem tendsto_comap_halfLine_iff_atTop {f : HalfLine → ℝ} {l : ℝ} :
    Tendsto f (Filter.comap Subtype.val atTop) (𝓝 l) ↔ Tendsto f atTop (𝓝 l) := by
  rw [comap_halfLine_eq_atTop]

theorem tendsto_comap_halfLine_iff_max {f : HalfLine → ℝ} {l : ℝ} :
    Tendsto f (Filter.comap Subtype.val atTop) (𝓝 l) ↔
      Tendsto (fun x : ℝ ↦ f ⟨max 0 x, le_max_left 0 x⟩) atTop (𝓝 l) := by
  rw [tendsto_comap_halfLine_iff_atTop, ← Filter.tendsto_comp_val_Ici_atTop (a := (0 : ℝ))]
  refine tendsto_congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (⟨0, le_rfl⟩ : HalfLine)] with t ht
  simp only [max_eq_right (show 0 ≤ (t : ℝ) from ht), Subtype.coe_eta]

theorem tendsto_comap_halfLine_iff_forall {f : HalfLine → ℝ} {l : ℝ} :
    Tendsto f (Filter.comap Subtype.val atTop) (𝓝 l) ↔
      ∀ ε > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (ht : 0 ≤ t), M ≤ t → |f ⟨t, ht⟩ - l| < ε := by
  rw [tendsto_comap_halfLine_iff_atTop, Metric.tendsto_atTop]
  exact ⟨fun h ε hε ↦ let ⟨a, ha⟩ := h ε hε; ⟨a.1, a.2, fun t ht hta ↦ ha ⟨t, ht⟩ hta⟩,
    fun h ε hε ↦ let ⟨M, hM0, hM⟩ := h ε hε; ⟨⟨M, hM0⟩, fun t ht ↦ hM t.1 t.2 ht⟩⟩

theorem convAtInftyFun_iff_tendsto_atTop {f : HalfLine → ℝ} :
    ConvAtInftyFun f ↔ ∃ l : ℝ, Tendsto f atTop (𝓝 l) := by
  simp only [ConvAtInftyFun, tendsto_comap_halfLine_iff_atTop]

theorem convAtInftyFun_iff_forall {f : HalfLine → ℝ} :
    ConvAtInftyFun f ↔
      ∃ l : ℝ, ∀ ε > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (ht : 0 ≤ t), M ≤ t → |f ⟨t, ht⟩ - l| < ε := by
  simp only [ConvAtInftyFun, tendsto_comap_halfLine_iff_forall]

theorem convAtInftyFun_const (c : ℝ) : ConvAtInftyFun (fun _ : HalfLine ↦ c) :=
  ⟨c, tendsto_const_nhds⟩

theorem ConvAtInftyFun.congr {f g : HalfLine → ℝ} (hf : ConvAtInftyFun f) (h : ∀ t, f t = g t) :
    ConvAtInftyFun g :=
  hf.elim fun l hl ↦ ⟨l, hl.congr h⟩

theorem ConvAtInftyFun.add {f g : HalfLine → ℝ} (hf : ConvAtInftyFun f) (hg : ConvAtInftyFun g) :
    ConvAtInftyFun (f + g) :=
  hf.elim fun _ hl ↦ hg.elim fun _ hm ↦ ⟨_, hl.add hm⟩

theorem ConvAtInftyFun.neg {f : HalfLine → ℝ} (hf : ConvAtInftyFun f) : ConvAtInftyFun (-f) :=
  hf.elim fun _ hl ↦ ⟨_, hl.neg⟩

theorem ConvAtInftyFun.sub {f g : HalfLine → ℝ} (hf : ConvAtInftyFun f) (hg : ConvAtInftyFun g) :
    ConvAtInftyFun (f - g) :=
  hf.elim fun _ hl ↦ hg.elim fun _ hm ↦ ⟨_, hl.sub hm⟩

theorem ConvAtInftyFun.smul {f : HalfLine → ℝ} (c : ℝ) (hf : ConvAtInftyFun f) :
    ConvAtInftyFun (c • f) :=
  hf.elim fun _ hl ↦ ⟨_, hl.const_mul c⟩

theorem ConvAtInftyFun.mul {f g : HalfLine → ℝ} (hf : ConvAtInftyFun f) (hg : ConvAtInftyFun g) :
    ConvAtInftyFun (f * g) :=
  hf.elim fun _ hl ↦ hg.elim fun _ hm ↦ ⟨_, hl.mul hm⟩

theorem ConvAtInftyFun.sup {f g : HalfLine → ℝ} (hf : ConvAtInftyFun f) (hg : ConvAtInftyFun g) :
    ConvAtInftyFun (f ⊔ g) :=
  hf.elim fun _ hl ↦ hg.elim fun _ hm ↦ ⟨_, hl.max hm⟩

theorem ConvAtInftyFun.inf {f g : HalfLine → ℝ} (hf : ConvAtInftyFun f) (hg : ConvAtInftyFun g) :
    ConvAtInftyFun (f ⊓ g) :=
  hf.elim fun _ hl ↦ hg.elim fun _ hm ↦ ⟨_, hl.min hm⟩

theorem ConvAtInftyFun.abs {f : HalfLine → ℝ} (hf : ConvAtInftyFun f) : ConvAtInftyFun |f| :=
  hf.elim fun _ hl ↦ ⟨_, hl.abs⟩

/-- Every continuous function on `[0, ∞)` admitting a finite limit at infinity is globally bounded.
-/
theorem bounded_of_continuous_convAtInftyFun {f : HalfLine → ℝ} (hcont : Continuous f)
    (hconv : ConvAtInftyFun f) : ∃ C : ℝ, ∀ t : HalfLine, |f t| ≤ C := by
  obtain ⟨l, hl⟩ := convAtInftyFun_iff_forall.mp hconv
  obtain ⟨M, hM0, hM⟩ := hl 1 zero_lt_one
  let g : Set.Icc (0 : ℝ) M → ℝ := fun x ↦ |f ⟨x.1, x.2.1⟩|
  have hg_cont : Continuous g :=
    (hcont.comp (continuous_subtype_val.subtype_mk (fun x : Set.Icc (0 : ℝ) M ↦ x.2.1))).abs
  have : Nonempty (Set.Icc (0 : ℝ) M) := ⟨⟨0, le_rfl, hM0⟩⟩
  obtain ⟨C₀, hC₀⟩ := (isCompact_range hg_cont).bddAbove
  refine ⟨max C₀ (|l| + 1), fun t ↦ ?_⟩
  by_cases htM : (t : ℝ) ≤ M
  · exact (hC₀ ⟨⟨t.1, t.2, htM⟩, rfl⟩).trans (le_max_left _ _)
  · have hlt := hM t.1 t.2 (not_le.mp htM).le
    have hsub : |f t| ≤ |f t - l| + |l| := by
      simpa only [sub_add_cancel] using abs_add_le (f t - l) l
    exact (hsub.trans (by linarith)).trans (le_max_right _ _)

private lemma convAtInftyFun_of_tendsto_uniform {φ : ℕ → HalfLine → ℝ} {f : HalfLine → ℝ}
    (hφ : ∀ n, ConvAtInftyFun (φ n))
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : HalfLine, |φ n t - f t| < ε) :
    ConvAtInftyFun f := by
  have : (Filter.comap (Subtype.val : HalfLine → ℝ) atTop).NeBot := tendsto_comap_halfLine_neBot
  choose L hL using hφ
  have hL_cauchy : CauchySeq L := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbound : ∀ t : HalfLine, |φ m t - φ n t| ≤ ε / 3 + ε / 3 := fun t ↦
      (abs_sub_le (φ m t) (f t) (φ n t)).trans
        (by rw [abs_sub_comm (f t)]; exact add_le_add (hN m hm t).le (hN n hn t).le)
    have hle : |L m - L n| ≤ ε / 3 + ε / 3 :=
      le_of_tendsto_of_tendsto' ((hL m).sub (hL n)).abs tendsto_const_nhds hbound
    rw [Real.dist_eq]
    linarith
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hL_cauchy
  refine ⟨l, tendsto_comap_halfLine_iff_forall.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hunif (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hl (ε / 3) (by positivity)
  let n := max N₁ N₂
  obtain ⟨M, hM0, hM⟩ := tendsto_comap_halfLine_iff_forall.mp (hL n) (ε / 3) (by positivity)
  refine ⟨M, hM0, fun t ht hMt ↦ ?_⟩
  have h1 : |f ⟨t, ht⟩ - φ n ⟨t, ht⟩| < ε / 3 := by
    rw [abs_sub_comm]
    exact hN₁ n (le_max_left N₁ N₂) ⟨t, ht⟩
  have h2 : |φ n ⟨t, ht⟩ - L n| < ε / 3 := hM t ht hMt
  have h3 : |L n - l| < ε / 3 := by simpa only [Real.dist_eq] using hN₂ n (le_max_right N₁ N₂)
  linarith [abs_sub_le (f ⟨t, ht⟩) (φ n ⟨t, ht⟩) (L n), abs_sub_le (f ⟨t, ht⟩) (L n) l]

/-! ### 2. The Banach Lattice `BConv` (`B_*[0, ∞)`) -/

/-- The subspace `B_*[0, ∞)` of bounded functions on `[0, ∞)` having a finite limit at infinity.
-/
@[expose, nolint defsWithUnderscore] def BConv : Submodule ℝ BoundedHalfLineFun where
  carrier := { f : BoundedHalfLineFun | ConvAtInftyFun f }
  zero_mem' := convAtInftyFun_const 0
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

/-- Membership in `BConv` holds iff the function has a finite limit at infinity. -/
@[simp, grind =] theorem mem_bConv_iff {f : BoundedHalfLineFun} : f ∈ BConv ↔ ConvAtInftyFun f :=
  Iff.rfl

/-- Definitional characterization of `BConv`. -/
theorem bConv_def (f : BoundedHalfLineFun) : f ∈ BConv ↔ ConvAtInftyFun f := Iff.rfl

@[ext]
theorem bConv_ext {f g : BConv} (h : ∀ t : HalfLine, f.1 t = g.1 t) : f = g :=
  Subtype.ext (lp.ext (funext h))

theorem bConv_norm_def (f : BConv) : ‖f‖ = ‖f.1‖ := rfl

theorem bConv_norm_eq_ciSup (f : BConv) : ‖f‖ = ⨆ t : HalfLine, |f.1 t| :=
  boundedHalfLineFun_norm_eq_ciSup f.1

theorem bConv_abs_apply_le_norm (f : BConv) (t : HalfLine) : |f.1 t| ≤ ‖f‖ :=
  boundedHalfLineFun_abs_apply_le_norm f.1 t

theorem bConv_norm_le_iff {f : BConv} {C : ℝ} : ‖f‖ ≤ C ↔ ∀ t : HalfLine, |f.1 t| ≤ C :=
  boundedHalfLineFun_norm_le_iff

@[simp, grind =] theorem bConv_le_iff {f g : BConv} : f ≤ g ↔ ∀ t : HalfLine, f.1 t ≤ g.1 t :=
  Iff.rfl
@[grind =] theorem bConv_nonneg_iff {f : BConv} : 0 ≤ f ↔ ∀ t : HalfLine, 0 ≤ f.1 t := Iff.rfl

instance instIsOrderedAddMonoidBConv : IsOrderedAddMonoid BConv where
  add_le_add_left _ _ h c t := add_le_add_left (h t) (c.1 t)

instance instPosSMulMonoBConv : PosSMulMono ℝ BConv where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg t := smul_le_smul_of_nonneg_left (hfg t) hc

instance instSMulPosMonoBConv : SMulPosMono ℝ BConv where
  smul_le_smul_of_nonneg_right _ hf _ _ hcd t := smul_le_smul_of_nonneg_right hcd (hf t)

@[nolint defsWithUnderscore]
instance instLatticeBConv : Lattice BConv :=
  Subtype.lattice (fun _ _ hf hg ↦ hf.sup hg) (fun _ _ hf hg ↦ hf.inf hg)

@[simp, norm_cast, grind =] theorem coe_sup_bConv (f g : BConv) : (f ⊔ g).1 = f.1 ⊔ g.1 := rfl
@[simp, norm_cast, grind =] theorem coe_inf_bConv (f g : BConv) : (f ⊓ g).1 = f.1 ⊓ g.1 := rfl
@[simp, norm_cast, grind =] theorem coe_abs_bConv (f : BConv) : |f|.1 = |f.1| := rfl
@[simp, norm_cast, grind =] theorem coe_posPart_bConv (f : BConv) : f⁺.1 = f.1⁺ := rfl
@[simp, norm_cast, grind =] theorem coe_negPart_bConv (f : BConv) : f⁻.1 = f.1⁻ := rfl
@[simp, grind =] theorem bConv_sup_apply (f g : BConv) (t : HalfLine) :
    (f ⊔ g).1 t = f.1 t ⊔ g.1 t := rfl
@[simp, grind =] theorem bConv_inf_apply (f g : BConv) (t : HalfLine) :
    (f ⊓ g).1 t = f.1 t ⊓ g.1 t := rfl
@[simp, grind =] theorem bConv_abs_apply (f : BConv) (t : HalfLine) : |f|.1 t = |f.1 t| := rfl

instance instHasSolidNormBConv : HasSolidNorm BConv where
  solid f g h := HasSolidNorm.solid (α := BoundedHalfLineFun) (show |f.1| ≤ |g.1| from h)

instance instHasAMNormBConv : HasAMNorm BConv where
  norm_sup_eq_max x y hx hy := HasAMNorm.norm_sup_eq_max (E := BoundedHalfLineFun)
    (show (0 : BoundedHalfLineFun) ≤ x.1 from hx) (show (0 : BoundedHalfLineFun) ≤ y.1 from hy)

/-- Constant function `ξ ↦ c` in `BConv`. -/
@[expose, nolint defsWithUnderscore] def bConvConst (c : ℝ) : BConv :=
  ⟨constHalfLine c, convAtInftyFun_const c⟩

@[simp, grind =] theorem bConvConst_apply (c : ℝ) (t : HalfLine) : (bConvConst c).1 t = c := rfl

theorem norm_bConvConst (c : ℝ) : ‖bConvConst c‖ = |c| := by
  rw [bConv_norm_def]
  exact norm_constHalfLine c

theorem bConvConst_nonneg_iff {c : ℝ} : 0 ≤ bConvConst c ↔ 0 ≤ c :=
  ⟨fun h ↦ h halfLineZero, fun hc _ ↦ hc⟩

@[nolint defsWithUnderscore]
instance instOneBConv : One BConv := ⟨bConvConst 1⟩

@[simp, grind =] theorem bConv_one_apply (t : HalfLine) : (1 : BConv).1 t = 1 := rfl
@[simp] theorem bConv_one_coe : ((1 : BConv) : BoundedHalfLineFun) = 1 := rfl

theorem bConvConst_eq_smul_one (c : ℝ) : bConvConst c = c • (1 : BConv) := by
  ext t; simp

instance instNormOneClassBConv : NormOneClass BConv where
  norm_one := by
    change ‖bConvConst 1‖ = 1
    rw [norm_bConvConst, abs_one]

theorem bConv_le_norm_smul_one (f : BConv) : f ≤ ‖f‖ • (1 : BConv) := by
  rw [bConv_le_iff]
  exact fun t ↦ by simpa using (abs_le.mp (bConv_abs_apply_le_norm f t)).2

theorem neg_norm_smul_one_le_bConv (f : BConv) : -(‖f‖ • (1 : BConv)) ≤ f := by
  rw [bConv_le_iff]
  intro t
  simpa only [Submodule.coe_neg, Submodule.coe_smul, lp.coeFn_neg, lp.coeFn_smul, Pi.neg_apply,
    Pi.smul_apply, bConv_one_coe, lp.infty_coeFn_one, Pi.one_apply, smul_eq_mul, mul_one] using
    (abs_le.mp (bConv_abs_apply_le_norm f t)).1

theorem abs_bConv_le_norm_smul_one (f : BConv) : |f| ≤ ‖f‖ • (1 : BConv) :=
  sup_le (bConv_le_norm_smul_one f) (neg_le.mp (neg_norm_smul_one_le_bConv f))

/-- Construct an element of `BConv` from a bounded function converging at infinity. -/
@[expose, nolint defsWithUnderscore] def bConvOfAbsLe (f : HalfLine → ℝ) (C : ℝ)
    (hC : ∀ t : HalfLine, |f t| ≤ C) (hconv : ConvAtInftyFun f) : BConv :=
  ⟨boundedHalfLineFunOfAbsLe f C hC, hconv⟩

@[simp, grind =]
theorem bConvOfAbsLe_apply (f : HalfLine → ℝ) (C : ℝ) (hC : ∀ t, |f t| ≤ C)
    (hconv : ConvAtInftyFun f) (t : HalfLine) : (bConvOfAbsLe f C hC hconv).1 t = f t := rfl

theorem norm_bConvOfAbsLe_le (f : HalfLine → ℝ) (C : ℝ) (hC : ∀ t, |f t| ≤ C)
    (hconv : ConvAtInftyFun f) : ‖bConvOfAbsLe f C hC hconv‖ ≤ C :=
  norm_boundedHalfLineFunOfAbsLe_le f C hC

/-- The limit at infinity of a function in `BConv`. -/
@[nolint defsWithUnderscore]
def bConvLim (f : BConv) : ℝ :=
  Filter.limUnder (Filter.comap Subtype.val atTop) (f.1 : HalfLine → ℝ)

theorem tendsto_bConvLim (f : BConv) :
    Tendsto (f.1 : HalfLine → ℝ) (Filter.comap Subtype.val atTop) (𝓝 (bConvLim f)) := by
  have := tendsto_comap_halfLine_neBot
  exact tendsto_nhds_limUnder f.2

theorem tendsto_bConvLim_atTop (f : BConv) :
    Tendsto (f.1 : HalfLine → ℝ) atTop (𝓝 (bConvLim f)) :=
  tendsto_comap_halfLine_iff_atTop.mp (tendsto_bConvLim f)

theorem bConvLim_eq_of_tendsto {f : BConv} {l : ℝ}
    (h : Tendsto (f.1 : HalfLine → ℝ) (Filter.comap Subtype.val atTop) (𝓝 l)) :
    bConvLim f = l := by
  have := tendsto_comap_halfLine_neBot
  exact h.limUnder_eq

@[simp] theorem bConvLim_zero : bConvLim 0 = 0 :=
  bConvLim_eq_of_tendsto (tendsto_const_nhds (x := (0 : ℝ)))
@[simp] theorem bConvLim_one : bConvLim 1 = 1 :=
  bConvLim_eq_of_tendsto (tendsto_const_nhds (x := (1 : ℝ)))
@[simp] theorem bConvLim_const (c : ℝ) : bConvLim (bConvConst c) = c :=
  bConvLim_eq_of_tendsto (tendsto_const_nhds (x := c))
@[simp] theorem bConvLim_add (f g : BConv) : bConvLim (f + g) = bConvLim f + bConvLim g :=
  bConvLim_eq_of_tendsto ((tendsto_bConvLim f).add (tendsto_bConvLim g))
@[simp] theorem bConvLim_neg (f : BConv) : bConvLim (-f) = -bConvLim f :=
  bConvLim_eq_of_tendsto (tendsto_bConvLim f).neg
@[simp] theorem bConvLim_sub (f g : BConv) : bConvLim (f - g) = bConvLim f - bConvLim g :=
  bConvLim_eq_of_tendsto ((tendsto_bConvLim f).sub (tendsto_bConvLim g))
@[simp] theorem bConvLim_smul (c : ℝ) (f : BConv) : bConvLim (c • f) = c * bConvLim f :=
  bConvLim_eq_of_tendsto ((tendsto_bConvLim f).const_mul c)

theorem bConvLim_nonneg {f : BConv} (hf : 0 ≤ f) : 0 ≤ bConvLim f := by
  have := tendsto_comap_halfLine_neBot
  exact ge_of_tendsto (tendsto_bConvLim f) (Eventually.of_forall fun t ↦ hf t)

theorem bConvLim_mono {f g : BConv} (h : f ≤ g) : bConvLim f ≤ bConvLim g := by
  have := tendsto_comap_halfLine_neBot
  exact le_of_tendsto_of_tendsto' (tendsto_bConvLim f) (tendsto_bConvLim g) fun t ↦ h t

theorem abs_bConvLim_le_norm (f : BConv) : |bConvLim f| ≤ ‖f‖ := by
  have := tendsto_comap_halfLine_neBot
  exact le_of_tendsto (tendsto_bConvLim f).abs (Eventually.of_forall (bConv_abs_apply_le_norm f))

/-- The limit functional `f ↦ lim_{ξ → ∞} f(ξ)` on `BConv` as a positive linear map. -/
@[nolint defsWithUnderscore]
def bConvLimPLM : BConv →ₚ[ℝ] ℝ where
  toFun := bConvLim
  map_add' := bConvLim_add
  map_smul' := bConvLim_smul
  monotone' _ _ h := bConvLim_mono h

@[simp, grind =] theorem bConvLimPLM_apply (f : BConv) : bConvLimPLM f = bConvLim f := by rfl

/-- The limit functional `f ↦ lim_{ξ → ∞} f(ξ)` on `BConv` as a continuous linear map of norm `1`.
-/
@[nolint defsWithUnderscore]
def bConvLimCLM : BConv →L[ℝ] ℝ :=
  bConvLimPLM.toLinearMap.mkContinuous 1 fun f ↦ by
    change |bConvLim f| ≤ 1 * ‖f‖
    rw [one_mul]
    exact abs_bConvLim_le_norm f

@[simp, grind =] theorem bConvLimCLM_apply (f : BConv) : bConvLimCLM f = bConvLim f := by rfl

/-- `B_*[0, ∞)` is closed in `B[0, ∞)` with respect to the supremum norm. -/
theorem isClosed_bConv : IsClosed (BConv : Set BoundedHalfLineFun) := by
  refine IsSeqClosed.isClosed fun φ f hφ hlim ↦ ?_
  refine convAtInftyFun_of_tendsto_uniform (fun n ↦ hφ n) fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  exact ⟨N, fun n hn t ↦ (boundedHalfLineFun_abs_apply_le_norm (φ n - f) t).trans_lt
    (by simpa only [dist_eq_norm] using hN n hn)⟩

/-- `B_*[0, ∞)` is a Banach space under the supremum norm. -/
instance instCompleteSpaceBConv : CompleteSpace BConv :=
  isClosed_bConv.isComplete.completeSpace_coe

/-! ### 3. The Banach Lattice `CConv` (`C_*[0, ∞)`) and Isometric Embedding into `BConv` -/

/-- The subspace `C_*[0, ∞)` of bounded continuous functions on `[0, ∞)` having a finite limit
at infinity. -/
@[expose, nolint defsWithUnderscore] def CConv : Submodule ℝ (HalfLine →ᵇ ℝ) where
  carrier := { f : HalfLine →ᵇ ℝ | ConvAtInftyFun f }
  zero_mem' := convAtInftyFun_const 0
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

/-- Membership in `CConv` holds iff the continuous bounded function has a finite limit at
infinity. -/
@[simp, grind =] theorem mem_cConv_iff {f : HalfLine →ᵇ ℝ} : f ∈ CConv ↔ ConvAtInftyFun f :=
  Iff.rfl

/-- Definitional characterization of `CConv`. -/
theorem cConv_def (f : HalfLine →ᵇ ℝ) : f ∈ CConv ↔ ConvAtInftyFun f := Iff.rfl

@[ext]
theorem cConv_ext {f g : CConv} (h : ∀ t : HalfLine, f.1 t = g.1 t) : f = g :=
  Subtype.ext (BoundedContinuousFunction.ext h)

theorem cConv_norm_def (f : CConv) : ‖f‖ = ‖f.1‖ := rfl

theorem cConv_norm_eq_iSup (f : CConv) : ‖f‖ = ⨆ t : HalfLine, |f.1 t| := by
  rw [cConv_norm_def, BoundedContinuousFunction.norm_eq_iSup_norm]
  simp only [Real.norm_eq_abs]

theorem cConv_abs_apply_le_norm (f : CConv) (t : HalfLine) : |f.1 t| ≤ ‖f‖ := by
  rw [cConv_norm_def]
  simpa only [Real.norm_eq_abs] using f.1.norm_coe_le_norm t

theorem cConv_norm_le_iff {f : CConv} {C : ℝ} : ‖f‖ ≤ C ↔ ∀ t : HalfLine, |f.1 t| ≤ C := by
  have : Nonempty HalfLine := ⟨halfLineZero⟩
  simpa only [cConv_norm_def, Real.norm_eq_abs] using
    BoundedContinuousFunction.norm_le_of_nonempty (f := f.1) (M := C)

@[simp, grind =] theorem cConv_le_iff {f g : CConv} : f ≤ g ↔ ∀ t : HalfLine, f.1 t ≤ g.1 t :=
  Iff.rfl
@[grind =] theorem cConv_nonneg_iff {f : CConv} : 0 ≤ f ↔ ∀ t : HalfLine, 0 ≤ f.1 t := Iff.rfl

instance instIsOrderedAddMonoidCConv : IsOrderedAddMonoid CConv where
  add_le_add_left _ _ h c t := add_le_add_left (h t) (c.1 t)

instance instPosSMulMonoCConv : PosSMulMono ℝ CConv where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg t := smul_le_smul_of_nonneg_left (hfg t) hc

instance instSMulPosMonoCConv : SMulPosMono ℝ CConv where
  smul_le_smul_of_nonneg_right _ hf _ _ hcd t := smul_le_smul_of_nonneg_right hcd (hf t)

@[nolint defsWithUnderscore]
instance instLatticeCConv : Lattice CConv :=
  Subtype.lattice (fun _ _ hf hg ↦ hf.sup hg) (fun _ _ hf hg ↦ hf.inf hg)

@[simp, norm_cast, grind =] theorem coe_sup_cConv (f g : CConv) : (f ⊔ g).1 = f.1 ⊔ g.1 := rfl
@[simp, norm_cast, grind =] theorem coe_inf_cConv (f g : CConv) : (f ⊓ g).1 = f.1 ⊓ g.1 := rfl
@[simp, norm_cast, grind =] theorem coe_abs_cConv (f : CConv) : |f|.1 = |f.1| := rfl
@[simp, grind =] theorem cConv_sup_apply (f g : CConv) (t : HalfLine) :
    (f ⊔ g).1 t = f.1 t ⊔ g.1 t := rfl
@[simp, grind =] theorem cConv_inf_apply (f g : CConv) (t : HalfLine) :
    (f ⊓ g).1 t = f.1 t ⊓ g.1 t := rfl
@[simp, grind =] theorem cConv_abs_apply (f : CConv) (t : HalfLine) : |f|.1 t = |f.1 t| := rfl

instance instHasSolidNormCConv : HasSolidNorm CConv where
  solid f g h := HasSolidNorm.solid (α := HalfLine →ᵇ ℝ) (show |f.1| ≤ |g.1| from h)

instance instHasAMNormCConv : HasAMNorm CConv where
  norm_sup_eq_max x y hx hy := by
    refine le_antisymm ?_ (max_le (norm_le_norm_of_nonneg_of_le hx le_sup_left)
      (norm_le_norm_of_nonneg_of_le hy le_sup_right))
    rw [cConv_norm_le_iff]
    intro t
    rw [cConv_sup_apply, abs_of_nonneg (le_max_of_le_left (show 0 ≤ x.1 t from hx t))]
    exact sup_le ((le_abs_self _).trans (cConv_abs_apply_le_norm x t) |>.trans (le_max_left _ _))
      ((le_abs_self _).trans (cConv_abs_apply_le_norm y t) |>.trans (le_max_right _ _))

/-- `C_*[0, ∞)` is closed in `C_b([0, ∞), ℝ)` with respect to the supremum norm. -/
theorem isClosed_cConv : IsClosed (CConv : Set (HalfLine →ᵇ ℝ)) := by
  refine IsSeqClosed.isClosed fun φ f hφ hlim ↦ ?_
  refine convAtInftyFun_of_tendsto_uniform (fun n ↦ hφ n) fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N, fun n hn t ↦ ?_⟩
  have hcoe : |(φ n - f) t| ≤ ‖φ n - f‖ := by
    simpa only [Real.norm_eq_abs] using (φ n - f).norm_coe_le_norm t
  exact hcoe.trans_lt (by simpa only [dist_eq_norm] using hN n hn)

/-- `C_*[0, ∞)` is a Banach space under the supremum norm. -/
instance instCompleteSpaceCConv : CompleteSpace CConv :=
  isClosed_cConv.isComplete.completeSpace_coe

/-- Constant function `ξ ↦ c` in `CConv`. -/
@[expose, nolint defsWithUnderscore]
def cConvConst (c : ℝ) : CConv :=
  ⟨BoundedContinuousFunction.const HalfLine c, convAtInftyFun_const c⟩

@[simp, grind =] theorem cConvConst_apply (c : ℝ) (t : HalfLine) : (cConvConst c).1 t = c := rfl

theorem norm_cConvConst (c : ℝ) : ‖cConvConst c‖ = |c| := by
  have : Nonempty HalfLine := ⟨halfLineZero⟩
  rw [cConv_norm_def]
  change ‖BoundedContinuousFunction.const HalfLine c‖ = |c|
  rw [BoundedContinuousFunction.norm_const_eq, Real.norm_eq_abs]

theorem cConvConst_nonneg_iff {c : ℝ} : 0 ≤ cConvConst c ↔ 0 ≤ c :=
  ⟨fun h ↦ h halfLineZero, fun hc _ ↦ hc⟩

@[nolint defsWithUnderscore]
instance instOneCConv : One CConv := ⟨cConvConst 1⟩

@[simp, grind =] theorem cConv_one_apply (t : HalfLine) : (1 : CConv).1 t = 1 := rfl

theorem cConvConst_eq_smul_one (c : ℝ) : cConvConst c = c • (1 : CConv) := by
  ext t; simp

instance instNormOneClassCConv : NormOneClass CConv where
  norm_one := by
    change ‖cConvConst 1‖ = 1
    rw [norm_cConvConst, abs_one]

theorem cConv_le_norm_smul_one (f : CConv) : f ≤ ‖f‖ • (1 : CConv) := by
  rw [cConv_le_iff]
  exact fun t ↦ by simpa using (abs_le.mp (cConv_abs_apply_le_norm f t)).2

theorem neg_norm_smul_one_le_cConv (f : CConv) : -(‖f‖ • (1 : CConv)) ≤ f := by
  rw [cConv_le_iff]
  intro t
  simpa only [Submodule.coe_neg, Submodule.coe_smul, FunLike.coe_neg, FunLike.coe_smul,
    Pi.neg_apply, Pi.smul_apply, cConv_one_apply, smul_eq_mul, mul_one] using
    (abs_le.mp (cConv_abs_apply_le_norm f t)).1

theorem abs_cConv_le_norm_smul_one (f : CConv) : |f| ≤ ‖f‖ • (1 : CConv) :=
  sup_le (cConv_le_norm_smul_one f) (neg_le.mp (neg_norm_smul_one_le_cConv f))

/-- Construct an element of `CConv` from any continuous function `g : HalfLine → ℝ` admitting a
finite limit at infinity. -/
@[nolint defsWithUnderscore]
def cConvOfContinuousTendsto (g : HalfLine → ℝ) (hcont : Continuous g)
    (hconv : ConvAtInftyFun g) : CConv :=
  let hb := bounded_of_continuous_convAtInftyFun hcont hconv
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup g hcont hb.choose
    (fun t ↦ (Real.norm_eq_abs _).trans_le (hb.choose_spec t)), hconv⟩

@[simp, grind =]
theorem cConvOfContinuousTendsto_apply (g : HalfLine → ℝ) (hcont : Continuous g)
    (hconv : ConvAtInftyFun g) (t : HalfLine) :
    (cConvOfContinuousTendsto g hcont hconv).1 t = g t := by rfl

/-- The canonical positive linear isometric embedding `C_*[0, ∞) →ₚ[ℝ] B_*[0, ∞)`. -/
@[expose, nolint defsWithUnderscore]
def cConvToBConv : CConv →ₚ[ℝ] BConv where
  toFun f := bConvOfAbsLe (fun t ↦ f.1 t) ‖f‖ (cConv_abs_apply_le_norm f) f.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  monotone' _ _ h := h

@[simp, grind =] theorem cConvToBConv_apply (f : CConv) (t : HalfLine) :
    (cConvToBConv f).1 t = f.1 t := rfl

@[grind =]
theorem norm_cConvToBConv (f : CConv) : ‖cConvToBConv f‖ = ‖f‖ := by
  rw [bConv_norm_eq_ciSup, cConv_norm_eq_iSup]
  rfl

theorem isometry_cConvToBConv : Isometry cConvToBConv :=
  AddMonoidHomClass.isometry_of_norm cConvToBConv norm_cConvToBConv

theorem cConvToBConv_injective : Function.Injective cConvToBConv :=
  isometry_cConvToBConv.injective

@[simp] theorem cConvToBConv_one : cConvToBConv 1 = 1 := by ext t; rfl
@[simp] theorem cConvToBConv_const (c : ℝ) : cConvToBConv (cConvConst c) = bConvConst c := by
  ext t; rfl

/-- The limit at infinity of a function in `CConv`. -/
@[nolint defsWithUnderscore]
def cConvLim (f : CConv) : ℝ := bConvLim (cConvToBConv f)

theorem tendsto_cConvLim (f : CConv) :
    Tendsto (f.1 : HalfLine → ℝ) (Filter.comap Subtype.val atTop) (𝓝 (cConvLim f)) :=
  tendsto_bConvLim (cConvToBConv f)

theorem tendsto_cConvLim_atTop (f : CConv) :
    Tendsto (f.1 : HalfLine → ℝ) atTop (𝓝 (cConvLim f)) :=
  tendsto_bConvLim_atTop (cConvToBConv f)

theorem cConvLim_eq_of_tendsto {f : CConv} {l : ℝ}
    (h : Tendsto (f.1 : HalfLine → ℝ) (Filter.comap Subtype.val atTop) (𝓝 l)) :
    cConvLim f = l :=
  bConvLim_eq_of_tendsto (f := cConvToBConv f) h

@[simp] theorem bConvLim_cConvToBConv (f : CConv) : bConvLim (cConvToBConv f) = cConvLim f :=
  by rfl
@[simp] theorem cConvLim_zero : cConvLim 0 = 0 := by rw [cConvLim, map_zero, bConvLim_zero]
@[simp] theorem cConvLim_one : cConvLim 1 = 1 := by
  rw [cConvLim, cConvToBConv_one, bConvLim_one]
@[simp] theorem cConvLim_const (c : ℝ) : cConvLim (cConvConst c) = c := by
  rw [cConvLim, cConvToBConv_const, bConvLim_const]
@[simp] theorem cConvLim_add (f g : CConv) : cConvLim (f + g) = cConvLim f + cConvLim g := by
  rw [cConvLim, map_add, bConvLim_add]; rfl
@[simp] theorem cConvLim_neg (f : CConv) : cConvLim (-f) = -cConvLim f := by
  rw [cConvLim, map_neg, bConvLim_neg]; rfl
@[simp] theorem cConvLim_sub (f g : CConv) : cConvLim (f - g) = cConvLim f - cConvLim g := by
  rw [cConvLim, map_sub, bConvLim_sub]; rfl
@[simp] theorem cConvLim_smul (c : ℝ) (f : CConv) : cConvLim (c • f) = c * cConvLim f := by
  rw [cConvLim, map_smul, bConvLim_smul]; rfl
theorem cConvLim_nonneg {f : CConv} (hf : 0 ≤ f) : 0 ≤ cConvLim f :=
  bConvLim_nonneg (OrderHomClass.mono cConvToBConv hf)
theorem cConvLim_mono {f g : CConv} (h : f ≤ g) : cConvLim f ≤ cConvLim g :=
  bConvLim_mono (OrderHomClass.mono cConvToBConv h)
theorem abs_cConvLim_le_norm (f : CConv) : |cConvLim f| ≤ ‖f‖ :=
  (abs_bConvLim_le_norm (cConvToBConv f)).trans_eq (norm_cConvToBConv f)

/-- The canonical inclusion `C_*[0, ∞) →L[ℝ] B_*[0, ∞)` as a continuous linear map. -/
@[nolint defsWithUnderscore]
def cConvToBConvCLM : CConv →L[ℝ] BConv :=
  cConvToBConv.toLinearMap.mkContinuous 1 fun f ↦ by
    change ‖cConvToBConv f‖ ≤ 1 * ‖f‖
    rw [norm_cConvToBConv, one_mul]

@[simp, grind =] theorem cConvToBConvCLM_apply (f : CConv) : cConvToBConvCLM f = cConvToBConv f :=
  by rfl

/-- Any positive linear operator `T : CConv →ₚ[ℝ] BConv` satisfies the pointwise modulus bound
`|T f| ≤ ‖f‖ • T 1`. -/
theorem positiveLinearMap_abs_apply_le_smul_one (T : CConv →ₚ[ℝ] BConv) (f : CConv) :
    |T f| ≤ ‖f‖ • T 1 := by
  refine sup_le ?_ (neg_le.mp ?_)
  · simpa only [map_smul] using OrderHomClass.mono T (cConv_le_norm_smul_one f)
  · simpa only [map_neg, map_smul] using OrderHomClass.mono T (neg_norm_smul_one_le_cConv f)

/-- Any positive linear operator `T : CConv →ₚ[ℝ] BConv` is bounded with `‖T f‖ ≤ ‖T 1‖ * ‖f‖`. -/
theorem positiveLinearMap_norm_apply_le (T : CConv →ₚ[ℝ] BConv) (f : CConv) :
    ‖T f‖ ≤ ‖T 1‖ * ‖f‖ := by
  have h1 : ‖|T f|‖ ≤ ‖‖f‖ • T 1‖ :=
    norm_le_norm_of_nonneg_of_le (abs_nonneg (T f))
      (positiveLinearMap_abs_apply_le_smul_one T f)
  rw [norm_abs_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg f), mul_comm] at h1
  exact h1

/-! ### 4. Exponential Test Functions `φ_ν(t) = e^{-ν t}` and the Quadratic Function -/

private lemma expTestFun_bounded (ν : ℕ) (t : HalfLine) :
    ‖Real.exp (-((ν : ℝ) * (t : ℝ)))‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg ν) t.2)

private lemma expTestFun_convAtInfty (ν : ℕ) :
    ConvAtInftyFun (fun t : HalfLine ↦ Real.exp (-((ν : ℝ) * (t : ℝ)))) := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simpa using convAtInftyFun_const 1
  · refine ⟨0, tendsto_comap_halfLine_iff_atTop.mpr ?_⟩
    have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hν)
    have ht : Tendsto (fun t : HalfLine ↦ (t : ℝ)) atTop atTop :=
      Filter.tendsto_Ici_atTop.mp tendsto_id
    exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (ht.const_mul_atTop hν_pos))

/-- The exponential test function `φ_ν(t) = e^{-ν t}` in `C_*[0, ∞)` for `ν : ℕ`. -/
@[nolint defsWithUnderscore]
def expTestFun (ν : ℕ) : CConv :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : HalfLine ↦ Real.exp (-((ν : ℝ) * (t : ℝ))))
    (Real.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).neg))
    1
    (expTestFun_bounded ν),
   expTestFun_convAtInfty ν⟩

@[simp, grind =]
theorem expTestFun_apply (ν : ℕ) (t : HalfLine) :
    (expTestFun ν).1 t = Real.exp (-((ν : ℝ) * (t : ℝ))) := by rfl

theorem expTestFun_pos (ν : ℕ) (t : HalfLine) : 0 < (expTestFun ν).1 t := by
  rw [expTestFun_apply]
  exact Real.exp_pos _

theorem expTestFun_nonneg (ν : ℕ) : 0 ≤ expTestFun ν := by
  rw [cConv_nonneg_iff]
  exact fun t ↦ (expTestFun_pos ν t).le

theorem expTestFun_le_one (ν : ℕ) : expTestFun ν ≤ 1 := by
  rw [cConv_le_iff]
  intro t
  rw [cConv_one_apply, expTestFun_apply, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg ν) t.2)

theorem norm_expTestFun (ν : ℕ) : ‖expTestFun ν‖ = 1 := by
  refine le_antisymm (cConv_norm_le_iff.mpr fun t ↦ ?_) ?_
  · rw [expTestFun_apply]
    simpa only [Real.norm_eq_abs] using expTestFun_bounded ν t
  · simpa only [expTestFun_apply, halfLineZero_val, mul_zero, neg_zero, Real.exp_zero,
      abs_one] using cConv_abs_apply_le_norm (expTestFun ν) halfLineZero

@[simp] theorem expTestFun_zero : expTestFun 0 = 1 := by ext t; simp

theorem expTestFun_one_apply (t : HalfLine) : (expTestFun 1).1 t = Real.exp (-(t : ℝ)) := by simp
theorem expTestFun_two_apply (t : HalfLine) : (expTestFun 2).1 t = Real.exp (-(2 * (t : ℝ))) := by
  simp
theorem expTestFun_two_eq_sq_apply (t : HalfLine) :
    (expTestFun 2).1 t = ((expTestFun 1).1 t) ^ 2 := by
  simp [← Real.exp_nat_mul]

theorem cConvLim_expTestFun_zero : cConvLim (expTestFun 0) = 1 := by simp

theorem cConvLim_expTestFun_of_pos {ν : ℕ} (hν : 0 < ν) : cConvLim (expTestFun ν) = 0 := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have ht : Tendsto (fun t : HalfLine ↦ (t : ℝ)) atTop atTop :=
    Filter.tendsto_Ici_atTop.mp tendsto_id
  exact cConvLim_eq_of_tendsto (tendsto_comap_halfLine_iff_atTop.mpr
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp (ht.const_mul_atTop hν_pos))))

/-- The exponential test function `φ_ν(t) = e^{-ν t}` viewed in `B_*[0, ∞)`. -/
@[nolint defsWithUnderscore]
def expTestFunB (ν : ℕ) : BConv := cConvToBConv (expTestFun ν)

@[simp, grind =]
theorem expTestFunB_apply (ν : ℕ) (t : HalfLine) :
    (expTestFunB ν).1 t = Real.exp (-((ν : ℝ) * (t : ℝ))) := by
  rw [expTestFunB, cConvToBConv_apply, expTestFun_apply]

@[simp] theorem expTestFunB_zero : expTestFunB 0 = 1 := by simp [expTestFunB]
theorem norm_expTestFunB (ν : ℕ) : ‖expTestFunB ν‖ = 1 := by
  rw [expTestFunB, norm_cConvToBConv, norm_expTestFun]

theorem expTestFunB_nonneg (ν : ℕ) : 0 ≤ expTestFunB ν := by
  rw [bConv_nonneg_iff]
  intro t
  rw [expTestFunB_apply]
  exact (Real.exp_pos _).le

/-- The Korovkin quadratic test function `t ↦ (e^{-t} - e^{-ξ})^2` in `C_*[0, ∞)`. -/
@[nolint defsWithUnderscore]
def korovkinQuadFun (ξ : HalfLine) : CConv :=
  expTestFun 2 - (2 * Real.exp (-(ξ : ℝ))) • expTestFun 1 +
    (Real.exp (-(2 * (ξ : ℝ)))) • expTestFun 0

@[simp, grind =]
theorem korovkinQuadFun_apply (ξ t : HalfLine) :
    (korovkinQuadFun ξ).1 t = (Real.exp (-(t : ℝ)) - Real.exp (-(ξ : ℝ))) ^ 2 := by
  change (expTestFun 2).1 t - (2 * Real.exp (-(ξ : ℝ))) * (expTestFun 1).1 t +
    (Real.exp (-(2 * (ξ : ℝ)))) * (expTestFun 0).1 t = _
  rw [expTestFun_two_eq_sq_apply, expTestFun_one_apply, expTestFun_zero, cConv_one_apply, mul_one]
  have h2 : Real.exp (-(2 * (ξ : ℝ))) = (Real.exp (-(ξ : ℝ))) ^ 2 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [h2]
  ring

theorem korovkinQuadFun_nonneg (ξ : HalfLine) : 0 ≤ korovkinQuadFun ξ := by
  rw [cConv_nonneg_iff]
  intro t
  rw [korovkinQuadFun_apply]
  exact sq_nonneg _

theorem korovkinQuadFun_self (ξ : HalfLine) : (korovkinQuadFun ξ).1 ξ = 0 := by simp

/-! ### 5. Compactification on `[0, 1]` and Uniform Continuity in `e^{-t}` -/

private def extendUnitFun (f : CConv) (u : Set.Icc (0 : ℝ) 1) : ℝ :=
  if (u : ℝ) = 0 then cConvLim f else f.1 ⟨max 0 (-Real.log (u : ℝ)), le_max_left 0 _⟩

private lemma continuous_extendUnitFun (f : CConv) : Continuous (extendUnitFun f) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  by_cases hu₀ : (u₀ : ℝ) = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨M, hM0, hM⟩ := tendsto_comap_halfLine_iff_forall.mp (tendsto_cConvLim f) ε hε
    refine ⟨Real.exp (-M), Real.exp_pos (-M), fun u hu ↦ ?_⟩
    have hu_lt : (u : ℝ) < Real.exp (-M) := by
      simpa only [Subtype.dist_eq, hu₀, Real.dist_eq, sub_zero, abs_of_nonneg u.2.1] using hu
    dsimp only [extendUnitFun]
    split_ifs with hu_zero
    · simpa only [Real.dist_eq, sub_self, abs_zero] using hε
    · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu_zero)
      have hneg_log : M < -Real.log (u : ℝ) := by
        linarith [(Real.log_lt_iff_lt_exp hu_pos).mpr hu_lt]
      have hnonneg : 0 ≤ -Real.log (u : ℝ) := hM0.trans hneg_log.le
      simpa only [Real.dist_eq, max_eq_right hnonneg] using
        hM (-Real.log (u : ℝ)) hnonneg hneg_log.le
  · have hopen : IsOpen {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≠ 0} :=
      isOpen_ne.preimage continuous_subtype_val
    have hg_cont : ContinuousAt
        (fun u : Set.Icc (0 : ℝ) 1 ↦ f.1 ⟨max 0 (-Real.log (u : ℝ)), le_max_left 0 _⟩) u₀ := by
      have hlog_at : ContinuousAt (fun u : Set.Icc (0 : ℝ) 1 ↦ Real.log (u : ℝ)) u₀ :=
        (Real.continuousAt_log hu₀).comp continuous_subtype_val.continuousAt
      exact f.1.continuous.continuousAt.comp
        (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_const.max hlog_at.neg))
    refine hg_cont.congr ?_
    filter_upwards [hopen.mem_nhds hu₀] with u hu
    simp only [extendUnitFun]
    split_ifs with hu0
    · exact absurd hu0 hu
    · rfl

/-- Continuous extension of `f : CConv` to the compact unit interval `[0, 1]` via `u = e^{-t}`,
sending `0` to `cConvLim f` and `u ∈ (0, 1]` to `f(-log u)`. -/
@[nolint defsWithUnderscore]
def extendToUnitInterval (f : CConv) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun := extendUnitFun f
  continuous_toFun := continuous_extendUnitFun f

@[simp, grind =]
theorem extendToUnitInterval_zero (f : CConv) :
    extendToUnitInterval f 0 = cConvLim f := by
  change extendUnitFun f ⟨0, le_rfl, zero_le_one⟩ = cConvLim f
  simp [extendUnitFun]

theorem extendToUnitInterval_of_pos (f : CConv) {u : Set.Icc (0 : ℝ) 1} (hu : 0 < (u : ℝ)) :
    extendToUnitInterval f u =
      f.1 ⟨-Real.log (u : ℝ), neg_nonneg.mpr (Real.log_nonpos u.2.1 u.2.2)⟩ := by
  change extendUnitFun f u = _
  dsimp only [extendUnitFun]
  split_ifs with hu0
  · exact absurd hu0 hu.ne'
  · congr 1; ext; exact max_eq_right (neg_nonneg.mpr (Real.log_nonpos u.2.1 u.2.2))

@[simp, grind =]
theorem extendToUnitInterval_exp (f : CConv) (t : HalfLine) :
    extendToUnitInterval f
      ⟨Real.exp (-(t : ℝ)), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2)⟩ =
      f.1 t := by
  rw [extendToUnitInterval_of_pos f (Real.exp_pos _)]
  congr 1; ext; simp

@[simp, grind =]
theorem extendToUnitInterval_one (f : CConv) :
    extendToUnitInterval f 1 = f.1 halfLineZero := by
  change extendToUnitInterval f ⟨1, zero_le_one, le_rfl⟩ = f.1 halfLineZero
  simpa only [halfLineZero_val, mul_zero, neg_zero, Real.exp_zero] using
    extendToUnitInterval_exp f halfLineZero

theorem abs_extendToUnitInterval_le_norm (f : CConv) (u : Set.Icc (0 : ℝ) 1) :
    |extendToUnitInterval f u| ≤ ‖f‖ := by
  by_cases hu : (u : ℝ) = 0
  · have hu0 : u = 0 := Subtype.ext hu
    rw [hu0, extendToUnitInterval_zero]
    exact abs_cConvLim_le_norm f
  · rw [extendToUnitInterval_of_pos f (lt_of_le_of_ne u.2.1 (Ne.symm hu))]
    exact cConv_abs_apply_le_norm f _

/-- Every function in `C_*[0, ∞)` is uniformly continuous with respect to the metric induced by
`t ↦ e^{-t}`. -/
theorem uniformContinuous_exp_cConv (f : CConv) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s t : HalfLine,
      |Real.exp (-(t : ℝ)) - Real.exp (-(s : ℝ))| < η → |f.1 t - f.1 s| < ε := by
  have hunif : UniformContinuous (extendToUnitInterval f) :=
    CompactSpace.uniformContinuous_of_continuous (extendToUnitInterval f).continuous
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  refine ⟨η, hη, fun s t hst ↦ ?_⟩
  let u : Set.Icc (0 : ℝ) 1 :=
    ⟨Real.exp (-(t : ℝ)), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2)⟩
  let v : Set.Icc (0 : ℝ) 1 :=
    ⟨Real.exp (-(s : ℝ)), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.2)⟩
  have huv : dist u v < η := by simpa only [Subtype.dist_eq, Real.dist_eq] using hst
  simpa only [Real.dist_eq, u, v, extendToUnitInterval_exp] using h huv

/-- Pointwise quadratic Korovkin oscillation bound: for every `f ∈ C_*[0, ∞)` and `ε > 0`, there
exists `η > 0` such that `|f(t) - f(ξ)| ≤ ε + (2 ‖f‖ / η^2) (e^{-t} - e^{-ξ})^2` for all
`t, ξ ≥ 0`. -/
theorem abs_sub_le_add_mul_exp_sub_sq (f : CConv) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s t : HalfLine,
      |f.1 t - f.1 s| ≤
        ε + (2 * ‖f‖ / η ^ 2) * (Real.exp (-(t : ℝ)) - Real.exp (-(s : ℝ))) ^ 2 := by
  obtain ⟨η, hη, hunif⟩ := uniformContinuous_exp_cConv f hε
  refine ⟨η, hη, fun s t ↦ ?_⟩
  by_cases hlt : |Real.exp (-(t : ℝ)) - Real.exp (-(s : ℝ))| < η
  · have hnonneg :
        0 ≤ (2 * ‖f‖ / η ^ 2) * (Real.exp (-(t : ℝ)) - Real.exp (-(s : ℝ))) ^ 2 := by positivity
    linarith [hunif s t hlt]
  · have hsq : η ^ 2 ≤ (Real.exp (-(t : ℝ)) - Real.exp (-(s : ℝ))) ^ 2 := by
      simpa only [sq_abs] using sq_le_sq' (by linarith [le_of_not_gt hlt]) (le_of_not_gt hlt)
    have hdiv : 1 ≤ (Real.exp (-(t : ℝ)) - Real.exp (-(s : ℝ))) ^ 2 / η ^ 2 :=
      (one_le_div (sq_pos_of_pos hη)).mpr hsq
    have hdiff : |f.1 t - f.1 s| ≤ 2 * ‖f‖ :=
      (abs_sub _ _).trans (by linarith [cConv_abs_apply_le_norm f t, cConv_abs_apply_le_norm f s])
    have hmul :
        2 * ‖f‖ ≤ (2 * ‖f‖ / η ^ 2) * (Real.exp (-(t : ℝ)) - Real.exp (-(s : ℝ))) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * ‖f‖)
      linarith [show (2 * ‖f‖) * ((Real.exp (-(t : ℝ)) - Real.exp (-(s : ℝ))) ^ 2 / η ^ 2) =
        (2 * ‖f‖ / η ^ 2) * (Real.exp (-(t : ℝ)) - Real.exp (-(s : ℝ))) ^ 2 by ring]
    linarith

/-- Order-lattice form of the quadratic Korovkin oscillation bound in `C_*[0, ∞)`. -/
theorem abs_sub_smul_one_le_korovkinQuadFun (f : CConv) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ ξ : HalfLine,
      |f - (f.1 ξ) • (1 : CConv)| ≤ ε • (1 : CConv) + (2 * ‖f‖ / η ^ 2) • korovkinQuadFun ξ := by
  obtain ⟨η, hη, hbound⟩ := abs_sub_le_add_mul_exp_sub_sq f hε
  refine ⟨η, hη, fun ξ ↦ ?_⟩
  rw [cConv_le_iff]
  intro t
  simpa only [cConv_abs_apply, Submodule.coe_sub, Submodule.coe_smul, FunLike.coe_sub,
    FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, cConv_one_apply, smul_eq_mul, mul_one,
    Submodule.coe_add, FunLike.coe_add, Pi.add_apply, korovkinQuadFun_apply] using hbound ξ t

end Papers.arxiv_2510_12568

end
