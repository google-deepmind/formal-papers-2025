module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Fischer, Jobst Ziebell, "Tikhonov
   Well-Posedness and Differentiability on Asymmetrically Normed Spaces", arXiv:2504.00675 (v2),
   https://arxiv.org/abs/2504.00675v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00675.Preliminaries
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Data.EReal.Operations

/-!
# Section 3: The Fréchet Case

Formalizes Section 3 (`thm:FrechetCase` and `rem:WhyNotLeftDiffability`) of Jan Fischer and
Jobst Ziebell, *Tikhonov Well-Posedness and Differentiability on Asymmetrically Normed Spaces*,
`arXiv:2504.00675v2`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_00675.FrechetCondI`: condition `(i)` of Theorem `thm:FrechetCase`
  (lower semicontinuity of $f$ at $x$, right Fréchet differentiability of $f^*$ at $\phi$ with
  derivative $\mathrm{ev}_x$, and existence of a minimizing sequence for $g = f - \phi$
  converging to $x$ in $(X, p)$).
- `Papers.arxiv_2504_00675.FrechetCondII`: condition `(ii)` of Theorem `thm:FrechetCase`
  ($x$ minimizes $g = f - \phi$ and every minimizing sequence converges to $x$ in $\bar{X}$).
- `Papers.arxiv_2504_00675.FrechetCondIII`: condition `(iii)` of Theorem `thm:FrechetCase`
  ($f(x) \in \mathbb{R}$ and $f^{**}(x) = f(x)$).
- `Papers.arxiv_2504_00675.frechetCase_one_imp_two`,
  `Papers.arxiv_2504_00675.frechetCase_two_imp_three`,
  `Papers.arxiv_2504_00675.frechetCase_two_imp_one`,
  `Papers.arxiv_2504_00675.frechetCase`: full proof of Theorem `thm:FrechetCase`.
- `Papers.arxiv_2504_00675.frechetCase_symmetric_of_lsc_deriv` and
  `Papers.arxiv_2504_00675.tendsto_symmNorm_of_tendsto_norm_and_conj`: formalization of
  Remark `rem:WhyNotLeftDiffability`.

## Source correspondence

Corresponds to Section 3 (`document.tex:292-598`) of `arXiv:2504.00675v2`:

- `\label{thm:FrechetCase}` (`document.tex:296-316`, proof `document.tex:328-597`):
  `Papers.arxiv_2504_00675.FrechetCondI`, `Papers.arxiv_2504_00675.FrechetCondII`,
  `Papers.arxiv_2504_00675.FrechetCondIII`,
  `Papers.arxiv_2504_00675.frechetCase_one_imp_two`,
  `Papers.arxiv_2504_00675.frechetCase_two_imp_three`,
  `Papers.arxiv_2504_00675.frechetCase_two_imp_one`,
  `Papers.arxiv_2504_00675.frechetCase`.
- `\label{rem:WhyNotLeftDiffability}` (`document.tex:318-324`):
  `Papers.arxiv_2504_00675.frechetCase_symmetric_of_lsc_deriv`,
  `Papers.arxiv_2504_00675.tendsto_symmNorm_of_tendsto_norm_and_conj`.
-/

public section

noncomputable section

open Filter Metric PaperLib.Metric Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_00675

section Definitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Condition `(i)` of Theorem `thm:FrechetCase`: $f$ is lower semicontinuous at $x$ with
respect to $\tau_p$, $f^*$ is right Fréchet differentiable at $\phi$ with derivative
$\mathrm{ev}_x$, and there exists a minimizing sequence $(y_n)$ for $g = f - \phi$ converging to
$x$ in $(X, p)$. -/
def FrechetCondI (p : AsymmetricNorm E) (f : E → EReal) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) : Prop :=
  @LowerSemicontinuousAt E EReal p.toTopologicalSpace _ f x ∧
    HasRightFrechetDerivAt p.conj.dualConeNorm (fenchelConj p f) φ
      (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x) ∧
    ∃ y : ℕ → E,
      Filter.Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) Filter.atTop
        (nhds (⨅ z : E, (f z - (φ z : EReal)))) ∧
      Filter.Tendsto (fun n ↦ p (y n - x)) Filter.atTop (nhds 0)

lemma frechetCondI_def (p : AsymmetricNorm E) (f : E → EReal) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) :
    FrechetCondI p f x φ =
      (@LowerSemicontinuousAt E EReal p.toTopologicalSpace _ f x ∧
        HasRightFrechetDerivAt p.conj.dualConeNorm (fenchelConj p f) φ
          (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x) ∧
        ∃ y : ℕ → E,
          Filter.Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) Filter.atTop
            (nhds (⨅ z : E, (f z - (φ z : EReal)))) ∧
          Filter.Tendsto (fun n ↦ p (y n - x)) Filter.atTop (nhds 0)) := by
  rfl

lemma frechetCondI_iff {p : AsymmetricNorm E} {f : E → EReal} {x : E}
    {φ : AsymmetricNorm.DualCone p.conj} :
    FrechetCondI p f x φ ↔
      @LowerSemicontinuousAt E EReal p.toTopologicalSpace _ f x ∧
        HasRightFrechetDerivAt p.conj.dualConeNorm (fenchelConj p f) φ
          (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x) ∧
        ∃ y : ℕ → E,
          Filter.Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) Filter.atTop
            (nhds (⨅ z : E, (f z - (φ z : EReal)))) ∧
          Filter.Tendsto (fun n ↦ p (y n - x)) Filter.atTop (nhds 0) := Iff.rfl

/-- Condition `(ii)` of Theorem `thm:FrechetCase`: $x$ minimizes $g = f - \phi$, and every
minimizing sequence $(y_n)$ of $g$ converges to $x$ in the conjugate space $\bar{X}$
($\bar{p}(y_n - x) = p(x - y_n) \to 0$). -/
def FrechetCondII (p : AsymmetricNorm E) (f : E → EReal) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) : Prop :=
  (f x - (φ x : EReal) = ⨅ z : E, (f z - (φ z : EReal))) ∧
    ∀ y : ℕ → E,
      Filter.Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) Filter.atTop
        (nhds (f x - (φ x : EReal))) →
      Filter.Tendsto (fun n ↦ p.conj (y n - x)) Filter.atTop (nhds 0)

lemma frechetCondII_def (p : AsymmetricNorm E) (f : E → EReal) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) :
    FrechetCondII p f x φ =
      ((f x - (φ x : EReal) = ⨅ z : E, (f z - (φ z : EReal))) ∧
        ∀ y : ℕ → E,
          Filter.Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) Filter.atTop
            (nhds (f x - (φ x : EReal))) →
          Filter.Tendsto (fun n ↦ p.conj (y n - x)) Filter.atTop (nhds 0)) := by
  rfl

lemma frechetCondII_iff {p : AsymmetricNorm E} {f : E → EReal} {x : E}
    {φ : AsymmetricNorm.DualCone p.conj} :
    FrechetCondII p f x φ ↔
      (f x - (φ x : EReal) = ⨅ z : E, (f z - (φ z : EReal))) ∧
        ∀ y : ℕ → E,
          Filter.Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) Filter.atTop
            (nhds (f x - (φ x : EReal))) →
          Filter.Tendsto (fun n ↦ p.conj (y n - x)) Filter.atTop (nhds 0) := Iff.rfl

/-- Condition `(iii)` of Theorem `thm:FrechetCase`: $f(x) \in \mathbb{R}$ and
$f^{**}(x) = f(x)$. -/
def FrechetCondIII (p : AsymmetricNorm E) (f : E → EReal) (x : E) : Prop :=
  (f x ≠ ⊥ ∧ f x ≠ ⊤) ∧ fenchelPreconj p (fenchelConj p f) x = f x

lemma frechetCondIII_def (p : AsymmetricNorm E) (f : E → EReal) (x : E) :
    FrechetCondIII p f x =
      ((f x ≠ ⊥ ∧ f x ≠ ⊤) ∧ fenchelPreconj p (fenchelConj p f) x = f x) := by
  rfl

lemma frechetCondIII_iff {p : AsymmetricNorm E} {f : E → EReal} {x : E} :
    FrechetCondIII p f x ↔
      (f x ≠ ⊥ ∧ f x ≠ ⊤) ∧ fenchelPreconj p (fenchelConj p f) x = f x := Iff.rfl

end Definitions

section Helpers

private lemma ereal_neg_iInf {ι : Type*} (u : ι → EReal) : -(⨅ i, u i) = ⨆ i, -u i := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.neg_le_neg_iff.mpr (iInf_le u i))
  rw [EReal.neg_le]
  refine le_iInf fun i ↦ ?_
  rw [EReal.neg_le]
  exact le_iSup (fun j ↦ -u j) i

private lemma ereal_add_coe_sub_coe (a : EReal) (r c : ℝ) :
    a + (r : EReal) - (c : EReal) = (a - (c : EReal)) + (r : EReal) := by
  induction a with
  | bot => simp
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring
  | top => simp

private lemma ereal_coe_add_sub_coe_self (a : EReal) (c : ℝ) :
    (a + (c : EReal)) - (c : EReal) = a := by
  induction a with
  | bot => simp
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring
  | top => simp

private lemma ereal_sub_coe_le_coe_iff {a : EReal} {c r : ℝ} :
    a - (c : EReal) ≤ (r : EReal) ↔ a ≤ ((r + c : ℝ) : EReal) := by
  induction a with
  | bot => simp
  | coe s =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact sub_le_iff_le_add
  | top => simp

private lemma ereal_coe_le_sub_coe_iff {r c : ℝ} {a : EReal} :
    (r : EReal) ≤ a - (c : EReal) ↔ ((r + c : ℝ) : EReal) ≤ a := by
  induction a with
  | bot => simp
  | coe s =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact le_sub_iff_add_le
  | top => simp

private lemma ereal_add_coe_le_coe_iff {a : EReal} {r c : ℝ} :
    a + (r : EReal) ≤ (c : EReal) ↔ a ≤ ((c - r : ℝ) : EReal) := by
  induction a with
  | bot => simp
  | coe s =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact le_sub_iff_add_le.symm
  | top =>
    rw [EReal.top_add_coe]
    simp only [top_le_iff, EReal.coe_ne_top]

private lemma tilted_ne_bot {E : Type*}
    {f : E → EReal} (hf : IsProperFunc f) (φ : E → ℝ) (y : E) :
    f y - (φ y : EReal) ≠ ⊥ := by
  have hbot := (isProperFunc_iff.mp hf).1 y
  generalize hz : f y = z at hbot ⊢
  induction z with
  | bot => exact absurd rfl hbot
  | coe s =>
    rw [← EReal.coe_sub]
    exact EReal.coe_ne_bot _
  | top => simp

private lemma iInf_tilted_ne_top {E : Type*}
    {f : E → EReal} (hf : IsProperFunc f) (φ : E → ℝ) :
    (⨅ z : E, (f z - (φ z : EReal))) ≠ ⊤ := by
  obtain ⟨y₀, hy₀⟩ := (isProperFunc_iff.mp hf).2
  have hlt : f y₀ - (φ y₀ : EReal) < ⊤ := by
    generalize hz : f y₀ = z at hy₀ ⊢
    induction z with
    | bot => exact absurd hz ((isProperFunc_iff.mp hf).1 y₀)
    | coe s =>
      rw [← EReal.coe_sub]
      exact EReal.coe_lt_top _
    | top => exact absurd rfl hy₀
  exact (lt_of_le_of_lt (iInf_le (fun z : E ↦ f z - (φ z : EReal)) y₀) hlt).ne

private lemma fenchelConj_eq_neg_iInf {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : AsymmetricNorm E) (f : E → EReal) (φ : AsymmetricNorm.DualCone p.conj) :
    fenchelConj p f φ = -(⨅ y : E, (f y - (φ y : EReal))) := by
  rw [fenchelConj_apply, ereal_neg_iInf]
  refine iSup_congr fun y ↦ ?_
  exact (EReal.neg_sub_coe (f y) (φ y)).symm

private def shiftedFunc {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : AsymmetricNorm E) (f : E → EReal) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) (r₀ : ℝ) (y : E) : EReal :=
  f (x + y) + (r₀ : EReal) - (φ (x + y) : EReal)

private lemma shiftedFunc_eq_tilted_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : AsymmetricNorm E} (f : E → EReal) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) (r₀ : ℝ) (y : E) :
    shiftedFunc p f x φ r₀ y = (f (x + y) - (φ (x + y) : EReal)) + (r₀ : EReal) :=
  ereal_add_coe_sub_coe (f (x + y)) r₀ (φ (x + y))

private lemma shiftedFunc_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : AsymmetricNorm E} (f : E → EReal) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) (r₀ : ℝ)
    (hinf : (⨅ z : E, (f z - (φ z : EReal))) = ((-r₀ : ℝ) : EReal)) (y : E) :
    0 ≤ shiftedFunc p f x φ r₀ y := by
  rw [shiftedFunc_eq_tilted_add]
  have hle : ((-r₀ : ℝ) : EReal) ≤ f (x + y) - (φ (x + y) : EReal) :=
    hinf ▸ iInf_le (fun z : E ↦ f z - (φ z : EReal)) (x + y)
  have hle' := add_le_add hle (le_refl (r₀ : EReal))
  rwa [← EReal.coe_add, neg_add_cancel, EReal.coe_zero] at hle'

private lemma fenchelConj_shiftedFunc {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : AsymmetricNorm E) (f : E → EReal) (x : E)
    (φ ψ : AsymmetricNorm.DualCone p.conj) (r₀ : ℝ) :
    fenchelConj p (shiftedFunc p f x φ r₀) ψ =
      fenchelConj p f (φ + ψ) - (r₀ : EReal) - (ψ x : EReal) := by
  rw [fenchelConj_apply, fenchelConj_apply]
  have hterm : ∀ y : E,
      ((ψ y : EReal) - shiftedFunc p f x φ r₀ y) =
        (((φ + ψ) (x + y) : EReal) - f (x + y) - (r₀ : EReal) - (ψ x : EReal)) := by
    intro y
    rw [shiftedFunc_eq_tilted_add, AsymmetricNorm.DualCone.add_apply, ψ.map_add]
    generalize f (x + y) = z
    induction z with
    | bot => simp
    | coe s =>
      rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub,
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      ring
    | top => simp
  simp_rw [hterm, EReal.iSup_sub_coe]
  congr 2
  exact le_antisymm (iSup_le fun y ↦ le_iSup (fun z : E ↦ (((φ + ψ) z : EReal) - f z)) (x + y))
    (iSup_le fun z ↦ le_iSup_of_le (z - x) (by rw [add_sub_cancel]))

private lemma fenchelPreconj_fenchelConj_shiftedFunc_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : AsymmetricNorm E) {f : E → EReal} (hf : IsProperFunc f) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) (r₀ : ℝ) (y : E) :
    fenchelPreconj p (fenchelConj p (shiftedFunc p f x φ r₀)) (y - x) ≤
      fenchelPreconj p (fenchelConj p f) y + (r₀ : EReal) - (φ y : EReal) := by
  rw [fenchelPreconj_apply]
  refine iSup_le fun ψ ↦ ?_
  rw [fenchelConj_shiftedFunc]
  obtain ⟨y₀, hy₀⟩ := (isProperFunc_iff.mp hf).2
  have hne_bot : fenchelConj p f (φ + ψ) ≠ ⊥ := by
    rw [fenchelConj_apply]
    intro hbot
    rw [iSup_eq_bot] at hbot
    have h0 := hbot y₀
    generalize hz : f y₀ = z at hy₀ h0
    induction z with
    | bot => exact absurd hz ((isProperFunc_iff.mp hf).1 y₀)
    | coe s =>
      rw [← EReal.coe_sub] at h0
      exact EReal.coe_ne_bot _ h0
    | top => exact absurd rfl hy₀
  generalize hs : fenchelConj p f (φ + ψ) = w at hne_bot ⊢
  induction w with
  | bot => exact absurd rfl hne_bot
  | top =>
    simp only [EReal.top_sub_coe, EReal.sub_top]
    exact bot_le
  | coe s =>
    have hsub : (((φ + ψ) y : EReal) - (s : EReal)) ≤ fenchelPreconj p (fenchelConj p f) y := by
      rw [← hs, fenchelPreconj_apply]
      exact le_iSup (fun χ : AsymmetricNorm.DualCone p.conj ↦
        ((χ y : EReal) - fenchelConj p f χ)) (φ + ψ)
    have hmono :=
      EReal.sub_le_sub (add_le_add hsub (le_refl (r₀ : EReal))) (le_refl (φ y : EReal))
    refine le_trans ?_ hmono
    rw [ψ.map_sub, AsymmetricNorm.DualCone.add_apply]
    rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub,
      ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

private lemma fenchelPreconj_comp_dualConeNorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : AsymmetricNorm E) (α : ℝ → EReal) (hα0 : α 0 = 0)
    (hα_nonneg : ∀ t, 0 ≤ t → 0 ≤ α t) (y : E) :
    fenchelPreconj p (fun ψ : AsymmetricNorm.DualCone p.conj ↦ α (p.conj.dualConeNorm ψ)) y =
      ⨆ (t : ℝ) (_ : 0 ≤ t), ((t * p.conj y : ℝ) : EReal) - α t := by
  rw [fenchelPreconj_apply]
  refine le_antisymm (iSup_le fun ψ ↦ ?_) (iSup₂_le fun t ht ↦ ?_)
  · set t : ℝ := p.conj.dualConeNorm ψ
    have ht : 0 ≤ t := (p.conj.dualConeNorm).nonneg ψ
    have hpair : ψ y ≤ t * p.conj y := p.conj.apply_le_dualConeNorm_mul ψ y
    have h1 : ((ψ y : EReal) - α t) ≤ ((t * p.conj y : ℝ) : EReal) - α t :=
      EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr hpair) le_rfl
    exact h1.trans (le_iSup₂ (f := fun u (_ : 0 ≤ u) ↦ ((u * p.conj y : ℝ) : EReal) - α u) t ht)
  · rcases eq_or_lt_of_le (p.conj.nonneg y) with hy0 | hy_pos
    · have hy0' : p.conj y = 0 := hy0.symm
      rw [hy0', mul_zero, EReal.coe_zero]
      have hnonpos : (0 : EReal) - α t ≤ 0 := by
        rw [zero_sub, EReal.neg_le_zero]
        exact hα_nonneg t ht
      refine hnonpos.trans ?_
      have h0 := le_iSup (fun ψ : AsymmetricNorm.DualCone p.conj ↦
        ((ψ y : EReal) - α (p.conj.dualConeNorm ψ))) 0
      simpa [(p.conj.dualConeNorm).map_zero, hα0] using h0
    · obtain ⟨ψ₁, hψ₁_norm, hψ₁y⟩ := p.conj.exists_dualCone_norm_eq_one_apply_eq hy_pos
      let ψ : AsymmetricNorm.DualCone p.conj := t.toNNReal • ψ₁
      have hψ_norm : p.conj.dualConeNorm ψ = t := by
        change p.conj.dualConeNorm (t.toNNReal • ψ₁) = t
        rw [(p.conj.dualConeNorm).map_smul_of_nonneg, hψ₁_norm, mul_one, Real.coe_toNNReal t ht]
      have hψy : ψ y = t * p.conj y := by
        change (t.toNNReal • ψ₁) y = t * p.conj y
        rw [AsymmetricNorm.DualCone.smul_apply, hψ₁y, Real.coe_toNNReal t ht]
      have hle := le_iSup (fun χ : AsymmetricNorm.DualCone p.conj ↦
        ((χ y : EReal) - α (p.conj.dualConeNorm χ))) ψ
      rwa [hψ_norm, hψy] at hle

private lemma nontrivial_dualCone_of_nontrivial {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] (p : AsymmetricNorm E) : Nontrivial (AsymmetricNorm.DualCone p) := by
  obtain ⟨z, hz⟩ := exists_ne (0 : E)
  have hpos : 0 < p z ∨ 0 < p (-z) := by
    by_contra! hle
    exact hz (p.eq_zero_of_eq_zero (le_antisymm hle.1 (p.nonneg z))
      (le_antisymm hle.2 (p.nonneg (-z))))
  rcases hpos with hp | hpn
  · obtain ⟨φ, hφ, _⟩ := p.exists_dualCone_norm_eq_one_apply_eq hp
    have hne : φ ≠ 0 := fun h0 ↦ by
      rw [h0, (p.dualConeNorm).map_zero] at hφ
      exact zero_ne_one hφ
    exact ⟨⟨φ, 0, hne⟩⟩
  · obtain ⟨φ, hφ, _⟩ := p.exists_dualCone_norm_eq_one_apply_eq hpn
    have hne : φ ≠ 0 := fun h0 ↦ by
      rw [h0, (p.dualConeNorm).map_zero] at hφ
      exact zero_ne_one hφ
    exact ⟨⟨φ, 0, hne⟩⟩

private lemma coe_max_ereal (a b : ℝ) :
    max (a : EReal) (b : EReal) = ((max a b : ℝ) : EReal) := by
  rcases le_total a b with h | h
  · simp [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · simp [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

private lemma rightFrechetDeriv_ball_spec {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] (p : AsymmetricNorm E) {f : E → EReal} {x : E}
    {φ : AsymmetricNorm.DualCone p.conj}
    (hderiv : HasRightFrechetDerivAt p.conj.dualConeNorm (fenchelConj p f) φ
      (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ ψ : AsymmetricNorm.DualCone p.conj, p.conj.dualConeNorm ψ ≤ δ →
        ∃ s : ℝ, fenchelConj p f (φ + ψ) = (s : EReal) ∧
          |s - (fenchelConj p f φ).toReal - ψ x| ≤ ε * p.conj.dualConeNorm ψ := by
  have : Nontrivial (AsymmetricNorm.DualCone p.conj) := nontrivial_dualCone_of_nontrivial p.conj
  have hderiv' := hasRightFrechetDerivAt_iff.mp hderiv
  obtain ⟨hbot, htop, _, htend⟩ :=
    (NormedCone.hasRightFrechetDerivAt_iff_sphere_sup p.conj.dualConeNorm (fenchelConj p f) φ
      (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x)).mp hderiv'
  set r₀ : ℝ := (fenchelConj p f φ).toReal
  have hr₀ : fenchelConj p f φ = (r₀ : EReal) := (EReal.coe_toReal htop hbot).symm
  intro ε hε
  have hmem : Set.Iio (ε : EReal) ∈ nhds (0 : EReal) :=
    Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr hε)
  have hev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
      (⨆ (ψ' : AsymmetricNorm.DualCone p.conj) (_ : p.conj.dualConeNorm ψ' = t),
        ((t⁻¹ : ℝ) : EReal) *
          max (fenchelConj p f (φ + ψ') - fenchelConj p f φ - (ψ' x : EReal))
            (-(fenchelConj p f (φ + ψ') - fenchelConj p f φ - (ψ' x : EReal)))) < (ε : EReal) :=
    htend.eventually hmem
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_ball⟩ := hev
  refine ⟨δ / 2, half_pos hδ, fun ψ hψ ↦ ?_⟩
  rcases eq_or_lt_of_le ((p.conj.dualConeNorm).nonneg ψ) with h0 | hpos
  · have hψ0 : ψ = 0 := (p.conj.dualConeNorm).eq_zero_of_eq_zero h0.symm
    refine ⟨r₀, by simp only [hψ0, add_zero, hr₀], ?_⟩
    simp [hψ0]
  · set t : ℝ := p.conj.dualConeNorm ψ
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      linarith
    have hsup_lt : (⨆ (ψ' : AsymmetricNorm.DualCone p.conj) (_ : p.conj.dualConeNorm ψ' = t),
        ((t⁻¹ : ℝ) : EReal) *
          max (fenchelConj p f (φ + ψ') - fenchelConj p f φ - (ψ' x : EReal))
            (-(fenchelConj p f (φ + ψ') - fenchelConj p f φ - (ψ' x : EReal)))) < (ε : EReal) :=
      hδ_ball ht_dist hpos
    have hterm_lt : ((t⁻¹ : ℝ) : EReal) *
        max (fenchelConj p f (φ + ψ) - fenchelConj p f φ - (ψ x : EReal))
          (-(fenchelConj p f (φ + ψ) - fenchelConj p f φ - (ψ x : EReal))) < (ε : EReal) := by
      have hle := le_iSup (fun ψ' : AsymmetricNorm.DualCone p.conj ↦
        ⨆ (_ : p.conj.dualConeNorm ψ' = t), ((t⁻¹ : ℝ) : EReal) *
          max (fenchelConj p f (φ + ψ') - fenchelConj p f φ - (ψ' x : EReal))
            (-(fenchelConj p f (φ + ψ') - fenchelConj p f φ - (ψ' x : EReal)))) ψ
      rw [iSup_pos rfl] at hle
      exact lt_of_le_of_lt hle hsup_lt
    rw [hr₀] at hterm_lt
    generalize hz : fenchelConj p f (φ + ψ) = z at hterm_lt
    induction z with
    | bot =>
      rw [EReal.bot_sub, EReal.bot_sub, EReal.neg_bot, max_top_right,
        EReal.coe_mul_top_of_pos (inv_pos.mpr hpos)] at hterm_lt
      exact absurd hterm_lt (not_lt_of_ge le_top)
    | top =>
      rw [EReal.top_sub_coe, EReal.top_sub_coe, max_top_left,
        EReal.coe_mul_top_of_pos (inv_pos.mpr hpos)] at hterm_lt
      exact absurd hterm_lt (not_lt_of_ge le_top)
    | coe s =>
      refine ⟨s, rfl, ?_⟩
      rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg, coe_max_ereal,
        ← abs_eq_max_neg, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hterm_lt
      have hmul := mul_le_mul_of_nonneg_left hterm_lt.le hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm t ε] at hmul
      exact hmul

private lemma tendsto_conj_of_tendsto_iInf_of_hasRightFrechetDerivAt
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : AsymmetricNorm E) {f : E → EReal} (hf : IsProperFunc f) {x : E}
    {φ : AsymmetricNorm.DualCone p.conj}
    (hderiv : HasRightFrechetDerivAt p.conj.dualConeNorm (fenchelConj p f) φ
      (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x))
    {y : ℕ → E}
    (hy : Filter.Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) Filter.atTop
      (nhds (⨅ z : E, (f z - (φ z : EReal))))) :
    Filter.Tendsto (fun n ↦ p.conj (y n - x)) Filter.atTop (nhds 0) := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have hconst : (fun n ↦ p.conj (y n - x)) = fun _ ↦ 0 := by
      ext n
      rw [Subsingleton.elim (y n) x, sub_self, p.conj.map_zero]
    rw [hconst]
    exact tendsto_const_nhds
  · have hderiv' := hasRightFrechetDerivAt_iff.mp hderiv
    have hne_bot : fenchelConj p f φ ≠ ⊥ := hderiv'.hasRightGateauxDerivAt.ne_bot
    have hne_top : fenchelConj p f φ ≠ ⊤ := hderiv'.hasRightGateauxDerivAt.ne_top
    set r₀ : ℝ := (fenchelConj p f φ).toReal
    have hr₀ : fenchelConj p f φ = (r₀ : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
    have hinf : (⨅ z : E, (f z - (φ z : EReal))) = ((-r₀ : ℝ) : EReal) := by
      have heq := fenchelConj_eq_neg_iInf p f φ
      rw [hr₀] at heq
      have hneg := congrArg (- ·) heq
      simpa [neg_neg] using hneg.symm
    have hball_spec := rightFrechetDeriv_ball_spec p hderiv
    have hball_spec' : ∀ ε : ℝ, ∃ δ : ℝ, 0 < δ ∧
        (0 < ε → ∀ ψ : AsymmetricNorm.DualCone p.conj, p.conj.dualConeNorm ψ ≤ δ →
          ∃ s : ℝ, fenchelConj p f (φ + ψ) = (s : EReal) ∧
            |s - r₀ - ψ x| ≤ ε * p.conj.dualConeNorm ψ) := by
      intro ε
      by_cases hε : 0 < ε
      · obtain ⟨δ, hδ, h⟩ := hball_spec ε hε
        exact ⟨δ, hδ, fun _ ↦ h⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hε⟩
    let δ : ℝ → ℝ := fun ε ↦ Classical.choose (hball_spec' ε)
    have hδ_pos : ∀ {ε : ℝ}, 0 < ε → 0 < δ ε := fun {ε} _ ↦
      (Classical.choose_spec (hball_spec' ε)).1
    have hδ_bound : ∀ {ε : ℝ}, 0 < ε → ∀ ψ : AsymmetricNorm.DualCone p.conj,
        p.conj.dualConeNorm ψ ≤ δ ε →
          fenchelConj p (shiftedFunc p f x φ r₀) ψ ≤
            ((ε * p.conj.dualConeNorm ψ : ℝ) : EReal) := by
      intro ε hε ψ hψ
      obtain ⟨s, hs, hbound⟩ := (Classical.choose_spec (hball_spec' ε)).2 hε ψ hψ
      rw [fenchelConj_shiftedFunc, hs, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact (abs_le.mp hbound).2
    let α : ℝ → EReal := fun t ↦
      if t ≤ 0 then 0 else ⨅ (ε : ℝ) (_ : 0 < ε ∧ t ≤ δ ε), ((ε * t : ℝ) : EReal)
    have hα0 : α 0 = 0 := by simp [α]
    have hα_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ α t := by
      intro t ht
      by_cases ht0 : t ≤ 0
      · simp [α, ht0]
      · simp only [α, ht0, ↓reduceIte]
        exact le_iInf₂ fun ε hε ↦ EReal.coe_nonneg.mpr (mul_nonneg hε.1.le ht)
    have hα_le : ∀ {ε t : ℝ}, 0 < ε → 0 ≤ t → t ≤ δ ε → α t ≤ ((ε * t : ℝ) : EReal) := by
      intro ε t hε ht htle
      rcases eq_or_lt_of_le ht with ht0 | ht_pos
      · rw [← ht0, hα0, mul_zero, EReal.coe_zero]
      · have hnot : ¬ t ≤ 0 := not_le.mpr ht_pos
        simp only [α, hnot, ↓reduceIte]
        exact iInf₂_le ε ⟨hε, htle⟩
    have hh_le_α : ∀ ψ : AsymmetricNorm.DualCone p.conj,
        fenchelConj p (shiftedFunc p f x φ r₀) ψ ≤ α (p.conj.dualConeNorm ψ) := by
      intro ψ
      set t : ℝ := p.conj.dualConeNorm ψ
      have ht : 0 ≤ t := (p.conj.dualConeNorm).nonneg ψ
      rcases eq_or_lt_of_le ht with ht0 | ht_pos
      · have hψ0 : ψ = 0 := (p.conj.dualConeNorm).eq_zero_of_eq_zero ht0.symm
        rw [← ht0, hα0, hψ0, fenchelConj_shiftedFunc, add_zero, hr₀,
          AsymmetricNorm.DualCone.zero_apply, EReal.coe_zero, sub_zero, ← EReal.coe_sub,
          sub_self, EReal.coe_zero]
      · have hnot : ¬ t ≤ 0 := not_le.mpr ht_pos
        simp only [α, hnot, ↓reduceIte]
        refine le_iInf₂ fun ε hε ↦ ?_
        exact hδ_bound hε.1 ψ hε.2
    let αSharp : ℝ → EReal := fun s ↦ ⨆ (t : ℝ) (_ : 0 ≤ t), ((t * s : ℝ) : EReal) - α t
    have hαSharp_mono : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → αSharp s₁ ≤ αSharp s₂ := by
      intro s₁ s₂ hs
      refine iSup₂_le fun t ht ↦ ?_
      have h1 : ((t * s₁ : ℝ) : EReal) - α t ≤ ((t * s₂ : ℝ) : EReal) - α t :=
        EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hs ht)) le_rfl
      exact h1.trans (le_iSup₂ (f := fun u (_ : 0 ≤ u) ↦ ((u * s₂ : ℝ) : EReal) - α u) t ht)
    have hαSharp_pos : ∀ {s : ℝ}, 0 < s →
        (((s / 2) * δ (s / 2) : ℝ) : EReal) ≤ αSharp s := by
      intro s hs
      have hs2 : 0 < s / 2 := half_pos hs
      have ht_pos : 0 < δ (s / 2) := hδ_pos hs2
      have hαt : α (δ (s / 2)) ≤ (((s / 2) * δ (s / 2) : ℝ) : EReal) :=
        hα_le hs2 ht_pos.le le_rfl
      have hsub : ((δ (s / 2) * s : ℝ) : EReal) - (((s / 2) * δ (s / 2) : ℝ) : EReal) ≤
          ((δ (s / 2) * s : ℝ) : EReal) - α (δ (s / 2)) :=
        EReal.sub_le_sub le_rfl hαt
      have hid : ((δ (s / 2) * s : ℝ) : EReal) - (((s / 2) * δ (s / 2) : ℝ) : EReal) =
          (((s / 2) * δ (s / 2) : ℝ) : EReal) := by
        rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
        ring
      rw [hid] at hsub
      exact hsub.trans (le_iSup₂ (f := fun u (_ : 0 ≤ u) ↦ ((u * s : ℝ) : EReal) - α u)
        (δ (s / 2)) ht_pos.le)
    have hαSharp_le_g : ∀ z : E,
        αSharp (p.conj (z - x)) + ((-r₀ : ℝ) : EReal) ≤ f z - (φ z : EReal) := by
      intro z
      have h1 : αSharp (p.conj (z - x)) =
          fenchelPreconj p (fun ψ ↦ α (p.conj.dualConeNorm ψ)) (z - x) :=
        (fenchelPreconj_comp_dualConeNorm p α hα0 hα_nonneg (z - x)).symm
      have h2 : fenchelPreconj p (fun ψ ↦ α (p.conj.dualConeNorm ψ)) (z - x) ≤
          fenchelPreconj p (fenchelConj p (shiftedFunc p f x φ r₀)) (z - x) :=
        fenchelPreconj_antitone p hh_le_α (z - x)
      have h3 : fenchelPreconj p (fenchelConj p (shiftedFunc p f x φ r₀)) (z - x) ≤
          fenchelPreconj p (fenchelConj p f) z + (r₀ : EReal) - (φ z : EReal) :=
        fenchelPreconj_fenchelConj_shiftedFunc_le p hf x φ r₀ z
      have h4 : fenchelPreconj p (fenchelConj p f) z + (r₀ : EReal) - (φ z : EReal) ≤
          f z + (r₀ : EReal) - (φ z : EReal) :=
        EReal.sub_le_sub (add_le_add (double_conjugate_le p f z) le_rfl) le_rfl
      have h5 : f z + (r₀ : EReal) - (φ z : EReal) = (f z - (φ z : EReal)) + (r₀ : EReal) :=
        ereal_add_coe_sub_coe (f z) r₀ (φ z)
      have hle : αSharp (p.conj (z - x)) ≤ (f z - (φ z : EReal)) + (r₀ : EReal) := by
        calc αSharp (p.conj (z - x))
            = fenchelPreconj p (fun ψ ↦ α (p.conj.dualConeNorm ψ)) (z - x) := h1
          _ ≤ fenchelPreconj p (fenchelConj p (shiftedFunc p f x φ r₀)) (z - x) := h2
          _ ≤ fenchelPreconj p (fenchelConj p f) z + (r₀ : EReal) - (φ z : EReal) := h3
          _ ≤ f z + (r₀ : EReal) - (φ z : EReal) := h4
          _ = (f z - (φ z : EReal)) + (r₀ : EReal) := h5
      have hle' := add_le_add hle (le_refl ((-r₀ : ℝ) : EReal))
      rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at hle'
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hc_pos : 0 < (ε / 2) * δ (ε / 2) := mul_pos (half_pos hε) (hδ_pos (half_pos hε))
    set c : ℝ := (ε / 2) * δ (ε / 2)
    have hmem : Set.Iio ((-r₀ + c : ℝ) : EReal) ∈ nhds ((-r₀ : ℝ) : EReal) :=
      Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith))
    rw [hinf] at hy
    refine (hy.eventually hmem).mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (p.conj.nonneg _)]
    by_contra! hle_eps
    have h1 : (c : EReal) ≤ αSharp ε := hαSharp_pos hε
    have h2 : αSharp ε ≤ αSharp (p.conj (y n - x)) := hαSharp_mono hle_eps
    have h3 : (c : EReal) + ((-r₀ : ℝ) : EReal) ≤
        αSharp (p.conj (y n - x)) + ((-r₀ : ℝ) : EReal) :=
      add_le_add (h1.trans h2) le_rfl
    have h4 := h3.trans (hαSharp_le_g (y n))
    rw [← EReal.coe_add, add_comm c (-r₀)] at h4
    exact not_lt_of_ge h4 hn

private lemma lowerSemicontinuous_eval_dualCone_conj {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : AsymmetricNorm E) (φ : AsymmetricNorm.DualCone p.conj) :
    @LowerSemicontinuous E ℝ p.toTopologicalSpace _ (fun y : E ↦ φ y) := by
  let _ : TopologicalSpace E := p.toTopologicalSpace
  let ψ : AsymmetricNorm.DualCone p := (AsymmetricNorm.DualCone.negEquiv p).symm φ
  have husc : UpperSemicontinuous (fun y : E ↦ ψ y) :=
    (p.mem_dualCone_iff_upperSemicontinuous ψ.toLinearMap).mpr ψ.bounded
  have hneg : (fun y : E ↦ φ y) = (fun y : E ↦ -ψ y) := by
    ext y
    change φ y = -((AsymmetricNorm.DualCone.negEquiv p).symm φ y)
    rw [AsymmetricNorm.DualCone.negEquiv_symm_apply]
    ring
  rw [hneg]
  exact husc.neg

private lemma isConvexFunc_shiftedFunc {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : AsymmetricNorm E) {f : E → EReal} (hconv : IsConvexFunc f) (x : E)
    (φ : AsymmetricNorm.DualCone p.conj) (r₀ : ℝ) :
    IsConvexFunc (shiftedFunc p f x φ r₀) := by
  rw [isConvexFunc_iff] at hconv ⊢
  rintro ⟨y₁, t₁⟩ hy₁ ⟨y₂, t₂⟩ hy₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, shiftedFunc, ereal_add_coe_sub_coe,
    ereal_add_coe_le_coe_iff] at hy₁ hy₂
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    NNReal.smul_def, smul_eq_mul, shiftedFunc, ereal_add_coe_sub_coe, ereal_add_coe_le_coe_iff]
  have hmem1 : f (x + y₁) ≤ ((t₁ - r₀ + φ (x + y₁) : ℝ) : EReal) :=
    ereal_sub_coe_le_coe_iff.mp hy₁
  have hmem2 : f (x + y₂) ≤ ((t₂ - r₀ + φ (x + y₂) : ℝ) : EReal) :=
    ereal_sub_coe_le_coe_iff.mp hy₂
  have hab' : (a : ℝ) + (b : ℝ) = 1 := congrArg NNReal.toReal hab
  have hx_comb : a • (x + y₁) + b • (x + y₂) = x + (a • y₁ + b • y₂) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  have hx_comb' : (a : ℝ) • (x + y₁) + (b : ℝ) • (x + y₂) = x + (a • y₁ + b • y₂) := hx_comb
  have hmem := hconv (x := (x + y₁, t₁ - r₀ + φ (x + y₁))) (y := (x + y₂, t₂ - r₀ + φ (x + y₂)))
    hmem1 hmem2 ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    NNReal.smul_def, smul_eq_mul] at hmem
  rw [hx_comb'] at hmem
  have hlin : (a : ℝ) * (t₁ - r₀ + φ (x + y₁)) + (b : ℝ) * (t₂ - r₀ + φ (x + y₂)) =
      ((a : ℝ) * t₁ + (b : ℝ) * t₂) - r₀ + φ (x + (a • y₁ + b • y₂)) := by
    have hφ : φ (x + (a • y₁ + b • y₂)) = (a : ℝ) * φ (x + y₁) + (b : ℝ) * φ (x + y₂) := by
      rw [← hx_comb, φ.map_add, NNReal.smul_def, NNReal.smul_def, φ.map_smul, φ.map_smul]
    rw [hφ]
    calc (a : ℝ) * (t₁ - r₀ + φ (x + y₁)) + (b : ℝ) * (t₂ - r₀ + φ (x + y₂))
        = (a : ℝ) * t₁ + (b : ℝ) * t₂ - ((a : ℝ) + (b : ℝ)) * r₀ +
            ((a : ℝ) * φ (x + y₁) + (b : ℝ) * φ (x + y₂)) := by ring
      _ = (a : ℝ) * t₁ + (b : ℝ) * t₂ - r₀ +
            ((a : ℝ) * φ (x + y₁) + (b : ℝ) * φ (x + y₂)) := by rw [hab', one_mul]
  rw [hlin] at hmem
  exact ereal_sub_coe_le_coe_iff.mpr hmem

end Helpers

section MainTheorems

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Theorem (`thm:FrechetCase`), `(i) ⇒ (ii)`**: if $f$ is proper and satisfies condition `(i)`
at $(x, \phi)$, then $x$ minimizes $g = f - \phi$ and every minimizing sequence of $g$ converges
to $x$ in $\bar{X}$. -/
theorem frechetCase_one_imp_two (p : AsymmetricNorm E) {f : E → EReal} (hf : IsProperFunc f)
    (x : E) (φ : AsymmetricNorm.DualCone p.conj) (hi : FrechetCondI p f x φ) :
    FrechetCondII p f x φ := by
  let _ : TopologicalSpace E := p.toTopologicalSpace
  obtain ⟨hlsc, hderiv, y₀, hy₀_g, hy₀_p⟩ := frechetCondI_iff.mp hi
  have hderiv' := hasRightFrechetDerivAt_iff.mp hderiv
  have hr₀_eq : fenchelConj p f φ = ((fenchelConj p f φ).toReal : EReal) :=
    (EReal.coe_toReal hderiv'.hasRightGateauxDerivAt.ne_top
      hderiv'.hasRightGateauxDerivAt.ne_bot).symm
  set r₀ : ℝ := (fenchelConj p f φ).toReal
  have hinf : (⨅ z : E, (f z - (φ z : EReal))) = ((-r₀ : ℝ) : EReal) := by
    have heq := fenchelConj_eq_neg_iInf p f φ
    rw [hr₀_eq] at heq
    have hneg := congrArg (- ·) heq
    simpa [neg_neg] using hneg.symm
  have hy₀_conj : Filter.Tendsto (fun n ↦ p.conj (y₀ n - x)) Filter.atTop (nhds 0) :=
    tendsto_conj_of_tendsto_iInf_of_hasRightFrechetDerivAt p hf hderiv hy₀_g
  have hmin : f x - (φ x : EReal) = ⨅ z : E, (f z - (φ z : EReal)) := by
    refine le_antisymm ?_ (iInf_le (fun z : E ↦ f z - (φ z : EReal)) x)
    rw [hinf]
    refine le_of_forall_lt fun b hb ↦ ?_
    induction b with
    | bot => exact EReal.bot_lt_coe (-r₀)
    | top => exact absurd hb (not_lt_of_ge le_top)
    | coe r =>
      have hfx_ne_bot : f x ≠ ⊥ := (isProperFunc_iff.mp hf).1 x
      have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ((r + ε + φ x : ℝ) : EReal) < f x := by
        generalize hfx : f x = z at hb hfx_ne_bot
        induction z with
        | bot => exact absurd rfl hfx_ne_bot
        | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top _⟩
        | coe s =>
          rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hb
          refine ⟨(s - φ x - r) / 2, by linarith, ?_⟩
          rw [EReal.coe_lt_coe_iff]
          linarith
      obtain ⟨ε, hε, hfx_gt⟩ := hε_ex
      have hlsc_ev : ∀ᶠ z in @nhds E p.toTopologicalSpace x,
          ((r + ε + φ x : ℝ) : EReal) < f z :=
        (lowerSemicontinuousAt_iff.mp hlsc) _ hfx_gt
      have hy₀_top : Filter.Tendsto y₀ Filter.atTop (@nhds E p.toTopologicalSpace x) :=
        p.tendsto_nhds_iff.mpr hy₀_p
      have h1 : ∀ᶠ n in Filter.atTop, ((r + ε + φ x : ℝ) : EReal) < f (y₀ n) :=
        hy₀_top.eventually hlsc_ev
      have hC1 : 0 < p.conj.dualConeNorm φ + 1 := by
        linarith [(p.conj.dualConeNorm).nonneg φ]
      have h2 : ∀ᶠ n in Filter.atTop, φ (y₀ n - x) < ε / 2 := by
        have hball := (Metric.tendsto_nhds.mp hy₀_conj)
          ((ε / 2) / (p.conj.dualConeNorm φ + 1)) (div_pos (half_pos hε) hC1)
        refine hball.mono fun n hn ↦ ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (p.conj.nonneg _)] at hn
        calc φ (y₀ n - x)
            ≤ p.conj.dualConeNorm φ * p.conj (y₀ n - x) :=
              p.conj.apply_le_dualConeNorm_mul φ (y₀ n - x)
          _ ≤ (p.conj.dualConeNorm φ + 1) * p.conj (y₀ n - x) := by
              gcongr
              · exact p.conj.nonneg _
              · linarith
          _ < (p.conj.dualConeNorm φ + 1) * ((ε / 2) / (p.conj.dualConeNorm φ + 1)) :=
              mul_lt_mul_of_pos_left hn hC1
          _ = ε / 2 := mul_div_cancel₀ _ hC1.ne'
      have h3 : ∀ᶠ n in Filter.atTop,
          f (y₀ n) - (φ (y₀ n) : EReal) < ((-r₀ + ε / 2 : ℝ) : EReal) := by
        have hmem : Set.Iio ((-r₀ + ε / 2 : ℝ) : EReal) ∈ nhds ((-r₀ : ℝ) : EReal) :=
          Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith))
        rw [hinf] at hy₀_g
        exact hy₀_g.eventually hmem
      obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and (h2.and h3)).exists
      rw [φ.map_sub] at hn2
      have hsub1 : ((r + ε / 2 : ℝ) : EReal) < f (y₀ n) - (φ (y₀ n) : EReal) := by
        have hlt_sub : ((r + ε + φ x : ℝ) : EReal) - (φ (y₀ n) : EReal) ≤
            f (y₀ n) - (φ (y₀ n) : EReal) :=
          EReal.sub_le_sub hn1.le le_rfl
        have hlt_strict : ((r + ε / 2 : ℝ) : EReal) <
            ((r + ε + φ x : ℝ) : EReal) - (φ (y₀ n) : EReal) := by
          rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]
          linarith
        exact lt_of_lt_of_le hlt_strict hlt_sub
      have hlt_real : ((r + ε / 2 : ℝ) : EReal) < ((-r₀ + ε / 2 : ℝ) : EReal) :=
        lt_trans hsub1 hn3
      rw [EReal.coe_lt_coe_iff] at hlt_real
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
  refine frechetCondII_iff.mpr ⟨hmin, fun y hy ↦ ?_⟩
  rw [hmin] at hy
  exact tendsto_conj_of_tendsto_iInf_of_hasRightFrechetDerivAt p hf hderiv hy

/-- **Theorem (`thm:FrechetCase`), `(ii) ⇒ (iii)`**: if $f$ is proper and satisfies condition
`(ii)` at $(x, \phi)$, then $f(x) \in \mathbb{R}$ and $f^{**}(x) = f(x)$. -/
theorem frechetCase_two_imp_three (p : AsymmetricNorm E) {f : E → EReal} (hf : IsProperFunc f)
    (x : E) (φ : AsymmetricNorm.DualCone p.conj) (hii : FrechetCondII p f x φ) :
    FrechetCondIII p f x := by
  obtain ⟨hmin, _⟩ := frechetCondII_iff.mp hii
  have hgx_ne_bot : f x - (φ x : EReal) ≠ ⊥ := tilted_ne_bot hf φ x
  have hgx_ne_top : f x - (φ x : EReal) ≠ ⊤ := hmin ▸ iInf_tilted_ne_top hf φ
  have hfx_ne_bot : f x ≠ ⊥ := (isProperFunc_iff.mp hf).1 x
  have hfx_ne_top : f x ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_sub_coe] at hgx_ne_top
    exact hgx_ne_top rfl
  refine frechetCondIII_iff.mpr ⟨⟨hfx_ne_bot, hfx_ne_top⟩, ?_⟩
  have hconj_eq : fenchelConj p f φ = (φ x : EReal) - f x := by
    rw [fenchelConj_eq_neg_iInf, ← hmin, EReal.neg_sub_coe]
  have hle_biconj : f x ≤ fenchelPreconj p (fenchelConj p f) x := by
    have hfx_coe : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hfx_ne_top hfx_ne_bot).symm
    have hsub : ((φ x : EReal) - fenchelConj p f φ) ≤ fenchelPreconj p (fenchelConj p f) x := by
      rw [fenchelPreconj_apply]
      exact le_iSup (fun χ : AsymmetricNorm.DualCone p.conj ↦
        ((χ x : EReal) - fenchelConj p f χ)) φ
    have heq : ((φ x : EReal) - fenchelConj p f φ) = f x := by
      rw [hconj_eq, hfx_coe, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      ring
    rwa [heq] at hsub
  exact le_antisymm (double_conjugate_le p f x) hle_biconj

/-- **Theorem (`thm:FrechetCase`), `(ii) ⇒ (i)` for convex $f$**: if $f$ is proper and convex
and satisfies condition `(ii)` at $(x, \phi)$, then condition `(i)` holds at $(x, \phi)$. -/
theorem frechetCase_two_imp_one (p : AsymmetricNorm E) {f : E → EReal} (hf : IsProperFunc f)
    (hconv : IsConvexFunc f) (x : E) (φ : AsymmetricNorm.DualCone p.conj)
    (hii : FrechetCondII p f x φ) :
    FrechetCondI p f x φ := by
  obtain ⟨hmin, hseq⟩ := frechetCondII_iff.mp hii
  obtain ⟨⟨hfx_ne_bot, hfx_ne_top⟩, _⟩ :=
    frechetCondIII_iff.mp (frechetCase_two_imp_three p hf x φ hii)
  set r_f : ℝ := (f x).toReal
  have hfx_coe : f x = (r_f : EReal) := (EReal.coe_toReal hfx_ne_top hfx_ne_bot).symm
  set r_g : ℝ := r_f - φ x
  have hgx_coe : f x - (φ x : EReal) = (r_g : EReal) := by
    rw [hfx_coe, ← EReal.coe_sub]
  set r₀ : ℝ := φ x - r_f
  have hr₀_conj : fenchelConj p f φ = (r₀ : EReal) := by
    rw [fenchelConj_eq_neg_iInf, ← hmin, hgx_coe, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    ring
  have hinf : (⨅ z : E, (f z - (φ z : EReal))) = ((-r₀ : ℝ) : EReal) := by
    rw [← hmin, hgx_coe, EReal.coe_eq_coe_iff]
    ring
  have hlsc_f : @LowerSemicontinuousAt E EReal p.toTopologicalSpace _ f x := by
    let _ : TopologicalSpace E := p.toTopologicalSpace
    have hlsc_φ := (lowerSemicontinuous_eval_dualCone_conj p φ).lowerSemicontinuousAt x
    rw [lowerSemicontinuousAt_iff]
    intro b hb
    induction b with
    | bot => exact Eventually.of_forall fun z ↦ ((isProperFunc_iff.mp hf).1 z).bot_lt
    | top => exact absurd hb (not_lt_of_ge le_top)
    | coe r =>
      rw [hfx_coe, EReal.coe_lt_coe_iff] at hb
      have hc : r - r_g < φ x := by
        dsimp [r_g]
        linarith
      refine ((lowerSemicontinuousAt_iff.mp hlsc_φ) (r - r_g) hc).mono fun z hz ↦ ?_
      have hgz : (r_g : EReal) ≤ f z - (φ z : EReal) := by
        rw [← hgx_coe, hmin]
        exact iInf_le (fun u : E ↦ f u - (φ u : EReal)) z
      have hfz : ((r_g + φ z : ℝ) : EReal) ≤ f z := ereal_coe_le_sub_coe_iff.mp hgz
      have hlt : (r : EReal) < ((r_g + φ z : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by linarith)
      exact lt_of_lt_of_le hlt hfz
  have hy_const :
      Filter.Tendsto (fun _ : ℕ ↦ f x - (φ x : EReal)) Filter.atTop
        (nhds (⨅ z : E, (f z - (φ z : EReal)))) ∧
      Filter.Tendsto (fun _ : ℕ ↦ p (x - x)) Filter.atTop (nhds 0) := by
    rw [← hmin, sub_self, p.map_zero]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  set h : E → EReal := shiftedFunc p f x φ r₀
  have hh_nonneg : ∀ y : E, 0 ≤ h y := shiftedFunc_nonneg f x φ r₀ hinf
  have hh_zero : h 0 = 0 := by
    simp only [h, shiftedFunc, add_zero, hfx_coe, ← EReal.coe_add, ← EReal.coe_sub, r₀]
    ring_nf
    exact EReal.coe_zero
  have hh_conv : IsEpigraphConvex h :=
    isEpigraphConvex_iff.mpr (isConvexFunc_iff.mp (isConvexFunc_shiftedFunc p hconv x φ r₀))
  let α : ℝ → EReal := fun t ↦ ⨅ (y : E) (_ : p.conj y = t), h y
  have hα_nonneg : ∀ t : ℝ, 0 ≤ α t := fun t ↦ le_iInf₂ fun y _ ↦ hh_nonneg y
  have hα_pos : ∀ {t : ℝ}, 0 < t → 0 < α t := by
    intro t ht
    rcases eq_or_lt_of_le (hα_nonneg t) with h0 | hpos
    · exfalso
      have hαt : α t = 0 := h0.symm
      have hy_ex : ∀ n : ℕ, ∃ y : E,
          p.conj y = t ∧ h y < ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
        intro n
        by_contra! hge
        have hle : ((1 / ((n : ℝ) + 1) : ℝ) : EReal) ≤ α t := le_iInf₂ hge
        rw [hαt] at hle
        have hpos_n : (0 : EReal) < ((1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.mpr (by positivity)
        exact not_lt_of_ge hle hpos_n
      choose u hu_norm hu_lt using hy_ex
      have hu_tendsto : Filter.Tendsto (fun n ↦ f (x + u n) - (φ (x + u n) : EReal))
          Filter.atTop (nhds (f x - (φ x : EReal))) := by
        have hreal : ∀ n : ℕ, ∃ a : ℝ,
            h (u n) = (a : EReal) ∧ 0 ≤ a ∧ a < 1 / ((n : ℝ) + 1) := by
          intro n
          have hnn := hh_nonneg (u n)
          have hlt := hu_lt n
          generalize hz : h (u n) = z at hnn hlt
          induction z with
          | bot => exact absurd hnn (not_le_of_gt (EReal.bot_lt_coe 0))
          | top => exact absurd hlt (not_lt_of_ge le_top)
          | coe a => exact ⟨a, rfl, EReal.coe_nonneg.mp hnn, EReal.coe_lt_coe_iff.mp hlt⟩
        choose a ha_eq ha_nn ha_lt using hreal
        have ha_tendsto : Filter.Tendsto a Filter.atTop (nhds 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            tendsto_one_div_add_atTop_nhds_zero_nat ha_nn (fun n ↦ (ha_lt n).le)
        have hg_eq : (fun n ↦ f (x + u n) - (φ (x + u n) : EReal)) =
            fun n ↦ ((a n - r₀ : ℝ) : EReal) := by
          ext n
          have h1 := shiftedFunc_eq_tilted_add f x φ r₀ (u n)
          change h (u n) = (f (x + u n) - (φ (x + u n) : EReal)) + (r₀ : EReal) at h1
          have h2 := congrArg (fun w : EReal ↦ w - (r₀ : EReal)) h1
          rw [ereal_coe_add_sub_coe_self, ha_eq n, ← EReal.coe_sub] at h2
          exact h2.symm
        rw [hg_eq, hgx_coe]
        have hlim : Filter.Tendsto (fun n ↦ a n - r₀) Filter.atTop (nhds (0 - r₀)) :=
          ha_tendsto.sub tendsto_const_nhds
        have hrg : 0 - r₀ = r_g := by
          dsimp [r_g, r₀]
          ring
        rw [hrg] at hlim
        exact EReal.tendsto_coe.mpr hlim
      have hconj_zero := hseq (fun n ↦ x + u n) hu_tendsto
      have hconst : (fun n ↦ p.conj ((x + u n) - x)) = fun _ ↦ t := by
        ext n
        rw [add_sub_cancel_left, hu_norm n]
      rw [hconst] at hconj_zero
      have ht0 : t = 0 := tendsto_nhds_unique tendsto_const_nhds hconj_zero
      linarith
    · exact hpos
  have hα_mono : ∀ {s t : ℝ}, 0 < s → s ≤ t → (t : EReal) * α s ≤ (s : EReal) * α t := by
    intro s t hs hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · have ht : 0 < t := lt_trans hs hlt
      have hdiv : ((t / s : ℝ) : EReal) * α s ≤ α t := by
        refine le_iInf₂ fun y hy ↦ ?_
        generalize hw : h y = w
        induction w with
        | bot =>
          exfalso
          exact not_le_of_gt (EReal.bot_lt_coe 0) (hw ▸ hh_nonneg y)
        | top => exact le_top
        | coe r =>
          let c : ℝ≥0 := (s / t).toNNReal
          have hc : (c : ℝ) = s / t := Real.coe_toNNReal _ (div_nonneg hs.le ht.le)
          let c' : ℝ≥0 := (1 - s / t).toNNReal
          have hc' : (c' : ℝ) = 1 - s / t := by
            refine Real.coe_toNNReal _ (sub_nonneg.mpr ?_)
            exact (div_le_one ht).mpr hlt.le
          have hcc' : c' + c = 1 := by
            ext
            simp [hc, hc']
          let z : E := c • y
          have hpz : p.conj z = s := by
            change p.conj (c • y) = s
            rw [NNReal.smul_def, p.conj.map_smul_of_nonneg c.coe_nonneg, hc, hy,
              div_mul_cancel₀ s ht.ne']
          have hαs : α s ≤ h z := iInf₂_le z hpz
          have hcomb : c' • (0 : E) + c • y = z := by
            simp [z]
          have hconv_le :=
            hh_conv.le_coe (x := 0) (y := y) (by simp [hh_zero]) (by simp [hw]) hcc'
          rw [hcomb, hh_zero, hw, EReal.toReal_zero, EReal.toReal_coe, mul_zero, zero_add, hc]
            at hconv_le
          have hle_z : α s ≤ (((s / t) * r : ℝ) : EReal) := hαs.trans hconv_le
          have hmul := mul_le_mul_of_nonneg_left hle_z
            (EReal.coe_nonneg.mpr (div_nonneg ht.le hs.le))
          refine hmul.trans_eq ?_
          rw [← EReal.coe_mul, EReal.coe_eq_coe_iff]
          field_simp [hs.ne', ht.ne']
      have hmul := mul_le_mul_of_nonneg_left hdiv (EReal.coe_nonneg.mpr hs.le)
      have hlhs : (s : EReal) * (((t / s : ℝ) : EReal) * α s) = (t : EReal) * α s := by
        rw [← mul_assoc, ← EReal.coe_mul, mul_div_cancel₀ t hs.ne']
      rwa [hlhs] at hmul
  let αSharp : ℝ → EReal := fun s ↦ ⨆ (t : ℝ) (_ : 0 ≤ t), ((t * s : ℝ) : EReal) - α t
  have hαSharp_bound : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ δ → αSharp s ≤ ((s * ε : ℝ) : EReal) := by
    intro ε hε
    have hαε_pos := hα_pos hε
    generalize hval : α ε = w at hαε_pos
    induction w with
    | bot => exact absurd hαε_pos (not_lt_of_ge bot_le)
    | top =>
      refine ⟨1, zero_lt_one, fun s hs _ ↦ iSup₂_le fun t ht ↦ ?_⟩
      rcases le_or_gt t ε with htle | hgt
      · have h1 : ((t * s : ℝ) : EReal) - α t ≤ ((t * s : ℝ) : EReal) := by
          rw [sub_eq_add_neg]
          exact add_le_of_nonpos_right (EReal.neg_le_zero.mpr (hα_nonneg t))
        have h2 : ((t * s : ℝ) : EReal) ≤ ((s * ε : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by nlinarith)
        exact h1.trans h2
      · have htop : α t = ⊤ := by
          have hmono := hα_mono hε hgt.le
          rw [hval, EReal.coe_mul_top_of_pos (lt_trans hε hgt)] at hmono
          by_contra! hne
          have hlt_top : (ε : EReal) * α t < ⊤ := by
            have hnn := hα_nonneg t
            generalize ha : α t = a at hne hnn
            induction a with
            | bot => exact absurd hnn (not_le_of_gt (EReal.bot_lt_coe 0))
            | top => exact absurd rfl hne
            | coe a =>
              rw [← EReal.coe_mul]
              exact EReal.coe_lt_top _
          have htop_mul : (ε : EReal) * α t = ⊤ := top_le_iff.mp hmono
          rw [htop_mul] at hlt_top
          exact lt_irrefl ⊤ hlt_top
        rw [htop, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
        exact bot_le
    | coe a₀ =>
      have ha₀ : 0 < a₀ := EReal.coe_lt_coe_iff.mp hαε_pos
      refine ⟨a₀ / ε, div_pos ha₀ hε, fun s hs hsδ ↦ iSup₂_le fun t ht ↦ ?_⟩
      rcases le_or_gt t ε with htle | hgt
      · have h1 : ((t * s : ℝ) : EReal) - α t ≤ ((t * s : ℝ) : EReal) := by
          rw [sub_eq_add_neg]
          exact add_le_of_nonpos_right (EReal.neg_le_zero.mpr (hα_nonneg t))
        have h2 : ((t * s : ℝ) : EReal) ≤ ((s * ε : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by nlinarith)
        exact h1.trans h2
      · have hmono := hα_mono hε hgt.le
        rw [hval] at hmono
        have hts : (ε : EReal) * ((t * s : ℝ) : EReal) ≤ (ε : EReal) * α t := by
          have hmul : (ε : EReal) * ((t * s : ℝ) : EReal) ≤ (t : EReal) * (a₀ : EReal) := by
            rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
            have hse : s * ε ≤ a₀ := (le_div_iff₀ hε).mp hsδ
            nlinarith
          exact hmul.trans hmono
        have hle_αt : ((t * s : ℝ) : EReal) ≤ α t :=
          (EReal.coe_mul_le_coe_mul_iff hε ((t * s : ℝ) : EReal) (α t)).mp hts
        have hle0 : ((t * s : ℝ) : EReal) - α t ≤ 0 := by
          generalize hw' : α t = w' at hle_αt
          induction w' with
          | bot => exact absurd hle_αt (not_le_of_gt (EReal.bot_lt_coe _))
          | top =>
            rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
            exact bot_le
          | coe u =>
            rw [EReal.coe_le_coe_iff] at hle_αt
            rw [← EReal.coe_sub, EReal.coe_nonpos]
            linarith
        exact hle0.trans (EReal.coe_nonneg.mpr (mul_nonneg hs hε.le))
  have hhConj_bounds : ∀ ψ : AsymmetricNorm.DualCone p.conj,
      0 ≤ fenchelConj p h ψ ∧ fenchelConj p h ψ ≤ αSharp (p.conj.dualConeNorm ψ) := by
    intro ψ
    refine ⟨?_, ?_⟩
    · have h0 := p.sub_le_fenchelConj h 0 ψ
      simpa [fenchelConj_apply, ψ.map_zero, hh_zero] using h0
    · rw [fenchelConj_apply]
      refine iSup_le fun y ↦ ?_
      set t : ℝ := p.conj y
      have ht : 0 ≤ t := p.conj.nonneg y
      have hαt : α t ≤ h y := iInf₂_le (f := fun z (_ : p.conj z = t) ↦ h z) y rfl
      have hpair : ψ y ≤ p.conj.dualConeNorm ψ * t := p.conj.apply_le_dualConeNorm_mul ψ y
      have hle : ((ψ y : EReal) - h y) ≤ ((t * p.conj.dualConeNorm ψ : ℝ) : EReal) - α t :=
        EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr (by linarith)) hαt
      exact hle.trans (le_iSup₂ (f := fun u (_ : 0 ≤ u) ↦
        ((u * p.conj.dualConeNorm ψ : ℝ) : EReal) - α u) t ht)
  have hderiv : HasRightFrechetDerivAt p.conj.dualConeNorm (fenchelConj p f) φ
      (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x) := by
    rw [hasRightFrechetDerivAt_iff]
    have hL : IsContinuousConeLinearReal p.conj.dualConeNorm
        (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x) :=
      isContinuousConeLinearReal_iff.mpr
        ⟨fun ψ₁ ψ₂ ↦ AsymmetricNorm.DualCone.add_apply ψ₁ ψ₂ x,
         fun r ψ ↦ AsymmetricNorm.DualCone.smul_apply r ψ x,
         p.continuous_eval_dualCone_conj x⟩
    refine NormedCone.HasRightFrechetDerivAt.of_real hr₀_conj hL fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hbound⟩ := hαSharp_bound ε hε
    refine ⟨δ, hδ, fun ψ hψ ↦ ?_⟩
    obtain ⟨h0_le, hle_sharp⟩ := hhConj_bounds ψ
    have hle_eps : fenchelConj p h ψ ≤ ((ε * p.conj.dualConeNorm ψ : ℝ) : EReal) := by
      refine hle_sharp.trans ?_
      simpa [mul_comm] using hbound (p.conj.dualConeNorm ψ) ((p.conj.dualConeNorm).nonneg ψ) hψ
    rw [fenchelConj_shiftedFunc] at h0_le hle_eps
    have hne_bot : fenchelConj p f (φ + ψ) ≠ ⊥ := by
      intro hbot
      rw [hbot] at h0_le
      simp at h0_le
    have hne_top : fenchelConj p f (φ + ψ) ≠ ⊤ := by
      intro htop
      rw [htop, EReal.top_sub_coe, EReal.top_sub_coe] at hle_eps
      exact not_lt_of_ge hle_eps (EReal.coe_lt_top _)
    set s : ℝ := (fenchelConj p f (φ + ψ)).toReal
    have hs : fenchelConj p f (φ + ψ) = (s : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
    refine ⟨s, hs, ?_⟩
    rw [hs, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_nonneg] at h0_le
    rw [hs, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle_eps
    rw [abs_of_nonneg h0_le]
    exact hle_eps
  exact frechetCondI_iff.mpr ⟨hlsc_f, hderiv, ⟨fun _ ↦ x, hy_const⟩⟩

/-- **Theorem (`thm:FrechetCase`)**: combined equivalence and implication statement for a proper
function $f : E \to \overline{\mathbb{R}}$, $x \in E$, and $\phi \in \bar{X}^*$:
`(i) ⇒ (ii)`, `(ii) ⇒ (iii)`, and `(i) ⇔ (ii)` whenever $f$ is convex. -/
theorem frechetCase (p : AsymmetricNorm E) {f : E → EReal} (hf : IsProperFunc f)
    (x : E) (φ : AsymmetricNorm.DualCone p.conj) :
    (FrechetCondI p f x φ → FrechetCondII p f x φ) ∧
      (FrechetCondII p f x φ → FrechetCondIII p f x) ∧
      (IsConvexFunc f → (FrechetCondI p f x φ ↔ FrechetCondII p f x φ)) :=
  ⟨frechetCase_one_imp_two p hf x φ,
   frechetCase_two_imp_three p hf x φ,
   fun hconv ↦ ⟨frechetCase_one_imp_two p hf x φ, frechetCase_two_imp_one p hf hconv x φ⟩⟩

/-- **Remark (`rem:WhyNotLeftDiffability`), Part 1 (symmetric setting)**: in a symmetric normed
space ($\bar{p} = p$), lower semicontinuity of $f$ at $x$ together with right Fréchet
differentiability of $f^*$ at $\phi$ with derivative $\mathrm{ev}_x$ automatically yields a
minimizing sequence converging to $x$, and hence conditions `(i)`, `(ii)`, and `(iii)` of
Theorem `thm:FrechetCase` without separately assuming a minimizing sequence. -/
theorem frechetCase_symmetric_of_lsc_deriv (p : AsymmetricNorm E) (hsymm : p.conj = p)
    {f : E → EReal} (hf : IsProperFunc f) (x : E) (φ : AsymmetricNorm.DualCone p.conj)
    (hlsc : @LowerSemicontinuousAt E EReal p.toTopologicalSpace _ f x)
    (hderiv : HasRightFrechetDerivAt p.conj.dualConeNorm (fenchelConj p f) φ
      (fun ψ : AsymmetricNorm.DualCone p.conj ↦ ψ x)) :
    FrechetCondI p f x φ ∧ FrechetCondII p f x φ ∧ FrechetCondIII p f x := by
  have hderiv' := hasRightFrechetDerivAt_iff.mp hderiv
  set r₀ : ℝ := (fenchelConj p f φ).toReal
  have hr₀ : fenchelConj p f φ = (r₀ : EReal) :=
    (EReal.coe_toReal hderiv'.hasRightGateauxDerivAt.ne_top
      hderiv'.hasRightGateauxDerivAt.ne_bot).symm
  have hinf : (⨅ z : E, (f z - (φ z : EReal))) = ((-r₀ : ℝ) : EReal) := by
    have heq := fenchelConj_eq_neg_iInf p f φ
    rw [hr₀] at heq
    have hneg := congrArg (- ·) heq
    simpa [neg_neg] using hneg.symm
  have hy_ex : ∀ n : ℕ, ∃ y : E,
      f y - (φ y : EReal) < ((-r₀ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
    intro n
    by_contra! hge
    have hle := le_iInf hge
    rw [hinf, EReal.coe_le_coe_iff] at hle
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose y hy_lt using hy_ex
  have hy_g : Filter.Tendsto (fun n ↦ f (y n) - (φ (y n) : EReal)) Filter.atTop
      (nhds (⨅ z : E, (f z - (φ z : EReal)))) := by
    have hreal : ∀ n : ℕ, ∃ a : ℝ,
        f (y n) - (φ (y n) : EReal) = (a : EReal) ∧ -r₀ ≤ a ∧ a < -r₀ + 1 / ((n : ℝ) + 1) := by
      intro n
      have hge : ((-r₀ : ℝ) : EReal) ≤ f (y n) - (φ (y n) : EReal) :=
        hinf ▸ iInf_le (fun z : E ↦ f z - (φ z : EReal)) (y n)
      have hlt := hy_lt n
      generalize hz : f (y n) - (φ (y n) : EReal) = z at hge hlt
      induction z with
      | bot => exact absurd hge (not_le_of_gt (EReal.bot_lt_coe (-r₀)))
      | top => exact absurd hlt (not_lt_of_ge le_top)
      | coe a => exact ⟨a, rfl, EReal.coe_le_coe_iff.mp hge, EReal.coe_lt_coe_iff.mp hlt⟩
    choose a ha_eq ha_ge ha_lt using hreal
    have ha_tendsto : Filter.Tendsto a Filter.atTop (nhds (-r₀)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ ha_ge
        (fun n ↦ (ha_lt n).le)
      simpa using (tendsto_const_nhds (x := -r₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hg_eq : (fun n ↦ f (y n) - (φ (y n) : EReal)) = fun n ↦ (a n : EReal) :=
      funext ha_eq
    rw [hg_eq, hinf]
    exact EReal.tendsto_coe.mpr ha_tendsto
  have hy_conj := tendsto_conj_of_tendsto_iInf_of_hasRightFrechetDerivAt p hf hderiv hy_g
  have hy_p : Filter.Tendsto (fun n ↦ p (y n - x)) Filter.atTop (nhds 0) := by
    simpa [hsymm] using hy_conj
  have hi : FrechetCondI p f x φ := frechetCondI_iff.mpr ⟨hlsc, hderiv, ⟨y, hy_g, hy_p⟩⟩
  have hii := frechetCase_one_imp_two p hf x φ hi
  exact ⟨hi, hii, frechetCase_two_imp_three p hf x φ hii⟩

/-- **Remark (`rem:WhyNotLeftDiffability`), Part 2 (symmetrized convergence)**: if a sequence
$(y_n)$ converges to $x$ in both $X$ ($\|y_n - x\|_X \to 0$) and $\bar{X}$
($\|x - y_n\|_X \to 0$), then it converges to $x$ in the symmetrized normed space $X_s$. -/
theorem tendsto_symmNorm_of_tendsto_norm_and_conj (p : AsymmetricNorm E) {y : ℕ → E} {x : E}
    (hp : Filter.Tendsto (fun n ↦ p (y n - x)) Filter.atTop (nhds 0))
    (hc : Filter.Tendsto (fun n ↦ p.conj (y n - x)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ p.symmNorm (y n - x)) Filter.atTop (nhds 0) := by
  have hfun : (fun n ↦ p.symmNorm (y n - x)) =
      fun n ↦ max (p (y n - x)) (p.conj (y n - x)) := by
    ext n
    rw [p.symmNorm_apply, p.conj_apply]
  rw [hfun]
  simpa [max_self] using hp.max hc

end MainTheorems

end Papers.arxiv_2504_00675
