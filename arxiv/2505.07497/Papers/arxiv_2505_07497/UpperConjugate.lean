module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "Generalized upper and
   lower Legendre conjugates for weight functions", arXiv:2505.07497 (v2),
   https://arxiv.org/abs/2505.07497, DOI: https://doi.org/10.36045/j.bbms.250615. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2505_07497.WeightFunctions

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.ENNReal.Lemmas
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Generalized Upper Legendre Conjugate

Formalization of Section 4 (`arbuppertrafosect`) of Gerhard Schindl, *Generalized upper and lower
Legendre conjugates for weight functions* (`arXiv:2505.07497v2`). Develops $(\sigma \widehat{\star}
\tau)(t) = \sup_{s \ge 0} \{\sigma(s) - \tau(s / t)\}$, well-definedness on $(0, t_0)$ and
$(0, +\infty)$, subordination, slow variation, the classical upper Legendre envelope $\sigma^\star$
and its power-rescaled generalization, growth-index inequalities for $\gamma$ and
$\overline{\gamma}$, and preservation under $\preceq$, $\sim$, and $\vartriangleleft$.

## Main declarations

* `erealDiff`, `upperConjEReal`, `upperConj`, `IsUpperConjWellDefOn`, `IsUpperConjWellDef`,
  `IsSubordinate`: extended-real subtraction with `+\infty - (+\infty) = 0`, upper conjugate,
  well-definedness criteria, and subordination.
* `monotone_upperConjEReal`, `tendsto_upperConjEReal_atTop`, `upperConjEReal_mul_ge`,
  `upperConj_mul_ge`, `weightPreceq_upperConj`, `upperConjEReal_nonneg_of_zero`,
  `isWeightFun_upperConj`, `upperConjEReal_sq_id_eq_top`: monotonicity, divergence, lower bounds,
  nonnegativity, weight-function criteria, and $\sigma(t) = t^2, \tau(t) = t$.
* `uppertransformfinite_i_imp_ii`, `uppertransformfinite_ii_imp_iii`, `uppertransformfinite_iv`,
  `isSlowlyVaryingWeight_of_isUpperConjWellDef_self`, `upperConj_logPlus_self`: `limsup`/`liminf`
  criteria, slow variation of self-conjugable weights, and $\log_+ \widehat{\star} \log_+ = \log_+$.
* `upperLegendre`, `weightInvENN`, `weightRpowENN`, `upperConjEReal_id`, `upperConjEReal_idRpow`:
  upper Legendre envelope and power-scaled conjugate identities on $[0, +\infty)$.
* `uppertransformfinitecor_tfae`, `om1om6lemma_i_imp_ii`, `om1om6lemma_ii_imp_iii`,
  `not_hasOmega6_of_isSlowlyVaryingWeight`: characterizations for $\mathrm{id}^{1/\alpha}$ and
  under $(\omega_1)$/$(\omega_6)$.
* `uppertransformindexthm_i`, `uppertransformindexthm_ii`, `uppertransformindexcor_i`,
  `uppertransformindexcor_ii`, `uppertransformindexcor_eq1`, `uppertransformindexcor_idRpow`:
  growth-index inequalities and equalities.
* `upperconjequivcor_i`, `upperconjequivcor_ii`, `upperconjequivcor1_i`, `upperconjequivcor1_ii`:
  stability and monotonicity under $\preceq$, $\sim$, and $\vartriangleleft$.

## Source correspondence

Section 4 (`arbuppertrafosect`) of `GeneralizedLegendreenvelope.tex`:
4.1 (`(uppertransformgen)`, `widehatproplemma`, `uppertransformnonnegative`); 4.2
(`uppertransformfinite`, `slowlyvarrem`, `logexampleupper`, `(conditionB)`, `(upperLegendre)`,
`(upperLegendregeneral)`, `uppertransformfinitecor`, `om1om6lemma`, `om6notslowlyvarying`); 4.3
(`uppertransformindexthm`, `uppertransformindexcor`, `(uppertransformindexcorequ1)`,
`(uppertransformindexcorequ)`, `indexnaturalupperrem`, `slowlyvaryingom6problemrem`); 4.4
(`upperconjequivcor`, `upperconjequivcor1`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2505_07497

/-! ### Extended-real subtraction, upper conjugate, and well-definedness (Section 4.1) -/

/-- Extended-real difference on `ℝ≥0∞` satisfying `+∞ - (+∞) = 0`. -/
noncomputable def erealDiff (a b : ℝ≥0∞) : EReal :=
  if a = ⊤ ∧ b = ⊤ then 0 else if a = ⊤ then ⊤ else if b = ⊤ then ⊥
    else ((a.toReal - b.toReal : ℝ) : EReal)

lemma erealDiff_def (a b : ℝ≥0∞) : erealDiff a b = if a = ⊤ ∧ b = ⊤ then 0 else if a = ⊤ then ⊤
    else if b = ⊤ then ⊥ else ((a.toReal - b.toReal : ℝ) : EReal) := rfl
@[simp, grind =] lemma erealDiff_top_top : erealDiff ⊤ ⊤ = 0 := by simp [erealDiff]
@[simp] lemma erealDiff_top_of_ne_top {b : ℝ≥0∞} (hb : b ≠ ⊤) : erealDiff ⊤ b = ⊤ := by
  simp [erealDiff, hb]
@[simp] lemma erealDiff_of_ne_top_top {a : ℝ≥0∞} (ha : a ≠ ⊤) : erealDiff a ⊤ = ⊥ := by
  simp [erealDiff, ha]
@[simp, grind =] lemma erealDiff_coe (a b : ℝ≥0) :
    erealDiff (a : ℝ≥0∞) (b : ℝ≥0∞) = (((a : ℝ) - (b : ℝ) : ℝ) : EReal) := by simp [erealDiff]
@[simp] lemma erealDiff_zero_right (a : ℝ≥0∞) : erealDiff a 0 = (a : EReal) := by
  cases a with | top => simp | coe a => simp [erealDiff, EReal.coe_nnreal_eq_coe_real]

lemma erealDiff_mono_left {a₁ a₂ b : ℝ≥0∞} (ha : a₁ ≤ a₂) : erealDiff a₁ b ≤ erealDiff a₂ b := by
  rcases eq_or_ne b ⊤ with rfl | hb
  · rcases eq_or_ne a₂ ⊤ with rfl | ha₂
    · by_cases ha₁ : a₁ = ⊤ <;> simp [ha₁]
    · simp [ne_top_of_le_ne_top ha₂ ha, ha₂]
  · rcases eq_or_ne a₂ ⊤ with rfl | ha₂; · simp [hb]
    · have ha₁ := ne_top_of_le_ne_top ha₂ ha
      simp only [erealDiff, ha₁, ha₂, hb, false_and, ↓reduceIte, EReal.coe_le_coe_iff]
      linarith [ENNReal.toReal_mono ha₂ ha]

lemma erealDiff_anti_right {a b₁ b₂ : ℝ≥0∞} (hb : b₁ ≤ b₂) : erealDiff a b₂ ≤ erealDiff a b₁ := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · rcases eq_or_ne b₁ ⊤ with rfl | hb₁; · simp [top_le_iff.1 hb]
    · by_cases hb₂ : b₂ = ⊤ <;> simp [hb₁, hb₂]
  · rcases eq_or_ne b₂ ⊤ with rfl | hb₂; · simp [ha]
    · have hb₁ := ne_top_of_le_ne_top hb₂ hb
      simp only [erealDiff, ha, hb₁, hb₂, false_and, ↓reduceIte, EReal.coe_le_coe_iff]
      linarith [ENNReal.toReal_mono hb₂ hb]

lemma erealDiff_le_erealDiff {a₁ a₂ b₁ b₂ : ℝ≥0∞} (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    erealDiff a₁ b₁ ≤ erealDiff a₂ b₂ := (erealDiff_mono_left ha).trans (erealDiff_anti_right hb)

/-- Generalized upper Legendre conjugate `σ ★^ τ` taking values in `EReal`. -/
noncomputable def upperConjEReal (σ τ : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) : EReal :=
  if t = 0 then erealDiff (σ 0) (τ 0) else ⨆ s : ℝ≥0, erealDiff (σ s) (τ (s / t))

lemma upperConjEReal_def (σ τ : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) : upperConjEReal σ τ t =
    if t = 0 then erealDiff (σ 0) (τ 0) else ⨆ s : ℝ≥0, erealDiff (σ s) (τ (s / t)) := rfl
@[simp, grind =] lemma upperConjEReal_zero (σ τ : ℝ≥0 → ℝ≥0∞) :
    upperConjEReal σ τ 0 = erealDiff (σ 0) (τ 0) := ite_eq_left rfl
lemma upperConjEReal_pos (σ τ : ℝ≥0 → ℝ≥0∞) {t : ℝ≥0} (ht : 0 < t) :
    upperConjEReal σ τ t = ⨆ s : ℝ≥0, erealDiff (σ s) (τ (s / t)) := ite_eq_right ht.ne'
lemma le_upperConjEReal (σ τ : ℝ≥0 → ℝ≥0∞) {t : ℝ≥0} (ht : 0 < t) (s : ℝ≥0) :
    erealDiff (σ s) (τ (s / t)) ≤ upperConjEReal σ τ t := by
  rw [upperConjEReal_pos σ τ ht]; exact le_iSup (fun s ↦ erealDiff (σ s) (τ (s / t))) s

/-- Generalized upper Legendre conjugate `σ ★^ τ : ℝ≥0 → ℝ≥0` (clamped at `0` and `⊤`). -/
noncomputable def upperConj (σ τ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  (upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t).toReal.toNNReal

lemma upperConj_def (σ τ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) :
    upperConj σ τ t = (upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t).toReal.toNNReal := rfl
@[simp, grind =] lemma upperConj_zero (σ τ : ℝ≥0 → ℝ≥0) :
    upperConj σ τ 0 = Real.toNNReal ((σ 0 : ℝ) - (τ 0 : ℝ)) := by
  rw [upperConj_def, upperConjEReal_zero, erealDiff_coe, EReal.toReal_coe]
lemma upperConj_zero_of_zero {σ τ : ℝ≥0 → ℝ≥0} (hτ0 : τ 0 = 0) :
    upperConj σ τ 0 = σ 0 := by simp [hτ0]

/-- Well-definedness (finiteness) of `σ ★^ τ` on `(0, t₀)`. -/
def IsUpperConjWellDefOn (σ τ : ℝ≥0 → ℝ≥0) (t₀ : ℝ≥0∞) : Prop :=
  ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < t₀ → upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t < ⊤

lemma isUpperConjWellDefOn_def (σ τ : ℝ≥0 → ℝ≥0) (t₀ : ℝ≥0∞) : IsUpperConjWellDefOn σ τ t₀ =
    (∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < t₀ → upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t < ⊤) := rfl
@[simp, grind =] lemma isUpperConjWellDefOn_iff (σ τ : ℝ≥0 → ℝ≥0) (t₀ : ℝ≥0∞) :
    IsUpperConjWellDefOn σ τ t₀ ↔ ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < t₀ →
      upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t < ⊤ := Iff.rfl

/-- Well-definedness (finiteness) of `σ ★^ τ` on `(0, +∞)`. -/
def IsUpperConjWellDef (σ τ : ℝ≥0 → ℝ≥0) : Prop := IsUpperConjWellDefOn σ τ ⊤
lemma isUpperConjWellDef_def (σ τ : ℝ≥0 → ℝ≥0) :
    IsUpperConjWellDef σ τ = IsUpperConjWellDefOn σ τ ⊤ := rfl
@[simp, grind =] lemma isUpperConjWellDef_iff (σ τ : ℝ≥0 → ℝ≥0) : IsUpperConjWellDef σ τ ↔
    ∀ t : ℝ≥0, 0 < t → upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t < ⊤ := by
  simp [IsUpperConjWellDef, IsUpperConjWellDefOn, ENNReal.coe_lt_top]
lemma isUpperConjWellDefOn_mono {σ τ : ℝ≥0 → ℝ≥0} {t₁ t₂ : ℝ≥0∞} (hle : t₁ ≤ t₂)
    (h : IsUpperConjWellDefOn σ τ t₂) : IsUpperConjWellDefOn σ τ t₁ :=
  fun t ht htt₁ ↦ h t ht (htt₁.trans_le hle)

lemma upperConjEReal_ne_bot (σ τ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) :
    upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t ≠ ⊥ := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [upperConjEReal_zero, erealDiff_coe]; exact EReal.coe_ne_bot _
  · have h0 : (((σ 0 : ℝ) - (τ 0 : ℝ) : ℝ) : EReal) ≤
        upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t := by
      simpa using le_upperConjEReal (fun s ↦ (σ s : ℝ≥0∞)) (fun s ↦ (τ s : ℝ≥0∞))
        (pos_iff_ne_zero.2 ht) 0
    exact (lt_of_lt_of_le (EReal.bot_lt_coe _) h0).ne'

lemma isUpperConjWellDefOn_iff_exists (σ τ : ℝ≥0 → ℝ≥0) (t₀ : ℝ≥0∞) :
    IsUpperConjWellDefOn σ τ t₀ ↔ ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < t₀ →
      ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ≥0, (σ s : ℝ) - (τ (s / t) : ℝ) ≤ D := by
  constructor
  · intro h t ht htt₀; have hlt := h t ht htt₀
    set x := (upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t).toReal
    refine ⟨max x 1, zero_lt_one.trans_le (le_max_right _ _), fun s ↦ ?_⟩
    have hle : (((σ s : ℝ) - (τ (s / t) : ℝ) : ℝ) : EReal) ≤ (x : EReal) := by
      rw [EReal.coe_toReal hlt.ne (upperConjEReal_ne_bot σ τ t)]
      simpa using le_upperConjEReal (fun u ↦ (σ u : ℝ≥0∞)) (fun u ↦ (τ u : ℝ≥0∞)) ht s
    exact (EReal.coe_le_coe_iff.1 hle).trans (le_max_left _ _)
  · intro h t ht htt₀; obtain ⟨D, _, hD⟩ := h t ht htt₀; rw [upperConjEReal_pos _ _ ht]
    exact lt_of_le_of_lt (iSup_le fun s ↦ by simpa using EReal.coe_le_coe (hD s))
      (EReal.coe_lt_top D)

lemma isUpperConjWellDef_iff_exists (σ τ : ℝ≥0 → ℝ≥0) : IsUpperConjWellDef σ τ ↔
    ∀ t : ℝ≥0, 0 < t → ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ≥0, (σ s : ℝ) - (τ (s / t) : ℝ) ≤ D := by
  rw [isUpperConjWellDef_def, isUpperConjWellDefOn_iff_exists]; simp [ENNReal.coe_lt_top]

/-- Subordination of `σ` to `τ` via `★^`: `sup_{t > 0} limsup_{u → +∞} σ(tu) / τ(u) < 1`. -/
def IsSubordinate (σ τ : ℝ≥0 → ℝ≥0) : Prop := ⨆ t : {t : ℝ≥0 // 0 < t},
  Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (τ u : ℝ))) atTop < 1
lemma isSubordinate_def (σ τ : ℝ≥0 → ℝ≥0) : IsSubordinate σ τ = (⨆ t : {t : ℝ≥0 // 0 < t},
  Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (τ u : ℝ))) atTop < 1) := rfl
@[simp, grind =] lemma isSubordinate_iff (σ τ : ℝ≥0 → ℝ≥0) : IsSubordinate σ τ ↔
    ⨆ t : {t : ℝ≥0 // 0 < t},
      Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (τ u : ℝ))) atTop < 1 :=
  Iff.rfl

lemma isSubordinate_iff_iSup_top (σ τ : ℝ≥0 → ℝ≥0) :
    IsSubordinate σ τ ↔ ⨆ t : {t : ℝ≥0 // 0 < t ∧ (t : ℝ≥0∞) < ⊤},
      Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (τ u : ℝ))) atTop < 1 := by
  let e : {t : ℝ≥0 // 0 < t} ≃ {t : ℝ≥0 // 0 < t ∧ (t : ℝ≥0∞) < ⊤} :=
    ⟨fun t ↦ ⟨t.1, t.2, ENNReal.coe_lt_top⟩, fun t ↦ ⟨t.1, t.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [isSubordinate_iff, ← e.iSup_comp]; rfl

lemma coe_upperConj {σ τ : ℝ≥0 → ℝ≥0} {t : ℝ≥0}
    (h0 : 0 ≤ upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t)
    (htop : upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t < ⊤) :
    ((upperConj σ τ t : ℝ≥0) : EReal) = upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t := by
  rw [upperConj_def, EReal.coe_nnreal_eq_coe_real, Real.coe_toNNReal _ (EReal.toReal_nonneg h0),
    EReal.coe_toReal htop.ne (upperConjEReal_ne_bot σ τ t)]

lemma coe_real_upperConj {σ τ : ℝ≥0 → ℝ≥0} {t : ℝ≥0}
    (h0 : 0 ≤ upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t)
    (htop : upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t < ⊤) :
    (upperConj σ τ t : ℝ) = (upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t).toReal := by
  simpa using congrArg EReal.toReal (coe_upperConj h0 htop)

lemma sub_le_upperConj_real {σ τ : ℝ≥0 → ℝ≥0} {t : ℝ≥0} (ht : 0 < t)
    (htop : upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t < ⊤) (s : ℝ≥0) :
    (σ s : ℝ) - (τ (s / t) : ℝ) ≤ (upperConj σ τ t : ℝ) := by
  have hle : (((σ s : ℝ) - (τ (s / t) : ℝ) : ℝ) : EReal) ≤
      ((upperConjEReal (fun u ↦ σ u) (fun u ↦ τ u) t).toReal : EReal) := by
    rw [EReal.coe_toReal htop.ne (upperConjEReal_ne_bot σ τ t)]
    simpa using le_upperConjEReal (fun u ↦ (σ u : ℝ≥0∞)) (fun u ↦ (τ u : ℝ≥0∞)) ht s
  exact (EReal.coe_le_coe_iff.1 hle).trans (Real.le_coe_toNNReal _)

lemma upperConj_le_of_forall {σ τ : ℝ≥0 → ℝ≥0} {t : ℝ≥0} (ht : 0 < t) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s : ℝ≥0, (σ s : ℝ) - (τ (s / t) : ℝ) ≤ C) : (upperConj σ τ t : ℝ) ≤ C := by
  have hle : upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t ≤ (C : EReal) := by
    rw [upperConjEReal_pos _ _ ht]; exact iSup_le fun s ↦ by simpa using EReal.coe_le_coe (hbound s)
  have htoReal : (upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t).toReal ≤ C :=
    EReal.toReal_le_toReal hle (upperConjEReal_ne_bot σ τ t) (EReal.coe_ne_top C)
  rw [upperConj_def]; rcases le_total 0 (upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t).toReal
    with h | h <;> [rwa [Real.coe_toNNReal _ h]; rwa [Real.toNNReal_of_nonpos h, NNReal.coe_zero]]

/-! ### Basic properties & nonnegativity (`widehatproplemma`, `uppertransformnonnegative`) -/

lemma monotone_upperConjEReal {σ τ : ℝ≥0 → ℝ≥0∞} (hτ : Monotone τ) :
    Monotone (upperConjEReal σ τ) := by
  intro t₁ t₂ ht; rcases eq_or_ne t₁ 0 with rfl | ht₁
  · rcases eq_or_ne t₂ 0 with rfl | ht₂; · exact le_rfl
    · simpa [upperConjEReal_zero] using le_upperConjEReal σ τ (pos_iff_ne_zero.2 ht₂) 0
  · have ht₁' : 0 < t₁ := pos_iff_ne_zero.2 ht₁
    rw [upperConjEReal_pos σ τ ht₁', upperConjEReal_pos σ τ (ht₁'.trans_le ht)]
    exact iSup_le fun s ↦ (erealDiff_anti_right (hτ (div_le_div_of_nonneg_left zero_le ht₁'
      ht))).trans (le_iSup (fun s ↦ erealDiff (σ s) (τ (s / t₂))) s)

lemma monotone_upperConj {σ τ : ℝ≥0 → ℝ≥0} (hτ : Monotone τ) (hwd : IsUpperConjWellDef σ τ) :
    Monotone (upperConj σ τ) := by
  intro t₁ t₂ ht
  have hmono := monotone_upperConjEReal (σ := fun s ↦ (σ s : ℝ≥0∞))
    (ENNReal.coe_strictMono.monotone.comp hτ) ht
  have hlt_top₂ : upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t₂ < ⊤ := by
    rcases eq_or_ne t₂ 0 with rfl | ht₂
    · rw [upperConjEReal_zero, erealDiff_coe]; exact EReal.coe_lt_top _
    · exact (isUpperConjWellDef_iff _ _).1 hwd t₂ (pos_iff_ne_zero.2 ht₂)
  exact Real.toNNReal_le_toNNReal
    (EReal.toReal_le_toReal hmono (upperConjEReal_ne_bot σ τ t₁) hlt_top₂.ne)

lemma upperConjEReal_mul_ge (σ τ : ℝ≥0 → ℝ≥0∞) {t u : ℝ≥0} (ht : 0 < t) (hu : 0 < u) :
    max (erealDiff (σ t) (τ u⁻¹)) (erealDiff (σ u) (τ t⁻¹)) ≤ upperConjEReal σ τ (t * u) := by
  have htu : 0 < t * u := mul_pos ht hu; refine max_le ?_ ?_
  · simpa [div_mul_cancel_left₀ ht.ne', one_div] using le_upperConjEReal σ τ htu t
  · simpa [mul_comm t u, div_mul_cancel_left₀ hu.ne', one_div] using le_upperConjEReal σ τ htu u

lemma upperConj_mul_ge {σ τ : ℝ≥0 → ℝ≥0} {t u : ℝ≥0} (ht : 0 < t) (hu : 0 < u)
    (hfin : upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) (t * u) < ⊤) :
    max (σ t - τ u⁻¹) (σ u - τ t⁻¹) ≤ upperConj σ τ (t * u) := by
  have htu : 0 < t * u := mul_pos ht hu
  have h1 : (σ t : ℝ) - (τ u⁻¹ : ℝ) ≤ (upperConj σ τ (t * u) : ℝ) := by
    simpa [div_mul_cancel_left₀ ht.ne'] using sub_le_upperConj_real htu hfin t
  have h2 : (σ u : ℝ) - (τ t⁻¹ : ℝ) ≤ (upperConj σ τ (t * u) : ℝ) := by
    simpa [mul_comm t u, div_mul_cancel_left₀ hu.ne', one_div] using
      sub_le_upperConj_real htu hfin u
  refine max_le (tsub_le_iff_right.2 ?_) (tsub_le_iff_right.2 ?_) <;>
    [rw [← NNReal.coe_le_coe, NNReal.coe_add]; rw [← NNReal.coe_le_coe, NNReal.coe_add]] <;>
    linarith

lemma upperConj_mul_ge_real {σ τ : ℝ≥0 → ℝ≥0} {t u : ℝ≥0} (ht : 0 < t) (hu : 0 < u)
    (hfin : upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) (t * u) < ⊤) :
    max ((σ t : ℝ) - (τ u⁻¹ : ℝ)) ((σ u : ℝ) - (τ t⁻¹ : ℝ)) ≤ (upperConj σ τ (t * u) : ℝ) := by
  have htu : 0 < t * u := mul_pos ht hu; refine max_le ?_ ?_
  · simpa [div_mul_cancel_left₀ ht.ne'] using sub_le_upperConj_real htu hfin t
  · simpa [mul_comm t u, div_mul_cancel_left₀ hu.ne', one_div] using
      sub_le_upperConj_real htu hfin u

lemma tendsto_upperConjEReal_atTop {σ : ℝ≥0 → ℝ≥0} (τ : ℝ≥0 → ℝ≥0) (hσ : IsWeightFun σ) :
    Tendsto (upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s)) atTop (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]; intro b
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0),
    hσ.tendsto_coe_real_atTop.eventually_gt_atTop (b + (τ 1 : ℝ))] with t ht1 hσt
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have h1 : (((σ t : ℝ) - (τ 1 : ℝ) : ℝ) : EReal) ≤
      upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t := by
    simpa [div_self ht0.ne'] using
      le_upperConjEReal (fun s ↦ (σ s : ℝ≥0∞)) (fun s ↦ (τ s : ℝ≥0∞)) ht0 t
  exact (EReal.coe_lt_coe (by linarith)).trans_le h1

lemma weightPreceq_upperConj {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    (hwd : IsUpperConjWellDef σ τ) : WeightPreceq (upperConj σ τ) σ := by
  rw [weightPreceq_iff]; refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0),
    hσ.tendsto_coe_real_atTop.eventually_ge_atTop (2 * (τ 1 : ℝ))] with t ht1 hσt
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hsub : (σ t : ℝ) - (τ 1 : ℝ) ≤ (upperConj σ τ t : ℝ) := by
    simpa [div_self ht0.ne'] using
      sub_le_upperConj_real ht0 ((isUpperConjWellDef_iff _ _).1 hwd t ht0) t
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.norm_of_nonneg (NNReal.coe_nonneg _)]
  linarith

lemma upperConjEReal_zero_of_zero {σ τ : ℝ≥0 → ℝ≥0} (hτ0 : τ 0 = 0) :
    upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) 0 = ((σ 0 : ℝ) : EReal) := by
  simp [upperConjEReal_zero, hτ0, EReal.coe_nnreal_eq_coe_real]

lemma upperConjEReal_nonneg_of_zero {σ τ : ℝ≥0 → ℝ≥0} (hτ0 : τ 0 = 0) (t : ℝ≥0) :
    0 ≤ upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [upperConjEReal_zero_of_zero hτ0]; exact EReal.coe_nonneg.2 (NNReal.coe_nonneg _)
  · calc (0 : EReal) ≤ ((σ 0 : ℝ) : EReal) := EReal.coe_nonneg.2 (NNReal.coe_nonneg _)
      _ = erealDiff (σ 0 : ℝ≥0∞) (τ (0 / t) : ℝ≥0∞) := by simp [hτ0, EReal.coe_nnreal_eq_coe_real]
      _ ≤ upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t :=
          le_upperConjEReal (fun s ↦ (σ s : ℝ≥0∞)) (fun s ↦ (τ s : ℝ≥0∞)) (pos_iff_ne_zero.2 ht) 0

lemma isWeightFun_upperConj {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (_hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ) : IsWeightFun (upperConj σ τ) := by
  refine ⟨monotone_upperConj hτ.monotone hwd, tendsto_atTop.2 fun b ↦ ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0),
    hσ.tendsto_coe_real_atTop.eventually_ge_atTop ((b : ℝ) + (τ 1 : ℝ))] with t ht0 hσt
  have hsub : (σ t : ℝ) - (τ 1 : ℝ) ≤ (upperConj σ τ t : ℝ) := by
    simpa [div_self ht0.ne'] using
      sub_le_upperConj_real ht0 ((isUpperConjWellDef_iff _ _).1 hwd t ht0) t
  rw [← NNReal.coe_le_coe]; linarith

lemma isWeightFun_sq : IsWeightFun (fun t : ℝ≥0 ↦ t ^ 2) := by
  refine ⟨fun _ _ ht ↦ pow_le_pow_left₀ zero_le ht 2, tendsto_atTop.2 fun b ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (max b 1)] with t ht
  have h1 : (1 : ℝ≥0) ≤ t := (le_max_right b 1).trans ht
  exact ((le_max_left b 1).trans ht).trans
    (by simpa [sq] using mul_le_mul_of_nonneg_right h1 zero_le)

lemma isWeightFun_id : IsWeightFun (id : ℝ≥0 → ℝ≥0) := ⟨fun _ _ ht ↦ ht, tendsto_id⟩
lemma upperConjEReal_sq_id_zero : upperConjEReal (fun s : ℝ≥0 ↦ ((s ^ 2 : ℝ≥0) : ℝ≥0∞))
    (fun s : ℝ≥0 ↦ (s : ℝ≥0∞)) 0 = 0 := by simp [upperConjEReal_zero]

lemma upperConjEReal_sq_id_eq_top {t : ℝ≥0} (ht : 0 < t) :
    upperConjEReal (fun s : ℝ≥0 ↦ ((s ^ 2 : ℝ≥0) : ℝ≥0∞)) (fun s : ℝ≥0 ↦ (s : ℝ≥0∞)) t = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]; intro M
  set s : ℝ≥0 := Real.toNNReal (max 1 ((t : ℝ)⁻¹ + max M 0 + 1))
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := (le_max_left _ _).trans (Real.le_coe_toNNReal _)
  have hs2 : (t : ℝ)⁻¹ + max M 0 + 1 ≤ (s : ℝ) := (le_max_right _ _).trans (Real.le_coe_toNNReal _)
  have hdiff : M < ((s ^ 2 : ℝ≥0) : ℝ) - ((s / t : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_pow, NNReal.coe_div, div_eq_mul_inv, mul_comm (s : ℝ) (t : ℝ)⁻¹]
    have hfac : (s : ℝ) ^ 2 - (t : ℝ)⁻¹ * (s : ℝ) = (s : ℝ) * ((s : ℝ) - (t : ℝ)⁻¹) := by ring
    nlinarith [le_max_left M 0, le_max_right M 0]
  have hle := le_upperConjEReal (fun u : ℝ≥0 ↦ ((u ^ 2 : ℝ≥0) : ℝ≥0∞))
    (fun u : ℝ≥0 ↦ (u : ℝ≥0∞)) ht s
  rw [erealDiff_coe] at hle; exact (EReal.coe_lt_coe hdiff).trans_le hle

/-! ### Well-definedness criteria, slow variation, and `logPlus` (Section 4.2) -/

private lemma ennreal_le_one_of_forall_pos_add {x : ℝ≥0∞}
    (hx : ∀ ε : ℝ, 0 < ε → x ≤ ENNReal.ofReal (1 + ε)) : x ≤ 1 := by
  by_contra hlt; push Not at hlt
  rcases eq_or_ne x ⊤ with rfl | hx_ne
  · exact not_top_lt ((hx 1 one_pos).trans_lt ENNReal.ofReal_lt_top)
  · have hx1 : 1 < x.toReal := by simpa using ENNReal.toReal_strict_mono hx_ne hlt
    set ε := (x.toReal - 1) / 2
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx ε (by dsimp only [ε]; linarith))
    rw [ENNReal.toReal_ofReal (by dsimp only [ε]; linarith)] at hle; dsimp only [ε] at hle; linarith

lemma uppertransformfinite_i_imp_ii {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    {t₀ : ℝ≥0∞} (_ht₀ : 0 < t₀)
    (hsub : ⨆ t : {t : ℝ≥0 // 0 < t ∧ (t : ℝ≥0∞) < t₀},
      Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (τ u : ℝ))) atTop < 1) :
    IsUpperConjWellDefOn σ τ t₀ := by
  rw [isUpperConjWellDefOn_iff_exists]; intro t ht htt₀
  have hlim : Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t * u) : ℝ) / (τ u : ℝ))) atTop <
      1 := (le_iSup (fun x : {t : ℝ≥0 // 0 < t ∧ (t : ℝ≥0∞) < t₀} ↦
    Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (x.1 * u) : ℝ) / (τ u : ℝ))) atTop)
    ⟨t, ht, htt₀⟩).trans_lt hsub
  obtain ⟨U, hU⟩ := eventually_atTop.1
    ((Filter.eventually_lt_of_limsup_lt hlim).and hτ.eventually_pos)
  refine ⟨max (σ (t * U) : ℝ) 1, zero_lt_one.trans_le (le_max_right _ _), fun s ↦ ?_⟩
  set u := s / t; rw [← mul_div_cancel₀ s ht.ne']; rcases le_total u U with hu | hu
  · exact (sub_le_self _ (NNReal.coe_nonneg _)).trans
      ((NNReal.coe_le_coe.2 (hσ.monotone (mul_le_mul_of_nonneg_left hu zero_le))).trans
        (le_max_left _ _))
  · obtain ⟨hdiv, hτpos⟩ := hU u hu
    have hdivR : (σ (t * u) : ℝ) / (τ u : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one] at hdiv; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).1 hdiv
    exact (sub_nonpos.2 ((div_lt_one (NNReal.coe_pos.2 hτpos)).1 hdivR).le).trans (by positivity)

lemma uppertransformfinite_ii_imp_iii {σ τ : ℝ≥0 → ℝ≥0} (hτ : IsWeightFun τ) {t₀ : ℝ≥0∞}
    (_ht₀ : 0 < t₀) (hwd : IsUpperConjWellDefOn σ τ t₀) :
    ⨆ t : {t : ℝ≥0 // 0 < t ∧ (t : ℝ≥0∞) < t₀},
      Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (τ u : ℝ))) atTop ≤ 1 := by
  refine iSup_le fun ⟨t, ht, htt₀⟩ ↦ ennreal_le_one_of_forall_pos_add fun ε hε ↦ ?_
  obtain ⟨D, _, hD⟩ := (isUpperConjWellDefOn_iff_exists σ τ t₀).1 hwd t ht htt₀
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hτ.eventually_pos,
    hτ.tendsto_coe_real_atTop.eventually_ge_atTop (D / ε)] with u hτpos hτge
  have hσle : (σ (t * u) : ℝ) ≤ (τ u : ℝ) + D := by
    have := hD (t * u); rwa [mul_div_cancel_left₀ u ht.ne', sub_le_iff_le_add'] at this
  have hDle : D ≤ ε * (τ u : ℝ) := by linarith [(div_le_iff₀ hε).1 hτge]
  apply ENNReal.ofReal_le_ofReal; rw [div_le_iff₀ (NNReal.coe_pos.2 hτpos)]; linarith

lemma IsSubordinate.isUpperConjWellDef {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    (hτ : IsWeightFun τ) (hsub : IsSubordinate σ τ) : IsUpperConjWellDef σ τ :=
  uppertransformfinite_i_imp_ii hσ hτ bot_lt_top ((isSubordinate_iff_iSup_top σ τ).1 hsub)

lemma IsUpperConjWellDef.iSup_limsup_le_one {σ τ : ℝ≥0 → ℝ≥0} (hτ : IsWeightFun τ)
    (hwd : IsUpperConjWellDef σ τ) :
    ⨆ t : {t : ℝ≥0 // 0 < t},
      Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (τ u : ℝ))) atTop ≤ 1 :=
  iSup_le fun ⟨t, ht⟩ ↦ (le_iSup (fun x : {t : ℝ≥0 // 0 < t ∧ (t : ℝ≥0∞) < ⊤} ↦
    Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (x.1 * u) : ℝ) / (τ u : ℝ))) atTop)
    ⟨t, ht, ENNReal.coe_lt_top⟩).trans (uppertransformfinite_ii_imp_iii hτ bot_lt_top hwd)

lemma uppertransformfinite_iv {σ τ : ℝ≥0 → ℝ≥0} (hτ : IsWeightFun τ) {t₀ : ℝ≥0} (ht₀ : 0 < t₀)
    (hlim : 1 < Filter.liminf (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t₀ * u) : ℝ) / (τ u : ℝ))) atTop) :
    ∀ t : ℝ≥0, t₀ ≤ t → upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t = ⊤ := by
  set L := Filter.liminf (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t₀ * u) : ℝ) / (τ u : ℝ))) atTop
  set b : ℝ := if L = ⊤ then 2 else (1 + L.toReal) / 2
  have hb1 : 1 < b := by
    by_cases hL : L = ⊤ <;> [simp [b, hL];
      have h1L : 1 < L.toReal := by simpa using ENNReal.toReal_strict_mono hL hlim]
    simp [b, hL]; linarith
  have hbL : ENNReal.ofReal b < L := by
    by_cases hL : L = ⊤ <;> [simp [b, hL];
      have h1L : 1 < L.toReal := by simpa using ENNReal.toReal_strict_mono hL hlim]
    rw [← ENNReal.ofReal_toReal hL]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans h1L)).2 (by simp [b, hL]; linarith)
  have ht₀_top : upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t₀ = ⊤ := by
    rw [EReal.eq_top_iff_forall_lt]; intro M
    obtain ⟨u, hlt, hτpos, hM⟩ := ((Filter.eventually_lt_of_lt_liminf hbL).and
      (hτ.eventually_pos.and
        (hτ.tendsto_coe_real_atTop.eventually_gt_atTop (M / (b - 1))))).exists
    have hbdiv : b < (σ (t₀ * u) : ℝ) / (τ u : ℝ) := by
      by_contra hle; push Not at hle; exact not_le_of_gt hlt (ENNReal.ofReal_le_ofReal hle)
    have hmul := (lt_div_iff₀ (NNReal.coe_pos.2 hτpos)).1 hbdiv
    have hMlt := (div_lt_iff₀ (sub_pos.2 hb1)).1 hM
    have hdiff : M < (σ (t₀ * u) : ℝ) - (τ ((t₀ * u) / t₀) : ℝ) := by
      rw [mul_div_cancel_left₀ u ht₀.ne']; linarith
    have hle := le_upperConjEReal (fun s ↦ (σ s : ℝ≥0∞)) (fun s ↦ (τ s : ℝ≥0∞)) ht₀ (t₀ * u)
    rw [erealDiff_coe] at hle; exact (EReal.coe_lt_coe hdiff).trans_le hle
  intro t ht
  exact top_le_iff.1 (ht₀_top ▸ monotone_upperConjEReal (σ := fun s ↦ (σ s : ℝ≥0∞))
    (ENNReal.coe_strictMono.monotone.comp hτ.monotone) ht)

lemma uppertransformfinite_iv_exists {σ τ : ℝ≥0 → ℝ≥0} (hτ : IsWeightFun τ)
    (h : ∃ t₀ : ℝ≥0, 0 < t₀ ∧
      1 < Filter.liminf (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t₀ * u) : ℝ) / (τ u : ℝ))) atTop) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧
      ∀ t : ℝ≥0, t₀ ≤ t → upperConjEReal (fun s ↦ σ s) (fun s ↦ τ s) t = ⊤ :=
  let ⟨t₀, ht₀, hlim⟩ := h; ⟨t₀, ht₀, uppertransformfinite_iv hτ ht₀ hlim⟩

lemma iSup_limsup_ratio_le_one_of_le_one {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) :
    ⨆ t : {t : ℝ≥0 // 0 < t ∧ t ≤ 1},
      Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (σ u : ℝ))) atTop ≤ 1 := by
  refine iSup_le fun ⟨t, _, ht1⟩ ↦ Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hσ.eventually_pos] with u hσpos; rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((div_le_one (NNReal.coe_pos.2 hσpos)).2
    (NNReal.coe_le_coe.2 (hσ.monotone (by simpa using mul_le_mul_of_nonneg_right ht1 zero_le))))

lemma not_iSup_limsup_ratio_lt_one_of_one_lt {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    {t₀ : ℝ≥0∞} (ht₀ : 1 < t₀) :
    ¬ (⨆ t : {t : ℝ≥0 // 0 < t ∧ (t : ℝ≥0∞) < t₀},
      Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (σ u : ℝ))) atTop < 1) := by
  intro hlt
  have hex : ∃ t : ℝ≥0, 1 < t ∧ (t : ℝ≥0∞) < t₀ := by
    rcases eq_or_ne t₀ ⊤ with rfl | ht₀_ne; · exact ⟨2, one_lt_two, ENNReal.coe_lt_top⟩
    · have h1 : (1 : ℝ≥0) < t₀.toNNReal := by
        rwa [← ENNReal.coe_lt_coe, ENNReal.coe_one, ENNReal.coe_toNNReal ht₀_ne]
      have h1R : (1 : ℝ) < (t₀.toNNReal : ℝ) := NNReal.coe_lt_coe.2 h1
      have htt₀ : ((1 + t₀.toNNReal) / 2 : ℝ≥0) < t₀.toNNReal := by
        rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, NNReal.coe_ofNat]
        linarith
      refine ⟨(1 + t₀.toNNReal) / 2, ?_, (ENNReal.coe_lt_coe.2 htt₀).trans_eq
        (ENNReal.coe_toNNReal ht₀_ne)⟩
      rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, NNReal.coe_ofNat]
      linarith
  obtain ⟨t, ht1, htt₀⟩ := hex
  have hev : ∀ᶠ u : ℝ≥0 in atTop,
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((σ (t * u) : ℝ) / (σ u : ℝ)) := by
    filter_upwards [hσ.eventually_pos] with u hσpos; rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div (NNReal.coe_pos.2 hσpos)).2 (NNReal.coe_le_coe.2
      (hσ.monotone (by simpa using mul_le_mul_of_nonneg_right ht1.le zero_le))))
  have h1le := Filter.le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)
  exact not_lt_of_ge (h1le.trans (le_iSup (fun x : {t : ℝ≥0 // 0 < t ∧ (t : ℝ≥0∞) < t₀} ↦
    Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (x.1 * u) : ℝ) / (σ u : ℝ))) atTop)
    ⟨t, zero_lt_one.trans ht1, htt₀⟩)) hlt

lemma not_isSubordinate_self {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) : ¬ IsSubordinate σ σ := by
  rw [isSubordinate_iff_iSup_top]
  exact not_iSup_limsup_ratio_lt_one_of_one_lt hσ ENNReal.one_lt_top

lemma iSup_limsup_ratio_le_one_iff_isSlowlyVaryingWeight {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) :
    ⨆ t : {t : ℝ≥0 // 0 < t}, Filter.limsup
        (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (σ u : ℝ))) atTop ≤ 1 ↔
      IsSlowlyVaryingWeight σ := by
  constructor
  · intro hsup t ht
    have hge_one : ∀ r : ℝ≥0, 1 ≤ r →
        Tendsto (fun u : ℝ≥0 ↦ (σ (r * u) : ℝ) / (σ u : ℝ)) atTop (𝓝 1) := by
      intro r hr1
      have hlimsup := (le_iSup (fun x : {t : ℝ≥0 // 0 < t} ↦ Filter.limsup (fun u : ℝ≥0 ↦
        ENNReal.ofReal ((σ (x.1 * u) : ℝ) / (σ u : ℝ))) atTop) ⟨r, zero_lt_one.trans_le hr1⟩).trans
        hsup
      have h1liminf : (1 : ℝ≥0∞) ≤ Filter.liminf
          (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (r * u) : ℝ) / (σ u : ℝ))) atTop := by
        refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [hσ.eventually_pos] with u hσpos; rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((one_le_div (NNReal.coe_pos.2 hσpos)).2
          (NNReal.coe_le_coe.2
            (hσ.monotone (by simpa using mul_le_mul_of_nonneg_right hr1 zero_le))))
      refine ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
        (tendsto_of_le_liminf_of_limsup_le h1liminf hlimsup)).congr'
        (Eventually.of_forall fun u ↦ ?_)
      simp [ENNReal.toReal_ofReal (div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
    rcases le_or_gt 1 t with ht1 | ht1; · exact hge_one t ht1
    · have hcomp := ((hge_one t⁻¹ ((one_le_inv₀ ht).2 ht1.le)).comp
        (tendsto_id.const_mul_atTop ht)).inv₀ one_ne_zero
      simp only [inv_one] at hcomp; refine hcomp.congr' (Eventually.of_forall fun u ↦ ?_)
      simp only [Function.comp_apply, id_eq, inv_div, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  · intro hsv; refine iSup_le fun ⟨t, ht⟩ ↦ ?_
    have htend : Tendsto (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t * u) : ℝ) / (σ u : ℝ))) atTop
        (𝓝 1) := by simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal (hsv t ht)
    rw [htend.limsup_eq]

lemma isSlowlyVaryingWeight_of_isUpperConjWellDef_self {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    (hwd : IsUpperConjWellDef σ σ) : IsSlowlyVaryingWeight σ :=
  (iSup_limsup_ratio_le_one_iff_isSlowlyVaryingWeight hσ).1 (hwd.iSup_limsup_le_one hσ)

lemma upperConjEReal_logPlus_self (t : ℝ≥0) :
    upperConjEReal (fun s ↦ logPlus s) (fun s ↦ logPlus s) t = ((logPlus t : ℝ≥0) : EReal) := by
  rcases eq_or_ne t 0 with rfl | ht0; · simp [upperConjEReal_zero]
  have ht : 0 < t := pos_iff_ne_zero.2 ht0
  rw [upperConjEReal_pos _ _ ht, EReal.coe_nnreal_eq_coe_real]
  refine le_antisymm (iSup_le fun s ↦ ?_) ?_
  · simp only [erealDiff_coe, EReal.coe_le_coe_iff]
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [logPlus_eq_zero_of_le_one ht1, NNReal.coe_zero]
      rcases lt_or_ge s 1 with hs1 | hs1
      · rw [logPlus_eq_zero_of_le_one hs1.le, NNReal.coe_zero]
        linarith [NNReal.coe_nonneg (logPlus (s / t))]
      · rw [coe_logPlus_of_one_le hs1, coe_logPlus_of_one_le ((one_le_div ht).2 (ht1.trans hs1)),
          NNReal.coe_div, Real.log_div (by positivity) (NNReal.coe_pos.2 ht).ne']
        linarith [Real.log_nonpos (NNReal.coe_pos.2 ht).le (NNReal.coe_le_coe.2 ht1)]
    · rw [coe_logPlus_of_one_le ht1.le]
      rcases lt_or_ge s 1 with hs1 | hs1
      · rw [logPlus_eq_zero_of_le_one hs1.le, NNReal.coe_zero]
        linarith [Real.log_nonneg (NNReal.coe_le_coe.2 ht1.le), NNReal.coe_nonneg (logPlus (s / t))]
      · rcases lt_or_ge s t with hst | hst
        · rw [coe_logPlus_of_one_le hs1, logPlus_eq_zero_of_le_one ((div_le_one ht).2 hst.le),
            NNReal.coe_zero, sub_zero]
          exact Real.log_le_log (by positivity) (NNReal.coe_le_coe.2 hst.le)
        · rw [coe_logPlus_of_one_le hs1, coe_logPlus_of_one_le ((one_le_div ht).2 hst),
            NNReal.coe_div, Real.log_div (by positivity) (NNReal.coe_pos.2 ht).ne']
          linarith
  · have hle := le_iSup (fun s : ℝ≥0 ↦ erealDiff (logPlus s : ℝ≥0∞) (logPlus (s / t) : ℝ≥0∞)) t
    simpa [div_self ht.ne', logPlus_eq_zero_of_le_one le_rfl,
      EReal.coe_nnreal_eq_coe_real] using hle

lemma upperConj_logPlus_self : upperConj logPlus logPlus = logPlus := by
  funext t; rw [upperConj_def, upperConjEReal_logPlus_self, EReal.coe_nnreal_eq_coe_real,
    EReal.toReal_coe, Real.toNNReal_coe]
lemma isUpperConjWellDef_logPlus_self : IsUpperConjWellDef logPlus logPlus := by
  rw [isUpperConjWellDef_iff]; intro t _; rw [upperConjEReal_logPlus_self]
  exact EReal.coe_nnreal_lt_top _
lemma not_isSubordinate_logPlus_self : ¬ IsSubordinate logPlus logPlus :=
  not_isSubordinate_self isWeightFun_logPlus

/-! ### Upper Legendre envelope `(upperLegendre)` and `(upperLegendregeneral)` -/

/-- Upper Legendre envelope `h⋆(t) = sup_{s ≥ 0} {h(s) - t s}` on `t ∈ [0, +∞]`, with
`h⋆(+∞) = h(0)`. -/
noncomputable def upperLegendre (h : ℝ≥0 → ℝ≥0) (t : ℝ≥0∞) : EReal :=
  if t = ⊤ then ((h 0 : ℝ≥0∞) : EReal) else ⨆ s : ℝ≥0, ((h s : ℝ) - t.toReal * (s : ℝ) : EReal)

lemma upperLegendre_def (h : ℝ≥0 → ℝ≥0) (t : ℝ≥0∞) : upperLegendre h t =
    if t = ⊤ then ((h 0 : ℝ≥0∞) : EReal)
    else ⨆ s : ℝ≥0, ((h s : ℝ) - t.toReal * (s : ℝ) : EReal) := rfl
@[simp, grind =] lemma upperLegendre_top (h : ℝ≥0 → ℝ≥0) :
    upperLegendre h ⊤ = ((h 0 : ℝ≥0∞) : EReal) := ite_eq_left rfl
lemma upperLegendre_ne_top (h : ℝ≥0 → ℝ≥0) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    upperLegendre h t = ⨆ s : ℝ≥0, ((h s : ℝ) - t.toReal * (s : ℝ) : EReal) := ite_eq_right ht
lemma upperLegendre_coe (h : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : upperLegendre h t =
    ⨆ s : ℝ≥0, ((h s : ℝ) - (t : ℝ) * (s : ℝ) : EReal) := by simp [upperLegendre_ne_top]

lemma upperLegendre_eq_iSup_erealDiff (h : ℝ≥0 → ℝ≥0) (t : ℝ≥0∞) :
    upperLegendre h t = ⨆ s : ℝ≥0, erealDiff (h s)
      (if t = ⊤ then (if s = 0 then 0 else ⊤) else ENNReal.ofReal (t.toReal * (s : ℝ))) := by
  by_cases ht : t = ⊤
  · subst ht; rw [upperLegendre_top]; refine le_antisymm ?_ (iSup_le fun s ↦ ?_)
    · simpa using le_iSup (fun s : ℝ≥0 ↦ erealDiff (h s) (if s = 0 then 0 else ⊤)) 0
    · by_cases hs : s = 0 <;> simp [hs]
  · rw [upperLegendre_ne_top h ht]; congr 1; funext s
    have hnonneg : 0 ≤ t.toReal * (s : ℝ) := mul_nonneg ENNReal.toReal_nonneg (NNReal.coe_nonneg _)
    simp only [ht, ↓reduceIte, erealDiff, ENNReal.coe_ne_top, ENNReal.ofReal_ne_top, false_and,
      ENNReal.toReal_ofReal hnonneg]; simp

/-- Inversion of the variable on `ℝ≥0∞`: `f^ι(t) = f(t⁻¹)` (so `0⁻¹ = ⊤` and `⊤⁻¹ = 0`). -/
noncomputable def weightInvENN {β : Type*} (f : ℝ≥0∞ → β) (t : ℝ≥0∞) : β := f t⁻¹
lemma weightInvENN_def {β : Type*} (f : ℝ≥0∞ → β) (t : ℝ≥0∞) : weightInvENN f t = f t⁻¹ := rfl
@[simp, grind =] lemma weightInvENN_apply {β : Type*} (f : ℝ≥0∞ → β) (t : ℝ≥0∞) :
    weightInvENN f t = f t⁻¹ := rfl
lemma weightInvENN_zero {β : Type*} (f : ℝ≥0∞ → β) : weightInvENN f 0 = f ⊤ := by simp
lemma weightInvENN_top {β : Type*} (f : ℝ≥0∞ → β) : weightInvENN f ⊤ = f 0 := by simp

/-- Power-root substitution on `ℝ≥0∞`: `f^{1/α}(t) = f(t^{1/α})`. -/
noncomputable def weightRpowENN {β : Type*} (f : ℝ≥0∞ → β) (α : ℝ) (t : ℝ≥0∞) : β := f (t ^ (1 / α))
lemma weightRpowENN_def {β : Type*} (f : ℝ≥0∞ → β) (α : ℝ) (t : ℝ≥0∞) :
    weightRpowENN f α t = f (t ^ (1 / α)) := rfl
@[simp, grind =] lemma weightRpowENN_apply {β : Type*} (f : ℝ≥0∞ → β) (α : ℝ) (t : ℝ≥0∞) :
    weightRpowENN f α t = f (t ^ (1 / α)) := rfl

lemma upperConjEReal_id (σ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) :
    upperConjEReal (fun s ↦ σ s) (fun s ↦ s) t = weightInvENN (upperLegendre σ) (t : ℝ≥0∞) := by
  rcases eq_or_ne t 0 with rfl | ht0; · simp [upperConjEReal_zero]
  · rw [upperConjEReal_pos _ _ (pos_iff_ne_zero.2 ht0), weightInvENN_apply,
      ← ENNReal.coe_inv ht0, upperLegendre_coe]
    congr 1; funext s; rw [div_eq_inv_mul, erealDiff_coe]; simp [NNReal.coe_mul]

lemma upperConjEReal_idRpow (σ : ℝ≥0 → ℝ≥0) {α : ℝ} (hα : 0 < α) (t : ℝ≥0) :
    upperConjEReal (fun s ↦ σ s) (fun s ↦ idRpow α s) t =
      weightRpowENN (weightInvENN (upperLegendre (weightPow σ α))) α (t : ℝ≥0∞) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [upperConjEReal_zero, idRpow_zero hα, ENNReal.coe_zero, erealDiff_zero_right,
      weightRpowENN_apply, ENNReal.zero_rpow_of_pos (one_div_pos.2 hα),
      weightInvENN_zero, upperLegendre_top, weightPow_apply, NNReal.zero_rpow hα.ne']
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    rw [upperConjEReal_pos _ _ ht, weightRpowENN_apply, weightInvENN_apply,
      ← ENNReal.coe_rpow_of_ne_zero ht.ne' (1 / α),
      ← ENNReal.coe_inv (NNReal.rpow_pos ht).ne', upperLegendre_coe]
    let e := (NNReal.orderIsoRpow α hα).toEquiv; rw [← e.iSup_comp]
    congr 1; funext u
    change erealDiff (σ (u ^ α)) (idRpow α (u ^ α / t)) =
      ((weightPow σ α u : ℝ) - ((t ^ (1 / α))⁻¹ : ℝ≥0) * (u : ℝ) : EReal)
    rw [weightPow_apply, erealDiff_coe, idRpow_apply, NNReal.div_rpow, one_div,
      NNReal.rpow_rpow_inv hα.ne', div_eq_inv_mul]
    simp [EReal.coe_sub, EReal.coe_mul, EReal.coe_nnreal_eq_coe_real, NNReal.coe_mul,
      NNReal.coe_inv, NNReal.coe_rpow]

lemma upperConj_idRpow (σ : ℝ≥0 → ℝ≥0) {α : ℝ} (hα : 0 < α) : upperConj σ (idRpow α) =
    weightRpow (fun u : ℝ≥0 ↦ (weightInvENN (upperLegendre (weightPow σ α)) u).toReal.toNNReal)
      α := by
  funext t; rw [upperConj_def, upperConjEReal_idRpow σ hα t, weightRpow_apply, weightRpowENN_apply,
    ENNReal.coe_rpow_of_nonneg _ (one_div_pos.2 hα).le]

/-! ### Characterizations for `idRpow` and under `(ω₁)` / `(ω₆)` -/

lemma uppertransformfinitecor_tfae {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) {α : ℝ} (hα : 0 < α) :
    List.TFAE
      [ ∀ t : ℝ≥0, 0 < t →
          Tendsto (fun u : ℝ≥0 ↦ (σ (t * u) : ℝ) / (idRpow α u : ℝ)) atTop (𝓝 0),
        IsUpperConjWellDef σ (idRpow α),
        ⨆ t : {t : ℝ≥0 // 0 < t},
          Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (idRpow α u : ℝ)))
            atTop ≤ 1,
        WeightTriangle (idRpow α) σ ] := by
  have hid := isWeightFun_idRpow hα
  have h12 : (∀ t : ℝ≥0, 0 < t →
        Tendsto (fun u : ℝ≥0 ↦ (σ (t * u) : ℝ) / (idRpow α u : ℝ)) atTop (𝓝 0)) →
      IsUpperConjWellDef σ (idRpow α) := by
    intro h; refine IsSubordinate.isUpperConjWellDef hσ hid ?_
    have heq : ∀ t : {t : ℝ≥0 // 0 < t}, Filter.limsup (fun u : ℝ≥0 ↦
        ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (idRpow α u : ℝ))) atTop = 0 := fun t ↦
      (by simpa only [ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal (h t.1 t.2)).limsup_eq)
    simp only [isSubordinate_iff]; rw [iSup_congr fun t ↦ heq t]; simp
  have h23 : IsUpperConjWellDef σ (idRpow α) → ⨆ t : {t : ℝ≥0 // 0 < t},
      Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (idRpow α u : ℝ)))
        atTop ≤ 1 := fun hwd ↦ hwd.iSup_limsup_le_one hid
  have h34 : (⨆ t : {t : ℝ≥0 // 0 < t}, Filter.limsup (fun u : ℝ≥0 ↦
        ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (idRpow α u : ℝ))) atTop ≤ 1) →
      WeightTriangle (idRpow α) σ := by
    intro hsup; rw [weightTriangle_iff_forall_pos hid hσ]; intro c hc
    set t : ℝ≥0 := Real.toNNReal ((2 / c) ^ α) + 1
    have ht0 : 0 < t := add_pos_of_nonneg_of_pos zero_le one_pos
    have htR : 0 < (t : ℝ) := NNReal.coe_pos.2 ht0
    have ht_inv : (t : ℝ) ^ (-(1 / α)) < c / 2 := by
      have ht_gt : (2 / c) ^ α < (t : ℝ) :=
        (Real.le_coe_toNNReal _).trans_lt (by dsimp only [t]; push_cast; linarith)
      have h1 : 2 / c < (t : ℝ) ^ (1 / α) := by
        calc 2 / c = ((2 / c) ^ α) ^ (1 / α) := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα.ne', Real.rpow_one]
          _ < (t : ℝ) ^ (1 / α) := Real.rpow_lt_rpow (by positivity) ht_gt (one_div_pos.2 hα)
      rw [Real.rpow_neg htR.le]
      exact (inv_lt_comm₀ (Real.rpow_pos_of_pos htR (1 / α)) (half_pos hc)).2 (by rwa [inv_div])
    have hlim_lt : Filter.limsup (fun u : ℝ≥0 ↦
        ENNReal.ofReal ((σ (t * u) : ℝ) / (idRpow α u : ℝ))) atTop < 2 :=
      ((le_iSup (fun x : {t : ℝ≥0 // 0 < t} ↦ Filter.limsup (fun u : ℝ≥0 ↦
        ENNReal.ofReal ((σ (x.1 * u) : ℝ) / (idRpow α u : ℝ))) atTop) ⟨t, ht0⟩).trans
        hsup).trans_lt (by norm_num)
    obtain ⟨U, hU⟩ := eventually_atTop.1
      ((Filter.eventually_lt_of_limsup_lt hlim_lt).and (eventually_gt_atTop (0 : ℝ≥0)))
    refine ⟨max (σ (t * U) : ℝ) 1, le_max_right _ _, fun s ↦ ?_⟩
    set u := s / t; have htu : t * u = s := mul_div_cancel₀ s ht0.ne'
    rcases le_total u U with hu | hu
    · have hmono := NNReal.coe_le_coe.2
        (hσ.monotone (mul_le_mul_of_nonneg_left hu (zero_le (a := t))))
      rw [← htu]; exact hmono.trans ((le_max_left _ _).trans
        (le_add_of_nonneg_left (mul_nonneg hc.le (NNReal.coe_nonneg _))))
    · obtain ⟨hlt2, hu0⟩ := hU u hu
      have hid_pos : (0 : ℝ) < (idRpow α u : ℝ) := Real.rpow_pos_of_pos (NNReal.coe_pos.2 hu0) _
      have hdiv2 : (σ (t * u) : ℝ) / (idRpow α u : ℝ) < 2 := by
        rw [← ENNReal.ofReal_ofNat] at hlt2
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 hlt2
      have hle2 : (σ s : ℝ) ≤ 2 * (idRpow α u : ℝ) := by
        rw [← htu]; exact ((div_lt_iff₀ hid_pos).1 hdiv2).le
      have hid_eq : (idRpow α u : ℝ) = (t : ℝ) ^ (-(1 / α)) * (idRpow α s : ℝ) := by
        have hu_eq : (u : ℝ) = (t : ℝ)⁻¹ * (s : ℝ) := by
          dsimp only [u]; rw [NNReal.coe_div, div_eq_inv_mul]
        simp only [idRpow_apply, NNReal.coe_rpow]; rw [hu_eq, Real.mul_rpow (inv_nonneg.2 htR.le)
          (NNReal.coe_nonneg _), Real.inv_rpow htR.le, ← Real.rpow_neg htR.le]
      have htle : 2 * (idRpow α u : ℝ) ≤ c * (idRpow α s : ℝ) := by
        rw [hid_eq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (NNReal.coe_nonneg (idRpow α s))
      exact (hle2.trans htle).trans (le_add_of_nonneg_right (by positivity))
  have h41 : WeightTriangle (idRpow α) σ → ∀ t : ℝ≥0, 0 < t →
      Tendsto (fun u : ℝ≥0 ↦ (σ (t * u) : ℝ) / (idRpow α u : ℝ)) atTop (𝓝 0) := by
    intro htri t ht; rw [Metric.tendsto_atTop]; intro ε hε
    have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht
    have htp : 0 < (t : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos htR _
    obtain ⟨D, _, hD⟩ := (weightTriangle_iff_forall_pos hid hσ).1 htri
      (ε / (2 * (t : ℝ) ^ (1 / α))) (by positivity)
    obtain ⟨U, hU⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℝ≥0)).and
      (hid.tendsto_coe_real_atTop.eventually_gt_atTop (2 * D / ε)))
    refine ⟨U, fun u hu ↦ ?_⟩; obtain ⟨hu0, hge⟩ := hU u hu
    have hid_u : (0 : ℝ) < (idRpow α u : ℝ) := Real.rpow_pos_of_pos (NNReal.coe_pos.2 hu0) _
    have hid_tu : (idRpow α (t * u) : ℝ) = (t : ℝ) ^ (1 / α) * (idRpow α u : ℝ) := by
      simp [idRpow_apply, Real.mul_rpow htR.le (NNReal.coe_pos.2 hu0).le]
    have hbound := hD (t * u); rw [hid_tu, ← mul_assoc, (by field_simp [htp.ne'] :
      (ε / (2 * (t : ℝ) ^ (1 / α))) * (t : ℝ) ^ (1 / α) = ε / 2)] at hbound
    have hDle : D < (ε / 2) * (idRpow α u : ℝ) := by linarith [(div_lt_iff₀ hε).1 hge]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hid_u.le),
      div_lt_iff₀ hid_u]; linarith
  refine List.tfae_of_forall (b := WeightTriangle (idRpow α) σ) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨fun h ↦ h34 (h23 (h12 h)), h41⟩
  · exact ⟨fun h ↦ h34 (h23 h), fun h ↦ h12 (h41 h)⟩
  · exact ⟨h34, fun h ↦ h23 (h12 (h41 h))⟩
  · exact Iff.rfl

lemma isUpperConjWellDef_idRpow_iff_weightTriangle {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    {α : ℝ} (hα : 0 < α) : IsUpperConjWellDef σ (idRpow α) ↔ WeightTriangle (idRpow α) σ :=
  (uppertransformfinitecor_tfae hσ hα).out 2 4

lemma tendsto_div_idRpow_iff_weightTriangle {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    {α : ℝ} (hα : 0 < α) :
    (∀ t : ℝ≥0, 0 < t → Tendsto (fun u : ℝ≥0 ↦ (σ (t * u) : ℝ) / (idRpow α u : ℝ)) atTop (𝓝 0))
      ↔ WeightTriangle (idRpow α) σ := (uppertransformfinitecor_tfae hσ hα).out 1 4

lemma om1om6lemma_i_imp_ii {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (h6 : HasOmega6 σ ∨ HasOmega6 τ) (hlim : ⨆ t : {t : ℝ≥0 // 0 < t},
      Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (τ u : ℝ))) atTop ≤ 1) :
    WeightTriangle τ σ := by
  have hstep : ∀ t : ℝ≥0, 0 < t →
      ∃ D ≥ (1 : ℝ), ∀ u : ℝ≥0, (σ (t * u) : ℝ) ≤ 2 * (τ u : ℝ) + D := by
    intro t ht
    have hlt2 : Filter.limsup (fun u : ℝ≥0 ↦ ENNReal.ofReal ((σ (t * u) : ℝ) / (τ u : ℝ)))
        atTop < 2 := ((le_iSup (fun x : {t : ℝ≥0 // 0 < t} ↦ Filter.limsup (fun u : ℝ≥0 ↦
      ENNReal.ofReal ((σ (x.1 * u) : ℝ) / (τ u : ℝ))) atTop) ⟨t, ht⟩).trans hlim).trans_lt
      (by norm_num)
    obtain ⟨U, hU⟩ := eventually_atTop.1
      ((Filter.eventually_lt_of_limsup_lt hlt2).and hτ.eventually_pos)
    refine ⟨max (σ (t * U) : ℝ) 1, le_max_right _ _, fun u ↦ ?_⟩; rcases le_total u U with hu | hu
    · exact (NNReal.coe_le_coe.2 (hσ.monotone (mul_le_mul_of_nonneg_left hu zero_le))).trans
        ((le_max_left _ _).trans
          (le_add_of_nonneg_left (mul_nonneg (by norm_num) (NNReal.coe_nonneg _))))
    · obtain ⟨hlt, hτpos⟩ := hU u hu; rw [← ENNReal.ofReal_ofNat] at hlt
      exact (((div_lt_iff₀ (NNReal.coe_pos.2 hτpos)).1
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 hlt)).le).trans
        (le_add_of_nonneg_right (by positivity))
  rw [weightTriangle_iff_forall_pos hτ hσ]; intro c hc
  obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop (2 / c) |>.exists
  set n := max m 1; have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hc_ge : 2 / (2 : ℝ) ^ n ≤ c := by
    rw [div_le_iff₀ h2n_pos]
    linarith [(div_le_iff₀ hc).1 (hm.trans (pow_le_pow_right₀ (by norm_num) (le_max_left m 1)))]
  rcases h6 with h6σ | h6τ
  · obtain ⟨H, hH, hσ_iter⟩ := h6σ.iterate hσ.monotone n
    obtain ⟨D, _, hDbound⟩ :=
      hstep (Real.toNNReal H) (Real.toNNReal_pos.2 (zero_lt_one.trans_le hH))
    refine ⟨max ((D + H) / (2 : ℝ) ^ n) 1, le_max_right _ _, fun u ↦ ?_⟩
    have hmul : (2 : ℝ) ^ n * (σ u : ℝ) ≤ 2 * (τ u : ℝ) + (D + H) := by
      linarith [hσ_iter u, hDbound u]
    have hdiv : (σ u : ℝ) ≤ (2 / (2 : ℝ) ^ n) * (τ u : ℝ) + (D + H) / (2 : ℝ) ^ n := by
      have := div_le_div_of_nonneg_right hmul h2n_pos.le
      have hne : (2 : ℝ) ^ n ≠ 0 := h2n_pos.ne'; field_simp [hne] at this ⊢; linarith
    exact hdiv.trans (by gcongr; exact le_max_left _ _)
  · obtain ⟨H, hH, hτ_iter⟩ := h6τ.iterate hτ.monotone n
    have hH0 : (0 : ℝ≥0) < Real.toNNReal H := Real.toNNReal_pos.2 (zero_lt_one.trans_le hH)
    obtain ⟨D, _, hDbound⟩ := hstep (Real.toNNReal H) hH0
    refine ⟨max ((2 * H) / (2 : ℝ) ^ n + D) 1, le_max_right _ _, fun u ↦ ?_⟩
    set v := (Real.toNNReal H)⁻¹ * u
    have hHv : Real.toNNReal H * v = u := by
      dsimp only [v]; rw [← mul_assoc, mul_inv_cancel₀ hH0.ne', one_mul]
    have h1 := hDbound v; rw [hHv] at h1; have h2 := hτ_iter v; rw [hHv] at h2
    have hmul : (2 : ℝ) ^ n * (σ u : ℝ) ≤ 2 * (τ u : ℝ) + 2 * H + (2 : ℝ) ^ n * D := by nlinarith
    have hdiv : (σ u : ℝ) ≤ (2 / (2 : ℝ) ^ n) * (τ u : ℝ) + ((2 * H) / (2 : ℝ) ^ n + D) := by
      have := div_le_div_of_nonneg_right hmul h2n_pos.le
      have hne : (2 : ℝ) ^ n ≠ 0 := h2n_pos.ne'; field_simp [hne] at this ⊢; linarith
    exact hdiv.trans (by gcongr; exact le_max_left _ _)

lemma om1om6lemma_ii_imp_iii {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (h1 : HasOmega1 σ ∨ HasOmega1 τ) (htri : WeightTriangle τ σ) :
    ∀ t : ℝ≥0, 0 < t → Tendsto (fun u : ℝ≥0 ↦ (σ (t * u) : ℝ) / (τ u : ℝ)) atTop (𝓝 0) := by
  intro t _; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ≥0) < 2)).eventually_ge_atTop t |>.exists
  have hex : ∃ C : ℝ, ∀ u : ℝ≥0, (σ (t * u) : ℝ) ≤ (ε / 2) * (τ u : ℝ) + C := by
    rcases h1 with h1σ | h1τ
    · obtain ⟨L, hL, hσ_iter⟩ := h1σ.iterate n; have hL0 : 0 < L := zero_lt_one.trans_le hL
      obtain ⟨D, _, hD⟩ :=
        (weightTriangle_iff_forall_pos hτ hσ).1 htri (ε / (2 * L)) (by positivity)
      refine ⟨L * D + L, fun u ↦ ?_⟩
      have h1 := NNReal.coe_le_coe.2
        (hσ.monotone (mul_le_mul_of_nonneg_right hn (zero_le (a := u))))
      have h2 := hσ_iter u; have h3 := hD u
      have h4 : L * ((ε / (2 * L)) * (τ u : ℝ) + D) + L = (ε / 2) * (τ u : ℝ) + (L * D + L) := by
        field_simp [hL0.ne']; ring
      nlinarith [zero_le_one.trans hL]
    · obtain ⟨L, hL, hτ_iter⟩ := h1τ.iterate n; have hL0 : 0 < L := zero_lt_one.trans_le hL
      obtain ⟨D, _, hD⟩ :=
        (weightTriangle_iff_forall_pos hτ hσ).1 htri (ε / (2 * L)) (by positivity)
      refine ⟨ε / 2 + D, fun u ↦ ?_⟩
      have h1 := NNReal.coe_le_coe.2
        (hσ.monotone (mul_le_mul_of_nonneg_right hn (zero_le (a := u))))
      have h2 := hD (2 ^ n * u); have h3 := hτ_iter u
      have h4 : (ε / (2 * L)) * (L * (τ u : ℝ) + L) + D = (ε / 2) * (τ u : ℝ) + (ε / 2 + D) := by
        field_simp [hL0.ne']; ring
      nlinarith [div_nonneg hε.le (by positivity : 0 ≤ 2 * L)]
  obtain ⟨C, hCbound⟩ := hex; obtain ⟨U, hU⟩ := eventually_atTop.1
    (hτ.eventually_pos.and (hτ.tendsto_coe_real_atTop.eventually_gt_atTop (2 * C / ε)))
  refine ⟨U, fun u hu ↦ ?_⟩; obtain ⟨hτpos, hτge⟩ := hU u hu
  have hτR : (0 : ℝ) < (τ u : ℝ) := NNReal.coe_pos.2 hτpos
  have hCle : C < (ε / 2) * (τ u : ℝ) := by linarith [(div_lt_iff₀ hε).1 hτge]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hτR.le),
    div_lt_iff₀ hτR]; linarith [hCbound u]

lemma om1om6lemma_iii_iSup_eq_zero {σ τ : ℝ≥0 → ℝ≥0}
    (h : ∀ t : ℝ≥0, 0 < t → Tendsto (fun u : ℝ≥0 ↦ (σ (t * u) : ℝ) / (τ u : ℝ)) atTop (𝓝 0)) :
    ⨆ t : {t : ℝ≥0 // 0 < t}, Filter.limsup (fun u : ℝ≥0 ↦
      ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (τ u : ℝ))) atTop = 0 := by
  have heq : ∀ t : {t : ℝ≥0 // 0 < t}, Filter.limsup (fun u : ℝ≥0 ↦
      ENNReal.ofReal ((σ (t.1 * u) : ℝ) / (τ u : ℝ))) atTop = 0 := fun t ↦ by
    simpa only [ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal (h t.1 t.2)).limsup_eq
  simp [heq]

lemma om1om6lemma_iii_isSubordinate {σ τ : ℝ≥0 → ℝ≥0}
    (h : ∀ t : ℝ≥0, 0 < t → Tendsto (fun u : ℝ≥0 ↦ (σ (t * u) : ℝ) / (τ u : ℝ)) atTop (𝓝 0)) :
    IsSubordinate σ τ := by
  rw [isSubordinate_iff, om1om6lemma_iii_iSup_eq_zero h]; exact zero_lt_one

lemma not_hasOmega6_of_isSlowlyVaryingWeight {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    (hsv : IsSlowlyVaryingWeight σ) : ¬ HasOmega6 σ := fun h6 ↦
  not_weightTriangle_self hσ (om1om6lemma_i_imp_ii hσ hσ (Or.inl h6)
    ((iSup_limsup_ratio_le_one_iff_isSlowlyVaryingWeight hσ).2 hsv))

/-! ### Growth-index theorems and corollaries (Section 4.3) -/

private lemma rpow_toNNReal_split {K : ℝ} (hK : 0 < K) (γ δ : ℝ) :
    Real.toNNReal (K ^ γ) = Real.toNNReal (K ^ (γ - δ)) * Real.toNNReal (K ^ δ) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.rpow_nonneg hK.le _), Real.coe_toNNReal _
    (Real.rpow_nonneg hK.le _), Real.coe_toNNReal _ (Real.rpow_nonneg hK.le _), ← Real.rpow_add hK,
    sub_add_cancel]

private lemma div_mul_rpow_eq {r r₂ u t : ℝ≥0} (hr : r ≠ 0) :
    ((r * r₂) * u) / (r * t) = r₂ * (u / t) := by
  simp only [div_eq_mul_inv, mul_inv]
  calc (r * r₂ * u) * (r⁻¹ * t⁻¹) = r₂ * (u * t⁻¹) * (r * r⁻¹) := by ring
    _ = r₂ * (u * t⁻¹) := by rw [mul_inv_cancel₀ hr, mul_one]

private lemma hasPropP_upperConj_of_diff {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    (hτ : IsWeightFun τ) (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ)
    {γ δ : ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (hPσ : HasPropP σ γ) (hPBarτ : HasPropPBar τ δ) :
    HasPropP (upperConj σ τ) (γ - δ) := by
  obtain ⟨K₀, hK₀, hσ_ev⟩ := hasPropP_eventually_K_bound hσ (hδ.trans hδγ) hPσ
  obtain ⟨A₀, hA₀, hτ_ev⟩ := hasPropPBar_eventually_A_bound hτ hδ hPBarτ
  set K := max K₀ A₀; have hK : 1 < K := hK₀.trans_le (le_max_left _ _)
  have hK0 : 0 < K := zero_lt_one.trans hK
  obtain ⟨ε₁, hε₁, H₁, hH₁, hσb⟩ := hσ_ev K (le_max_left _ _)
  obtain ⟨ε₂, hε₂, H₂, _, hτb⟩ := hτ_ev K (le_max_right _ _)
  set ε := min ε₁ ε₂; set H := max H₁ H₂
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans_lt hε₁.2⟩
  have hH : 1 ≤ H := hH₁.trans (le_max_left _ _)
  refine (hasPropP_iff_exists_bound (isWeightFun_upperConj hσ hτ hτ0 hwd) (γ - δ)).2
    ⟨K, hK, ε, hε, 2 * H, by linarith, fun t ↦ ?_⟩
  set r := Real.toNNReal (K ^ (γ - δ)); set r₁ := Real.toNNReal (K ^ γ)
  set r₂ := Real.toNNReal (K ^ δ)
  have hr_pos : 0 < r := Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hK0 _)
  have hr₁_pos : 0 < r₁ := Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hK0 _)
  have hr₁_eq : r₁ = r * r₂ := rpow_toNNReal_split hK0 γ δ
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [mul_zero, upperConj_zero_of_zero hτ0]
    linarith [le_mul_of_one_le_left (NNReal.coe_nonneg (σ 0))
      (Real.one_le_rpow hK.le (sub_pos.2 hε.2).le)]
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    refine upperConj_le_of_forall (mul_pos hr_pos ht) (by positivity) fun s ↦ ?_; set u := r₁⁻¹ * s
    have hs_eq : s = r₁ * u := by
      dsimp only [u]; rw [← mul_assoc, mul_inv_cancel₀ hr₁_pos.ne', one_mul]
    have hdiv_eq : (r₁ * u) / (r * t) = r₂ * (u / t) := by rw [hr₁_eq, div_mul_rpow_eq hr_pos.ne']
    have hσ_u : (σ (r₁ * u) : ℝ) ≤ K ^ (1 - ε) * (σ u : ℝ) + H := by
      have hc := Real.rpow_le_rpow_of_exponent_le hK.le
        (by linarith [min_le_left ε₁ ε₂] : 1 - ε₁ ≤ 1 - ε)
      have h1 := hσb u; have h2 : H₁ ≤ H := le_max_left _ _; nlinarith [NNReal.coe_nonneg (σ u)]
    have hτ_u : K ^ (1 + ε) * (τ (u / t) : ℝ) - H ≤ (τ (r₂ * (u / t)) : ℝ) := by
      have hc := Real.rpow_le_rpow_of_exponent_le hK.le
        (by linarith [min_le_right ε₁ ε₂] : 1 + ε ≤ 1 + ε₂)
      have h1 := hτb (u / t); have h2 : H₂ ≤ H := le_max_right _ _
      nlinarith [NNReal.coe_nonneg (τ (u / t))]
    have hτ_le : K ^ (1 - ε) * (τ (u / t) : ℝ) ≤ K ^ (1 + ε) * (τ (u / t) : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK.le (by linarith [hε.1]))
        (NNReal.coe_nonneg _)
    have hmul : K ^ (1 - ε) * ((σ u : ℝ) - (τ (u / t) : ℝ)) ≤ K ^ (1 - ε) * (upperConj σ τ t : ℝ) :=
      mul_le_mul_of_nonneg_left (sub_le_upperConj_real ht
        ((isUpperConjWellDef_iff _ _).1 hwd t ht) u) (Real.rpow_pos_of_pos hK0 _).le
    rw [hs_eq, hdiv_eq]; linarith

lemma gammaIndex_le_upperConj_add_gammaBarIndex {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ) :
    gammaIndex σ ≤ gammaIndex (upperConj σ τ) + gammaBarIndex τ := by
  rcases le_or_gt (gammaIndex σ) (gammaBarIndex τ) with hle | hlt; · exact hle.trans le_add_self
  · have hτ_lt_top : gammaBarIndex τ < ⊤ := hlt.trans_le le_top
    have hw := isWeightFun_upperConj hσ hτ hτ0 hwd
    have hcore : ∀ γ δ : ℝ, 0 < δ → δ < γ → ENNReal.ofReal γ < gammaIndex σ →
        gammaBarIndex τ < ENNReal.ofReal δ →
        ENNReal.ofReal (γ - δ) < gammaIndex (upperConj σ τ) := fun γ δ hδ hδγ hγσ hδτ ↦
      (ofReal_lt_gammaIndex_iff hw (sub_pos.2 hδγ)).2 (hasPropP_upperConj_of_diff hσ hτ hτ0 hwd hδ
        hδγ ((ofReal_lt_gammaIndex_iff hσ (hδ.trans hδγ)).1 hγσ)
        ((gammaBarIndex_lt_ofReal_iff hτ hδ).1 hδτ))
    rcases eq_or_ne (gammaIndex σ) ⊤ with hσ_top | hσ_ne_top
    · suffices h : gammaIndex (upperConj σ τ) = ⊤ by simp [h]
      rw [eq_top_iff]; refine le_of_forall_lt fun x hx ↦ ?_
      set δ := (gammaBarIndex τ).toReal + 1; set γ := δ + x.toReal + 1
      have hδ0 : 0 < δ := by dsimp only [δ]; linarith [ENNReal.toReal_nonneg (a := gammaBarIndex τ)]
      have hδγ : δ < γ := by dsimp only [γ]; linarith [ENNReal.toReal_nonneg (a := x)]
      have hδτ : gammaBarIndex τ < ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_toReal hτ_lt_top.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hδ0).2 (by dsimp only [δ]; linarith)
      have hlt_x : x < ENNReal.ofReal (γ - δ) := by
        rw [← ENNReal.ofReal_toReal hx.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (sub_pos.2 hδγ)).2 (by dsimp only [γ]; linarith)
      exact hlt_x.trans (hcore γ δ hδ0 hδγ (hσ_top ▸ ENNReal.ofReal_lt_top) hδτ)
    · rcases eq_or_ne (gammaIndex (upperConj σ τ)) ⊤ with htop | hne_top
      · simp [htop]
      · set a := (gammaIndex σ).toReal; set b := (gammaIndex (upperConj σ τ)).toReal
        set c := (gammaBarIndex τ).toReal
        have hca : c < a := ENNReal.toReal_strict_mono hσ_ne_top hlt
        have ha0 : 0 < a := ENNReal.toReal_nonneg.trans_lt hca
        rw [← ENNReal.ofReal_toReal hσ_ne_top, ← ENNReal.ofReal_toReal hne_top,
          ← ENNReal.ofReal_toReal hτ_lt_top.ne,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
        refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        set η := min (ε / 2) ((a - c) / 4); set γ := a - η; set δ := c + η
        have hη : 0 < η := lt_min (half_pos hε) (by linarith)
        have hδ0 : 0 < δ := by
          dsimp only [δ]; linarith [ENNReal.toReal_nonneg (a := gammaBarIndex τ)]
        have hδγ : δ < γ := by dsimp only [γ, δ]; linarith [min_le_right (ε / 2) ((a - c) / 4)]
        have hγσ : ENNReal.ofReal γ < gammaIndex σ := by
          rw [← ENNReal.ofReal_toReal hσ_ne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff ha0).2 (by dsimp only [γ]; linarith)
        have hδτ : gammaBarIndex τ < ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_toReal hτ_lt_top.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff hδ0).2 (by dsimp only [δ]; linarith)
        have hlt_b := hcore γ δ hδ0 hδγ hγσ hδτ; rw [← ENNReal.ofReal_toReal hne_top] at hlt_b
        have hR : γ - δ < b := by
          by_contra hle; push Not at hle; exact not_le_of_gt hlt_b (ENNReal.ofReal_le_ofReal hle)
        linarith [min_le_left (ε / 2) ((a - c) / 4)]

lemma gammaIndex_upperConj_eq_top {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ) (hσtop : gammaIndex σ = ⊤)
    (hτtop : gammaBarIndex τ < ⊤) : gammaIndex (upperConj σ τ) = ⊤ := by
  have h := gammaIndex_le_upperConj_add_gammaBarIndex hσ hτ hτ0 hwd
  rw [hσtop, top_le_iff] at h; by_contra hne; exact (ENNReal.add_ne_top.2 ⟨hne, hτtop.ne⟩) h

lemma uppertransformindexthm_i {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ) (_hσpos : 0 < gammaIndex σ)
    (_hτtop : gammaBarIndex τ < ⊤) :
    gammaIndex σ ≤ gammaIndex (upperConj σ τ) + gammaBarIndex τ :=
  gammaIndex_le_upperConj_add_gammaBarIndex hσ hτ hτ0 hwd

private lemma hasPropPBar_upperConj_of_diff {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    (hτ : IsWeightFun τ) (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ)
    {γ δ : ℝ} (hδ : 0 < δ) (hδγ : δ < γ) (hPBarσ : HasPropPBar σ γ) (hPτ : HasPropP τ δ) :
    HasPropPBar (upperConj σ τ) (γ - δ) := by
  obtain ⟨A₀, hA₀, hσ_ev⟩ := hasPropPBar_eventually_A_bound hσ (hδ.trans hδγ) hPBarσ
  obtain ⟨K₀, hK₀, hτ_ev⟩ := hasPropP_eventually_K_bound hτ hδ hPτ
  set K := max A₀ K₀; have hK : 1 < K := hA₀.trans_le (le_max_left _ _)
  have hK0 : 0 < K := zero_lt_one.trans hK
  obtain ⟨ε₁, hε₁, H₁, hH₁, hσb⟩ := hσ_ev K (le_max_left _ _)
  obtain ⟨ε₂, hε₂, H₂, _, hτb⟩ := hτ_ev K (le_max_right _ _)
  set ε := min ε₁ ε₂; set H := max H₁ H₂
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans_lt hε₁.2⟩
  have hH : 1 ≤ H := hH₁.trans (le_max_left _ _)
  refine (hasPropPBar_iff_exists_bound (isWeightFun_upperConj hσ hτ hτ0 hwd) (γ - δ)).2
    ⟨K, hK, ε, hε, 2 * H, by linarith, fun t ↦ ?_⟩
  set r := Real.toNNReal (K ^ (γ - δ)); set r₁ := Real.toNNReal (K ^ γ)
  set r₂ := Real.toNNReal (K ^ δ)
  have hr_pos : 0 < r := Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hK0 _)
  have hr₁_eq : r₁ = r * r₂ := rpow_toNNReal_split hK0 γ δ
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [mul_zero, upperConj_zero_of_zero hτ0]
    have h0 := hσb 0; rw [mul_zero] at h0
    have hc := Real.rpow_le_rpow_of_exponent_le hK.le
      (by linarith [min_le_left ε₁ ε₂] : 1 + ε ≤ 1 + ε₁)
    linarith [mul_le_mul_of_nonneg_right hc (NNReal.coe_nonneg (σ 0)), le_max_left H₁ H₂]
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    have hrt_pos : 0 < r * t := mul_pos hr_pos ht
    have hfin_rt := (isUpperConjWellDef_iff _ _).1 hwd (r * t) hrt_pos
    have hK1e_pos : 0 < K ^ (1 + ε) := Real.rpow_pos_of_pos hK0 _
    have hle_div : (upperConj σ τ t : ℝ) ≤
        ((upperConj σ τ (r * t) : ℝ) + 2 * H) / K ^ (1 + ε) := by
      refine upperConj_le_of_forall ht (by positivity) fun u ↦ ?_; rw [le_div_iff₀ hK1e_pos]
      have hsub_rt := sub_le_upperConj_real hrt_pos hfin_rt (r₁ * u)
      rw [hr₁_eq, div_mul_rpow_eq hr_pos.ne'] at hsub_rt
      have hσ_u : K ^ (1 + ε) * (σ u : ℝ) - H ≤ (σ (r₁ * u) : ℝ) := by
        have hc := Real.rpow_le_rpow_of_exponent_le hK.le
          (by linarith [min_le_left ε₁ ε₂] : 1 + ε ≤ 1 + ε₁)
        have h1 := hσb u; have h2 : H₁ ≤ H := le_max_left _ _; nlinarith [NNReal.coe_nonneg (σ u)]
      have hτ_u : (τ (r₂ * (u / t)) : ℝ) ≤ K ^ (1 - ε) * (τ (u / t) : ℝ) + H := by
        have hc := Real.rpow_le_rpow_of_exponent_le hK.le
          (by linarith [min_le_right ε₁ ε₂] : 1 - ε₂ ≤ 1 - ε)
        have h1 := hτb (u / t); have h2 : H₂ ≤ H := le_max_right _ _
        nlinarith [NNReal.coe_nonneg (τ (u / t))]
      have hτ_le : K ^ (1 - ε) * (τ (u / t) : ℝ) ≤ K ^ (1 + ε) * (τ (u / t) : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK.le (by linarith [hε.1]))
          (NNReal.coe_nonneg _)
      rw [hr₁_eq] at hσ_u; linarith
    linarith [(le_div_iff₀ hK1e_pos).1 hle_div]

private lemma hasPropPBar_upperConj_of_hasPropPBar {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    (hτ : IsWeightFun τ) (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ)
    {γ : ℝ} (_hγ : 0 < γ) (hPBarσ : HasPropPBar σ γ) : HasPropPBar (upperConj σ τ) γ := by
  obtain ⟨A, hA, ε, hε, H, hH, hσb⟩ := (hasPropPBar_iff_exists_bound hσ γ).1 hPBarσ
  have hA0 : 0 < A := zero_lt_one.trans hA
  refine (hasPropPBar_iff_exists_bound (isWeightFun_upperConj hσ hτ hτ0 hwd) γ).2
    ⟨A, hA, ε, hε, H, hH, fun t ↦ ?_⟩
  set r₁ := Real.toNNReal (A ^ γ)
  have hr₁_pos : 0 < r₁ := Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hA0 _)
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [mul_zero, upperConj_zero_of_zero hτ0]; simpa using hσb 0
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    have hrt_pos : 0 < r₁ * t := mul_pos hr₁_pos ht
    have hfin_rt := (isUpperConjWellDef_iff _ _).1 hwd (r₁ * t) hrt_pos
    have hA1e_pos : 0 < A ^ (1 + ε) := Real.rpow_pos_of_pos hA0 _
    have hA1e_ge : 1 ≤ A ^ (1 + ε) := Real.one_le_rpow hA.le (by linarith [hε.1])
    have hle_div : (upperConj σ τ t : ℝ) ≤ ((upperConj σ τ (r₁ * t) : ℝ) + H) / A ^ (1 + ε) := by
      refine upperConj_le_of_forall ht (by positivity) fun u ↦ ?_; rw [le_div_iff₀ hA1e_pos]
      have hsub_rt := sub_le_upperConj_real hrt_pos hfin_rt (r₁ * u)
      rw [mul_div_mul_left u t hr₁_pos.ne'] at hsub_rt
      have hτ_le : (τ (u / t) : ℝ) ≤ A ^ (1 + ε) * (τ (u / t) : ℝ) :=
        le_mul_of_one_le_left (NNReal.coe_nonneg _) hA1e_ge
      linarith [hσb u]
    linarith [(le_div_iff₀ hA1e_pos).1 hle_div]

lemma gammaBarIndex_upperConj_add_gammaIndex_le {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ)
    (hle : gammaIndex τ ≤ gammaBarIndex σ) :
    gammaBarIndex (upperConj σ τ) + gammaIndex τ ≤ gammaBarIndex σ := by
  rcases eq_or_ne (gammaBarIndex σ) ⊤ with hσ_top | hσ_ne_top
  · simp [hσ_top]
  · have hw := isWeightFun_upperConj hσ hτ hτ0 hwd
    have hτ_ne_top : gammaIndex τ ≠ ⊤ := (hle.trans_lt hσ_ne_top.lt_top).ne
    rcases eq_or_ne (gammaIndex τ) 0 with hτ0_idx | hτ_pos_idx
    · rw [hτ0_idx, add_zero]; refine le_of_forall_gt fun x hx ↦ ?_
      have hex : ∃ γ : ℝ, 0 < γ ∧ gammaBarIndex σ < ENNReal.ofReal γ ∧ ENNReal.ofReal γ < x := by
        rcases eq_or_ne x ⊤ with rfl | hx_ne
        · set γ := (gammaBarIndex σ).toReal + 1
          have hγ0 : 0 < γ := by
            dsimp only [γ]; linarith [ENNReal.toReal_nonneg (a := gammaBarIndex σ)]
          refine ⟨γ, hγ0, ?_, ENNReal.ofReal_lt_top⟩; rw [← ENNReal.ofReal_toReal hσ_ne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hγ0).2 (by dsimp only [γ]; linarith)
        · have hx0 : 0 < x.toReal := ENNReal.toReal_pos (lt_of_le_of_lt bot_le hx).ne' hx_ne
          have hltR := ENNReal.toReal_strict_mono hx_ne hx
          set γ := ((gammaBarIndex σ).toReal + x.toReal) / 2
          have hγ0 : 0 < γ := by
            dsimp only [γ]; linarith [ENNReal.toReal_nonneg (a := gammaBarIndex σ)]
          refine ⟨γ, hγ0, ?_, ?_⟩
          · rw [← ENNReal.ofReal_toReal hσ_ne_top]
            exact (ENNReal.ofReal_lt_ofReal_iff hγ0).2 (by dsimp only [γ]; linarith)
          · rw [← ENNReal.ofReal_toReal hx_ne]
            exact (ENNReal.ofReal_lt_ofReal_iff hx0).2 (by dsimp only [γ]; linarith)
      obtain ⟨γ, hγ0, hγσ, hγx⟩ := hex
      exact ((gammaBarIndex_lt_ofReal_iff hw hγ0).2 (hasPropPBar_upperConj_of_hasPropPBar hσ hτ hτ0
        hwd hγ0 ((gammaBarIndex_lt_ofReal_iff hσ hγ0).1 hγσ))).trans hγx
    · set a := (gammaBarIndex σ).toReal; set b := (gammaIndex τ).toReal
      have hb0 : 0 < b := ENNReal.toReal_pos hτ_pos_idx hτ_ne_top
      have hba : b ≤ a := ENNReal.toReal_mono hσ_ne_top hle
      have hne_top : gammaBarIndex (upperConj σ τ) ≠ ⊤ := by
        have hP := hasPropPBar_upperConj_of_hasPropPBar hσ hτ hτ0 hwd (by linarith : 0 < a + 1)
          ((gammaBarIndex_lt_ofReal_iff hσ (by linarith : 0 < a + 1)).1
            (by rw [← ENNReal.ofReal_toReal hσ_ne_top]
                exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by dsimp only [a]; linarith)))
        exact ((gammaBarIndex_lt_ofReal_iff hw (by linarith : 0 < a + 1)).2 hP |>.trans
          ENNReal.ofReal_lt_top).ne
      have hsub_le : gammaBarIndex (upperConj σ τ) ≤ ENNReal.ofReal (a - b) := by
        rw [ENNReal.le_ofReal_iff_toReal_le hne_top (sub_nonneg.2 hba)]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        set η := min (ε / 2) (b / 2); set δ := b - η; set γ := a + η
        have hη : 0 < η := lt_min (half_pos hε) (half_pos hb0)
        have hδ0 : 0 < δ := by dsimp only [δ]; linarith [min_le_right (ε / 2) (b / 2)]
        have hδγ : δ < γ := by dsimp only [δ, γ]; linarith
        have hδτ : ENNReal.ofReal δ < gammaIndex τ := by
          rw [← ENNReal.ofReal_toReal hτ_ne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hb0).2 (by dsimp only [δ]; linarith)
        have hγσ : gammaBarIndex σ < ENNReal.ofReal γ := by
          rw [← ENNReal.ofReal_toReal hσ_ne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff (hδ0.trans hδγ)).2 (by dsimp only [γ]; linarith)
        have hlt := (gammaBarIndex_lt_ofReal_iff hw (sub_pos.2 hδγ)).2
          (hasPropPBar_upperConj_of_diff hσ hτ hτ0 hwd hδ0 hδγ
            ((gammaBarIndex_lt_ofReal_iff hσ (hδ0.trans hδγ)).1 hγσ)
            ((ofReal_lt_gammaIndex_iff hτ hδ0).1 hδτ))
        rw [← ENNReal.ofReal_toReal hne_top] at hlt
        have hR := (ENNReal.ofReal_lt_ofReal_iff (sub_pos.2 hδγ)).1 hlt
        linarith [min_le_left (ε / 2) (b / 2)]
      calc gammaBarIndex (upperConj σ τ) + gammaIndex τ
          ≤ ENNReal.ofReal (a - b) + ENNReal.ofReal b := by
            gcongr; rw [ENNReal.ofReal_toReal hτ_ne_top]
        _ = ENNReal.ofReal ((a - b) + b) := (ENNReal.ofReal_add (sub_nonneg.2 hba) hb0.le).symm
        _ = gammaBarIndex σ := by rw [sub_add_cancel, ENNReal.ofReal_toReal hσ_ne_top]

lemma uppertransformindexthm_ii {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ) (_hτpos : 0 < gammaIndex τ)
    (hle : gammaIndex τ ≤ gammaBarIndex σ) (_hσtop : gammaBarIndex σ < ⊤) :
    gammaBarIndex (upperConj σ τ) + gammaIndex τ ≤ gammaBarIndex σ :=
  gammaBarIndex_upperConj_add_gammaIndex_le hσ hτ hτ0 hwd hle

lemma uppertransformindexcor_i {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) {α : ℝ} (hα : 0 < α)
    (htri : WeightTriangle (idRpow α) σ) :
    let f := weightRpow
      (fun u : ℝ≥0 ↦ (weightInvENN (upperLegendre (weightPow σ α)) u).toReal.toNNReal) α
    gammaIndex σ ≤ gammaIndex f + ENNReal.ofReal α ∧
      (ENNReal.ofReal α ≤ gammaBarIndex σ →
        gammaBarIndex f + ENNReal.ofReal α ≤ gammaBarIndex σ) := by
  intro f; have hf : f = upperConj σ (idRpow α) := (upperConj_idRpow σ hα).symm
  have hid := isWeightFun_idRpow hα
  have hwd := (isUpperConjWellDef_idRpow_iff_weightTriangle hσ hα).2 htri
  rw [hf]; refine ⟨?_, fun hle ↦ ?_⟩
  · simpa [gammaBarIndex_idRpow hα] using
      gammaIndex_le_upperConj_add_gammaBarIndex hσ hid (idRpow_zero hα) hwd
  · simpa [gammaIndex_idRpow hα] using gammaBarIndex_upperConj_add_gammaIndex_le hσ hid
      (idRpow_zero hα) hwd (by simpa [gammaIndex_idRpow hα] using hle)

lemma uppertransformindexcor_ii {σ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ) (heq : gammaIndex τ = gammaBarIndex τ)
    (hle : gammaBarIndex τ ≤ gammaBarIndex σ) :
    gammaIndex σ ≤ gammaIndex (upperConj σ τ) + gammaBarIndex τ ∧
      gammaIndex (upperConj σ τ) + gammaBarIndex τ ≤
        gammaBarIndex (upperConj σ τ) + gammaIndex τ ∧
      gammaBarIndex (upperConj σ τ) + gammaIndex τ ≤ gammaBarIndex σ := by
  refine ⟨gammaIndex_le_upperConj_add_gammaBarIndex hσ hτ hτ0 hwd, ?_,
    gammaBarIndex_upperConj_add_gammaIndex_le hσ hτ hτ0 hwd (heq ▸ hle)⟩
  rw [heq]; gcongr; exact gammaIndex_le_gammaBarIndex (isWeightFun_upperConj hσ hτ hτ0 hwd)

lemma uppertransformindexcor_eq1 {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) {α : ℝ} (hα : 0 < α)
    (htri : WeightTriangle (idRpow α) σ) (heq : gammaIndex σ = gammaBarIndex σ)
    (hge : ENNReal.ofReal α ≤ gammaIndex σ) :
    let f := weightRpow
      (fun u : ℝ≥0 ↦ (weightInvENN (upperLegendre (weightPow σ α)) u).toReal.toNNReal) α
    gammaIndex σ = gammaIndex f + ENNReal.ofReal α ∧
      gammaIndex f + ENNReal.ofReal α = gammaBarIndex f + ENNReal.ofReal α ∧
      gammaBarIndex f + ENNReal.ofReal α = gammaBarIndex σ := by
  intro f; obtain ⟨h1, h2⟩ := uppertransformindexcor_i hσ hα htri
  have h2' := h2 (heq ▸ hge); have hf : f = upperConj σ (idRpow α) := (upperConj_idRpow σ hα).symm
  have hfw : IsWeightFun f := by
    rw [hf]; exact isWeightFun_upperConj hσ (isWeightFun_idRpow hα) (idRpow_zero hα)
      ((isUpperConjWellDef_idRpow_iff_weightTriangle hσ hα).2 htri)
  have hmid : gammaIndex f + ENNReal.ofReal α ≤ gammaBarIndex f + ENNReal.ofReal α := by
    gcongr; exact gammaIndex_le_gammaBarIndex hfw
  have htop_eq : gammaBarIndex σ = gammaIndex σ := heq.symm
  exact ⟨le_antisymm h1 ((hmid.trans h2').trans htop_eq.le),
    le_antisymm hmid (h2'.trans (htop_eq.le.trans h1)),
    le_antisymm h2' (htop_eq.le.trans (h1.trans hmid))⟩

lemma weightTriangle_idRpow_of_lt {α β : ℝ} (hα : 0 < α) (hβα : α < β) :
    WeightTriangle (idRpow α) (idRpow β) := by
  rw [weightTriangle_iff, Asymptotics.isLittleO_iff_tendsto']
  · have hexp : 0 < -(1 / β - 1 / α) := neg_pos.2 (sub_neg.2 (one_div_lt_one_div_of_lt hα hβα))
    have htend : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ) ^ (-(-(1 / β - 1 / α)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hexp).comp <| tendsto_atTop.2 fun b ↦
        (eventually_ge_atTop b.toNNReal).mono fun _ h ↦ Real.toNNReal_le_iff_le_coe.1 h
    refine htend.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    simp only [idRpow_apply, NNReal.coe_rpow, Real.rpow_sub (NNReal.coe_pos.2 ht), neg_neg]
  · filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    simp [idRpow_apply, (Real.rpow_pos_of_pos (NNReal.coe_pos.2 ht) _).ne']

lemma uppertransformindexcor_idRpow {α β : ℝ} (hα : 0 < α) (hβα : α < β) :
    ENNReal.ofReal β = gammaIndex (upperConj (idRpow β) (idRpow α)) + ENNReal.ofReal α ∧
      gammaIndex (upperConj (idRpow β) (idRpow α)) + ENNReal.ofReal α =
        gammaBarIndex (upperConj (idRpow β) (idRpow α)) + ENNReal.ofReal α := by
  have hβ : 0 < β := hα.trans hβα
  have heq : gammaIndex (idRpow β) = gammaBarIndex (idRpow β) := by
    rw [gammaIndex_idRpow hβ, gammaBarIndex_idRpow hβ]
  have hge : ENNReal.ofReal α ≤ gammaIndex (idRpow β) := by
    rw [gammaIndex_idRpow hβ]; exact ENNReal.ofReal_le_ofReal hβα.le
  obtain ⟨h1, h2, _⟩ := uppertransformindexcor_eq1 (isWeightFun_idRpow hβ) hα
    (weightTriangle_idRpow_of_lt hα hβα) heq hge
  rw [← upperConj_idRpow (idRpow β) hα] at h1 h2; rw [gammaIndex_idRpow hβ] at h1; exact ⟨h1, h2⟩

lemma gammaIndex_eq_top_of_isUpperConjWellDef_self {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    (hwd : IsUpperConjWellDef σ σ) : gammaIndex σ = ⊤ :=
  gammaIndex_eq_top_of_isSlowlyVaryingWeight hσ
    (isSlowlyVaryingWeight_of_isUpperConjWellDef_self hσ hwd)
lemma gammaBarIndex_eq_top_of_isUpperConjWellDef_self {σ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ)
    (hwd : IsUpperConjWellDef σ σ) : gammaBarIndex σ = ⊤ :=
  gammaBarIndex_eq_top_of_isSlowlyVaryingWeight hσ
    (isSlowlyVaryingWeight_of_isUpperConjWellDef_self hσ hwd)

/-! ### Preservation under weight comparison relations (Section 4.4) -/

lemma weightTriangle_congr_left {σ σ₁ τ : ℝ≥0 → ℝ≥0} (heq : WeightEquiv σ σ₁)
    (htri : WeightTriangle τ σ) : WeightTriangle τ σ₁ := by
  rw [weightTriangle_iff, weightEquiv_iff, weightPreceq_iff] at *; exact heq.1.trans_isLittleO htri
lemma uppertransformindexcor_i_of_weightEquiv {σ σ₁ : ℝ≥0 → ℝ≥0} (hσ₁ : IsWeightFun σ₁)
    (heq : WeightEquiv σ σ₁) {α : ℝ} (hα : 0 < α) (htri : WeightTriangle (idRpow α) σ) :
    let f₁ := weightRpow
      (fun u : ℝ≥0 ↦ (weightInvENN (upperLegendre (weightPow σ₁ α)) u).toReal.toNNReal) α
    gammaIndex σ₁ ≤ gammaIndex f₁ + ENNReal.ofReal α ∧
      (ENNReal.ofReal α ≤ gammaBarIndex σ₁ →
        gammaBarIndex f₁ + ENNReal.ofReal α ≤ gammaBarIndex σ₁) :=
  uppertransformindexcor_i hσ₁ hα (weightTriangle_congr_left heq htri)

private lemma isUpperConjWellDef_and_bound_of_shift (σ σ₁ τ τ₁ : ℝ≥0 → ℝ≥0)
    (hτ₁0 : τ₁ 0 = 0) {k : ℝ≥0} (_hk : 0 < k) {A B : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hzero : (σ₁ 0 : ℝ) ≤ A * (upperConj σ τ (k * 0) : ℝ) + B) (hstep : ∀ t : ℝ≥0, 0 < t →
      ∀ s : ℝ≥0, (σ₁ s : ℝ) - (τ₁ (s / t) : ℝ) ≤ A * (upperConj σ τ (k * t) : ℝ) + B) :
    IsUpperConjWellDef σ₁ τ₁ ∧
      ∀ t : ℝ≥0, (upperConj σ₁ τ₁ t : ℝ) ≤ A * (upperConj σ τ (k * t) : ℝ) + B := by
  refine ⟨(isUpperConjWellDef_iff_exists σ₁ τ₁).2 fun t ht ↦
      ⟨A * (upperConj σ τ (k * t) : ℝ) + B + 1, by positivity,
        fun s ↦ (hstep t ht s).trans (by linarith)⟩, fun t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0; · rwa [upperConj_zero_of_zero hτ₁0]
  · exact upperConj_le_of_forall (pos_iff_ne_zero.2 ht0) (by positivity)
      (hstep t (pos_iff_ne_zero.2 ht0))

private lemma weightPreceq_of_shift_bound {ω₁ ω₂ : ℝ≥0 → ℝ≥0}
    (hω₁ : IsWeightFun ω₁) (hω₂ : IsWeightFun ω₂) (h1 : HasOmega1 ω₁ ∨ HasOmega1 ω₂)
    {C B H : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hH : 1 ≤ H)
    (hbound : ∀ t : ℝ≥0, (ω₂ t : ℝ) ≤ C * (ω₁ (Real.toNNReal H * t) : ℝ) + B) :
    WeightPreceq ω₁ ω₂ := by
  have hH0 : (0 : ℝ≥0) < Real.toNNReal H := Real.toNNReal_pos.2 (zero_lt_one.trans_le hH)
  obtain ⟨n₀, hn₀⟩ := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ≥0) < 2)).eventually_ge_atTop (Real.toNNReal H) |>.exists
  rw [weightPreceq_iff_exists_single hω₁ hω₂]; rcases h1 with h1₁ | h1₂
  · obtain ⟨L, hL, hiter⟩ := h1₁.iterate n₀
    have hCL : 0 ≤ C * L := mul_nonneg hC (zero_le_one.trans hL)
    refine ⟨max (C * L) (C * L + B + 1), le_trans (by linarith) (le_max_right _ _), fun t ↦ ?_⟩
    have hstep : (ω₂ t : ℝ) ≤ C * (L * (ω₁ t : ℝ) + L) + B := (hbound t).trans (by
      gcongr; exact (NNReal.coe_le_coe.2
        (hω₁.monotone (mul_le_mul_of_nonneg_right hn₀ zero_le))).trans (hiter t))
    calc (ω₂ t : ℝ) ≤ (C * L) * (ω₁ t : ℝ) + (C * L + B + 1) := by linarith
      _ ≤ max (C * L) (C * L + B + 1) * (ω₁ t : ℝ) + max (C * L) (C * L + B + 1) := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
  · obtain ⟨L, hL, hiter⟩ := h1₂.iterate n₀
    have hLB : 0 ≤ L * B := mul_nonneg (zero_le_one.trans hL) hB
    refine ⟨max (L * C) (L * B + L + 1), le_trans (by linarith) (le_max_right _ _), fun t ↦ ?_⟩
    set t' := (Real.toNNReal H)⁻¹ * t
    have ht' : Real.toNNReal H * t' = t := by
      dsimp only [t']; rw [← mul_assoc, mul_inv_cancel₀ hH0.ne', one_mul]
    have hstep : (ω₂ t : ℝ) ≤ L * (C * (ω₁ t : ℝ) + B) + L := by
      have h1 := NNReal.coe_le_coe.2
        (hω₂.monotone (mul_le_mul_of_nonneg_right hn₀ (zero_le (a := t'))))
      have h2 := hiter t'; have h3 := hbound t'; rw [ht'] at h1 h3; nlinarith [zero_le_one.trans hL]
    calc (ω₂ t : ℝ) ≤ (L * C) * (ω₁ t : ℝ) + (L * B + L + 1) := by linarith
      _ ≤ max (L * C) (L * B + L + 1) * (ω₁ t : ℝ) + max (L * C) (L * B + L + 1) := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]

private lemma upperConj_bound_of_weightPreceq_left {σ σ₁ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hσ₁ : IsWeightFun σ₁) (hτ : IsWeightFun τ) (hτ0 : τ 0 = 0)
    (hwd : IsUpperConjWellDef σ τ) (hpre : WeightPreceq σ σ₁) (h6 : HasOmega6 τ) :
    ∃ C₁ ≥ (1 : ℝ), ∃ H ≥ (1 : ℝ), IsUpperConjWellDef σ₁ τ ∧ ∀ t : ℝ≥0,
      (upperConj σ₁ τ t : ℝ) ≤ C₁ * (upperConj σ τ (Real.toNNReal H * t) : ℝ) + (H + C₁) := by
  obtain ⟨C₁, hC₁, hσbound⟩ := (weightPreceq_iff_exists_single hσ hσ₁).1 hpre
  obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop C₁ |>.exists
  set n := max m 1; obtain ⟨H, hH, hτ_iter⟩ := h6.iterate hτ.monotone n
  have hC₁_le : C₁ ≤ (2 : ℝ) ^ n := hm.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  have hH0 : (0 : ℝ≥0) < Real.toNNReal H := Real.toNNReal_pos.2 (zero_lt_one.trans_le hH)
  obtain ⟨hwd₁, hbound⟩ := isUpperConjWellDef_and_bound_of_shift σ σ₁ τ τ hτ0 hH0
    (zero_le_one.trans hC₁) (by linarith : 0 ≤ H + C₁) (B := H + C₁)
    (by rw [mul_zero, upperConj_zero_of_zero hτ0]; linarith [hσbound 0]) fun t ht s ↦ by
      have hHt_pos : 0 < Real.toNNReal H * t := mul_pos hH0 ht
      have hfin := (isUpperConjWellDef_iff _ _).1 hwd (Real.toNNReal H * t) hHt_pos
      set v := s / (Real.toNNReal H * t)
      have hv : Real.toNNReal H * v = s / t := by dsimp only [v]; field_simp [hH0.ne']
      have hτ_le : C₁ * (τ v : ℝ) ≤ (τ (s / t) : ℝ) + H := by
        rw [← hv]; exact (mul_le_mul_of_nonneg_right hC₁_le (NNReal.coe_nonneg _)).trans (hτ_iter v)
      have hsub := mul_le_mul_of_nonneg_left (sub_le_upperConj_real hHt_pos hfin s)
        (zero_le_one.trans hC₁)
      linarith [hσbound s]
  exact ⟨C₁, hC₁, H, hH, hwd₁, hbound⟩

private lemma upperConj_bound_of_weightPreceq_right {σ τ τ₁ : ℝ≥0 → ℝ≥0}
    (_hσ : IsWeightFun σ) (hτ : IsWeightFun τ) (hτ₁ : IsWeightFun τ₁) (hτ0 : τ 0 = 0)
    (hτ₁0 : τ₁ 0 = 0) (hwd : IsUpperConjWellDef σ τ) (hpre : WeightPreceq τ₁ τ)
    (h6 : HasOmega6 τ ∨ HasOmega6 τ₁) :
    ∃ C₁ ≥ (1 : ℝ), ∃ H ≥ (1 : ℝ), IsUpperConjWellDef σ τ₁ ∧ ∀ t : ℝ≥0,
      (upperConj σ τ₁ t : ℝ) ≤ (upperConj σ τ (Real.toNNReal H * t) : ℝ) + (H + C₁) := by
  obtain ⟨C₁, hC₁, hτbound⟩ := (weightPreceq_iff_exists_single hτ₁ hτ).1 hpre
  obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop C₁ |>.exists
  set n := max m 1; have hC₁0 : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hC₁_le : C₁ ≤ (2 : ℝ) ^ n := hm.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  have hτ_le_τ₁ : ∃ H ≥ (1 : ℝ), ∀ v : ℝ≥0,
      (τ v : ℝ) ≤ (τ₁ (Real.toNNReal H * v) : ℝ) + (C₁ + H) := by
    rcases h6 with h6τ | h6τ₁
    · obtain ⟨H, hH, hτ_iter⟩ := h6τ.iterate hτ.monotone n; refine ⟨H, hH, fun v ↦ ?_⟩
      have h1 := (mul_le_mul_of_nonneg_right hC₁_le (NNReal.coe_nonneg _)).trans (hτ_iter v)
      have h3 : C₁ * (τ v : ℝ) ≤ C₁ * (τ₁ (Real.toNNReal H * v) : ℝ) + (C₁ + H) := by
        linarith [hτbound (Real.toNNReal H * v)]
      have hC₁H : (C₁ + H) / C₁ ≤ C₁ + H := div_le_self (by positivity) hC₁
      have h4 : (τ v : ℝ) ≤ (τ₁ (Real.toNNReal H * v) : ℝ) + (C₁ + H) / C₁ := by
        have := div_le_div_of_nonneg_right h3 hC₁0.le; field_simp [hC₁0.ne'] at this ⊢; linarith
      linarith
    · obtain ⟨H, hH, hτ₁_iter⟩ := h6τ₁.iterate hτ₁.monotone n; refine ⟨H, hH, fun v ↦ ?_⟩
      have h1 := (mul_le_mul_of_nonneg_right hC₁_le (NNReal.coe_nonneg _)).trans (hτ₁_iter v)
      linarith [hτbound v]
  obtain ⟨H, hH, hτ_shift⟩ := hτ_le_τ₁
  have hH0 : (0 : ℝ≥0) < Real.toNNReal H := Real.toNNReal_pos.2 (zero_lt_one.trans_le hH)
  obtain ⟨hwd₁, hbound⟩ := isUpperConjWellDef_and_bound_of_shift σ σ τ τ₁ hτ₁0 hH0 zero_le_one
    (by linarith : 0 ≤ H + C₁) (B := H + C₁)
    (by rw [mul_zero, upperConj_zero_of_zero hτ0]; linarith) fun t ht s ↦ by
      have hHt_pos : 0 < Real.toNNReal H * t := mul_pos hH0 ht
      have hfin := (isUpperConjWellDef_iff _ _).1 hwd (Real.toNNReal H * t) hHt_pos
      have hdiv_eq : Real.toNNReal H * (s / (Real.toNNReal H * t)) = s / t := by
        field_simp [hH0.ne']
      have hτ_s := hτ_shift (s / (Real.toNNReal H * t)); rw [hdiv_eq] at hτ_s
      linarith [sub_le_upperConj_real hHt_pos hfin s]
  exact ⟨C₁, hC₁, H, hH, hwd₁, fun t ↦ by simpa using hbound t⟩

lemma upperconjequivcor_i {σ σ₁ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hσ₁ : IsWeightFun σ₁)
    (hτ : IsWeightFun τ) (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ)
    (hpre : WeightPreceq σ σ₁) (hτtop : gammaBarIndex τ < ⊤) :
    IsUpperConjWellDef σ₁ τ ∧ IsWeightFun (upperConj σ₁ τ) ∧
      ((0 < gammaIndex (upperConj σ τ) ∨ 0 < gammaIndex (upperConj σ₁ τ)) →
        WeightPreceq (upperConj σ τ) (upperConj σ₁ τ) ∧
        (WeightEquiv σ₁ σ → WeightEquiv (upperConj σ τ) (upperConj σ₁ τ) ∧
          gammaIndex σ₁ ≤ gammaIndex (upperConj σ₁ τ) + gammaBarIndex τ)) := by
  have h6 := (hasOmega6_iff_gammaBarIndex_lt_top hτ).2 hτtop
  obtain ⟨C₁, hC₁, H, hH, hwd₁, hbound⟩ :=
    upperConj_bound_of_weightPreceq_left hσ hσ₁ hτ hτ0 hwd hpre h6
  have hw := isWeightFun_upperConj hσ hτ hτ0 hwd; have hw₁ := isWeightFun_upperConj hσ₁ hτ hτ0 hwd₁
  refine ⟨hwd₁, hw₁, fun hpos ↦ ?_⟩
  have h1 : HasOmega1 (upperConj σ τ) ∨ HasOmega1 (upperConj σ₁ τ) :=
    hpos.elim (fun h ↦ Or.inl ((hasOmega1_iff_gammaIndex_pos hw).2 h))
      (fun h ↦ Or.inr ((hasOmega1_iff_gammaIndex_pos hw₁).2 h))
  have hpre_conj := weightPreceq_of_shift_bound hw hw₁ h1 (by linarith) (by linarith : 0 ≤ H + C₁)
    hH hbound
  refine ⟨hpre_conj, fun heq ↦ ?_⟩
  obtain ⟨C₂, hC₂, H₂, hH₂, _, hbound₂⟩ :=
    upperConj_bound_of_weightPreceq_left hσ₁ hσ hτ hτ0 hwd₁ heq.1 h6
  exact ⟨⟨hpre_conj, weightPreceq_of_shift_bound hw₁ hw h1.symm (by linarith)
    (by linarith : 0 ≤ H₂ + C₂) hH₂ hbound₂⟩,
    gammaIndex_le_upperConj_add_gammaBarIndex hσ₁ hτ hτ0 hwd₁⟩

lemma upperconjequivcor_ii {σ τ τ₁ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (hτ₁ : IsWeightFun τ₁) (hτ0 : τ 0 = 0) (hτ₁0 : τ₁ 0 = 0) (hwd : IsUpperConjWellDef σ τ)
    (hpre : WeightPreceq τ₁ τ) (h6_idx : gammaBarIndex τ < ⊤ ∨ gammaBarIndex τ₁ < ⊤) :
    IsUpperConjWellDef σ τ₁ ∧ IsWeightFun (upperConj σ τ₁) ∧
      ((0 < gammaIndex (upperConj σ τ) ∨ 0 < gammaIndex (upperConj σ τ₁)) →
        WeightPreceq (upperConj σ τ) (upperConj σ τ₁) ∧
        (WeightEquiv τ₁ τ → WeightEquiv (upperConj σ τ) (upperConj σ τ₁) ∧
          gammaIndex σ ≤ gammaIndex (upperConj σ τ₁) + gammaBarIndex τ₁)) := by
  have h6 : HasOmega6 τ ∨ HasOmega6 τ₁ :=
    h6_idx.elim (fun h ↦ Or.inl ((hasOmega6_iff_gammaBarIndex_lt_top hτ).2 h))
      (fun h ↦ Or.inr ((hasOmega6_iff_gammaBarIndex_lt_top hτ₁).2 h))
  obtain ⟨C₁, hC₁, H, hH, hwd₁, hbound⟩ :=
    upperConj_bound_of_weightPreceq_right hσ hτ hτ₁ hτ0 hτ₁0 hwd hpre h6
  have hw := isWeightFun_upperConj hσ hτ hτ0 hwd
  have hw₁ := isWeightFun_upperConj hσ hτ₁ hτ₁0 hwd₁
  refine ⟨hwd₁, hw₁, fun hpos ↦ ?_⟩
  have h1 : HasOmega1 (upperConj σ τ) ∨ HasOmega1 (upperConj σ τ₁) :=
    hpos.elim (fun h ↦ Or.inl ((hasOmega1_iff_gammaIndex_pos hw).2 h))
      (fun h ↦ Or.inr ((hasOmega1_iff_gammaIndex_pos hw₁).2 h))
  have hpre_conj : WeightPreceq (upperConj σ τ) (upperConj σ τ₁) :=
    weightPreceq_of_shift_bound hw hw₁ h1 zero_le_one (by linarith : 0 ≤ H + C₁) hH (B := H + C₁)
      (fun t ↦ by simpa using hbound t)
  refine ⟨hpre_conj, fun heq ↦ ?_⟩
  obtain ⟨C₂, hC₂, H₂, hH₂, _, hbound₂⟩ :=
    upperConj_bound_of_weightPreceq_right hσ hτ₁ hτ hτ₁0 hτ0 hwd₁ heq.2 h6.symm
  have hpre_rev : WeightPreceq (upperConj σ τ₁) (upperConj σ τ) :=
    weightPreceq_of_shift_bound hw₁ hw h1.symm zero_le_one (by linarith : 0 ≤ H₂ + C₂) hH₂
      (B := H₂ + C₂) (fun t ↦ by simpa using hbound₂ t)
  exact ⟨⟨hpre_conj, hpre_rev⟩, gammaIndex_le_upperConj_add_gammaBarIndex hσ hτ₁ hτ₁0 hwd₁⟩

private lemma gammaIndex_upperConj_pos_of_gammaBarIndex_lt {σ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ)
    (hlt : gammaBarIndex τ < gammaIndex σ) : 0 < gammaIndex (upperConj σ τ) := by
  have hle := gammaIndex_le_upperConj_add_gammaBarIndex hσ hτ hτ0 hwd
  by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
  rw [h0, zero_add] at hle; exact not_lt_of_ge hle hlt

lemma upperconjequivcor_i_of_gammaBarIndex_lt_gammaIndex {σ σ₁ τ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hσ₁ : IsWeightFun σ₁) (hτ : IsWeightFun τ) (hτ0 : τ 0 = 0)
    (hwd : IsUpperConjWellDef σ τ) (hpre : WeightPreceq σ σ₁)
    (hlt : gammaBarIndex τ < gammaIndex σ) :
    IsUpperConjWellDef σ₁ τ ∧ IsWeightFun (upperConj σ₁ τ) ∧
      WeightPreceq (upperConj σ τ) (upperConj σ₁ τ) ∧
      (WeightEquiv σ₁ σ → WeightEquiv (upperConj σ τ) (upperConj σ₁ τ) ∧
        gammaIndex σ₁ ≤ gammaIndex (upperConj σ₁ τ) + gammaBarIndex τ) := by
  obtain ⟨hwd₁, hw₁, hrest⟩ := upperconjequivcor_i hσ hσ₁ hτ hτ0 hwd hpre (hlt.trans_le le_top)
  obtain ⟨hpre', heq'⟩ :=
    hrest (Or.inl (gammaIndex_upperConj_pos_of_gammaBarIndex_lt hσ hτ hτ0 hwd hlt))
  exact ⟨hwd₁, hw₁, hpre', heq'⟩

lemma upperconjequivcor_ii_of_gammaBarIndex_lt_gammaIndex {σ τ τ₁ : ℝ≥0 → ℝ≥0}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) (hτ₁ : IsWeightFun τ₁) (hτ0 : τ 0 = 0)
    (hτ₁0 : τ₁ 0 = 0) (hwd : IsUpperConjWellDef σ τ) (hpre : WeightPreceq τ₁ τ)
    (hlt : gammaBarIndex τ < gammaIndex σ) :
    IsUpperConjWellDef σ τ₁ ∧ IsWeightFun (upperConj σ τ₁) ∧
      WeightPreceq (upperConj σ τ) (upperConj σ τ₁) ∧
      (WeightEquiv τ₁ τ → WeightEquiv (upperConj σ τ) (upperConj σ τ₁) ∧
        gammaIndex σ ≤ gammaIndex (upperConj σ τ₁) + gammaBarIndex τ₁) := by
  obtain ⟨hwd₁, hw₁, hrest⟩ :=
    upperconjequivcor_ii hσ hτ hτ₁ hτ0 hτ₁0 hwd hpre (Or.inl (hlt.trans_le le_top))
  obtain ⟨hpre', heq'⟩ :=
    hrest (Or.inl (gammaIndex_upperConj_pos_of_gammaBarIndex_lt hσ hτ hτ0 hwd hlt))
  exact ⟨hwd₁, hw₁, hpre', heq'⟩

lemma upperconjequivcor1_i {σ σ₁ τ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hσ₁ : IsWeightFun σ₁)
    (hτ : IsWeightFun τ) (hτ0 : τ 0 = 0) (hwd : IsUpperConjWellDef σ τ)
    (htri : WeightTriangle σ σ₁) : IsUpperConjWellDef σ₁ τ ∧ IsWeightFun (upperConj σ₁ τ) ∧
      WeightTriangle (upperConj σ τ) (upperConj σ₁ τ) := by
  have hstep : ∀ c : ℝ, 0 < c → c < 1 → ∃ D ≥ (1 : ℝ), IsUpperConjWellDef σ₁ τ ∧
      ∀ t : ℝ≥0, (upperConj σ₁ τ t : ℝ) ≤ c * (upperConj σ τ t : ℝ) + D := by
    intro c hc0 hc1
    obtain ⟨D, hD, hbound⟩ := (weightTriangle_iff_forall_pos hσ hσ₁).1 htri c hc0
    obtain ⟨hwd₁, hle⟩ := isUpperConjWellDef_and_bound_of_shift σ σ₁ τ τ hτ0 one_pos hc0.le
      (by linarith) (A := c) (B := D) (by rw [mul_zero, upperConj_zero_of_zero hτ0]; exact hbound 0)
      fun t ht s ↦ by
        have hsub := mul_le_mul_of_nonneg_left
          (sub_le_upperConj_real ht ((isUpperConjWellDef_iff _ _).1 hwd t ht) s) hc0.le
        have hτ_le : c * (τ (s / t) : ℝ) ≤ (τ (s / t) : ℝ) :=
          mul_le_of_le_one_left (NNReal.coe_nonneg _) hc1.le
        rw [one_mul]; linarith [hbound s]
    exact ⟨D, hD, hwd₁, fun t ↦ by simpa using hle t⟩
  obtain ⟨_, _, hwd₁, _⟩ := hstep (1 / 2) (by norm_num) (by norm_num)
  have hw := isWeightFun_upperConj hσ hτ hτ0 hwd; have hw₁ := isWeightFun_upperConj hσ₁ hτ hτ0 hwd₁
  refine ⟨hwd₁, hw₁, (weightTriangle_iff_forall_pos hw hw₁).2 fun c hc ↦ ?_⟩
  obtain ⟨D, hD, _, hbound⟩ := hstep (min c (1 / 2)) (lt_min hc (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨D, hD, fun t ↦ (hbound t).trans ?_⟩; gcongr; exact min_le_left _ _

lemma upperconjequivcor1_ii {σ τ τ₁ : ℝ≥0 → ℝ≥0} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (hτ₁ : IsWeightFun τ₁) (hτ0 : τ 0 = 0) (hτ₁0 : τ₁ 0 = 0) (hwd : IsUpperConjWellDef σ τ)
    (htri : WeightTriangle τ₁ τ) : IsUpperConjWellDef σ τ₁ ∧ IsWeightFun (upperConj σ τ₁) ∧
      WeightPreceq (upperConj σ τ) (upperConj σ τ₁) := by
  obtain ⟨D, hD, hbound⟩ := (weightTriangle_iff_forall_pos hτ₁ hτ).1 htri (1 / 2) (by norm_num)
  obtain ⟨hwd₁, hle⟩ := isUpperConjWellDef_and_bound_of_shift σ σ τ τ₁ hτ₁0 one_pos
    (by norm_num : (0 : ℝ) ≤ 2) (by positivity) (A := 2) (B := 2 * D)
    (by rw [mul_zero, upperConj_zero_of_zero hτ0]; linarith [NNReal.coe_nonneg (σ 0)])
    fun t ht s ↦ by
      have hsub := sub_le_upperConj_real ht ((isUpperConjWellDef_iff _ _).1 hwd t ht) s
      have hσ_le : (1 / 2 : ℝ) * (σ s : ℝ) ≤ (σ s : ℝ) := by linarith [NNReal.coe_nonneg (σ s)]
      rw [one_mul]; linarith [hbound (s / t)]
  have hw := isWeightFun_upperConj hσ hτ hτ0 hwd; have hw₁ := isWeightFun_upperConj hσ hτ₁ hτ₁0 hwd₁
  refine ⟨hwd₁, hw₁, (weightPreceq_iff_exists_single hw hw₁).2
    ⟨max 2 (2 * D), le_trans (by norm_num) (le_max_left _ _), fun t ↦ ?_⟩⟩
  calc (upperConj σ τ₁ t : ℝ) ≤ 2 * (upperConj σ τ t : ℝ) + 2 * D := by simpa using hle t
    _ ≤ max 2 (2 * D) * (upperConj σ τ t : ℝ) + max 2 (2 * D) := by
        gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]

end Papers.arxiv_2505_07497

end
