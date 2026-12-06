module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Matias, Pedro Miguel Santos, and Elvira
   Zappale, "Lower semicontinuity of nonlocal $L^\infty$ energies on $SBV_0(I)$",
   arXiv:2501.02218v2 (2025-03-17), https://arxiv.org/abs/2501.02218v2. Original paper
   copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2501_02218.Examples
public import Papers.arxiv_2501_02218.PiecewiseConstant

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lower Semicontinuity of Nonlocal $L^\infty$ Jump Energies on $PC(a, b)$

This module formalizes the nonlocal supremal jump functional $H(u)$ on $PC(a, b) = SBV_0(a, b)$,
its diagonal-envelope invariance, and the main $L^1(a, b)$ lower-semicontinuity characterization of
Matias–Santos–Zappale (`arXiv:2501.02218v2`, Sections 1–3), together with concrete intended-domain
instantiations and counterexamples from `Examples.lean`.

## Main declarations

- `Papers.arxiv_2501_02218.hausdorffMeasure_zero_ne_zero_singleton`,
  `Papers.arxiv_2501_02218.essSup_hausdorffMeasure_zero_restrict_eq_iSup`,
  `Papers.arxiv_2501_02218.nonlocalJumpEnergyEReal`,
  `Papers.arxiv_2501_02218.nonlocalJumpEnergy`,
  `Papers.arxiv_2501_02218.nonlocalJumpEnergyReal`,
  `Papers.arxiv_2501_02218.nonlocalJumpEnergyEReal_eq_full_essSup`,
  `Papers.arxiv_2501_02218.nonlocalJumpEnergyReal_eq_full_essSup`,
  `Papers.arxiv_2501_02218.eventually_jumpSet_nonempty_of_tendsto`,
  `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergy_arctan_iff`.
- `Papers.arxiv_2501_02218.nonlocalJumpEnergyEReal_diagEnvelopeEReal`,
  `Papers.arxiv_2501_02218.nonlocalJumpEnergy_diagEnvelope`,
  `Papers.arxiv_2501_02218.nonlocalJumpEnergyEReal_twoJumpStep`,
  `Papers.arxiv_2501_02218.nonlocalJumpEnergyEReal_threeJumpStep`.
- `Papers.arxiv_2501_02218.liminf_nonlocalJumpEnergyEReal_ge_of_tendsto_L1_loc`,
  `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergyEReal_iff`,
  `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergy_iff`,
  `Papers.arxiv_2501_02218.seqLowerSemicontinuous_nonlocalJumpEnergy_iff`,
  `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergyReal_iff`.
- `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergy_boundedSincMaxDensity`,
  `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergyReal_boundedSincMaxDensity`,
  `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergyEReal_sincMaxDensity`,
  `Papers.arxiv_2501_02218.not_lowerSemicontinuous_nonlocalJumpEnergy_sincSumDensity`,
  `not_lowerSemicontinuous_nonlocalJumpEnergyEReal_aeAntitoneCounterexample`.

## Source correspondence

- `arXiv:2501.02218v2`, Sections 1–3:
  - Theorem 1.1:
    `Papers.arxiv_2501_02218.liminf_nonlocalJumpEnergyEReal_ge_of_tendsto_L1_loc`,
    `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergyEReal_iff`,
    `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergy_iff`,
    `Papers.arxiv_2501_02218.seqLowerSemicontinuous_nonlocalJumpEnergy_iff`,
    `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergyReal_iff`.
  - Eq. (2.2), `arctan` reduction, and zero-axis extension:
    `Papers.arxiv_2501_02218.nonlocalJumpEnergyEReal`,
    `Papers.arxiv_2501_02218.nonlocalJumpEnergy`,
    `Papers.arxiv_2501_02218.nonlocalJumpEnergyReal`,
    `Papers.arxiv_2501_02218.nonlocalJumpEnergyEReal_eq_full_essSup`,
    `Papers.arxiv_2501_02218.nonlocalJumpEnergyReal_eq_full_essSup`,
    `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergy_arctan_iff`.
  - Proposition 3.2:
    `Papers.arxiv_2501_02218.nonlocalJumpEnergyEReal_diagEnvelopeEReal`,
    `Papers.arxiv_2501_02218.nonlocalJumpEnergy_diagEnvelope`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2501_02218

private lemma exists_real_btwn_ereal {x y : EReal} (h : x < y) :
    ∃ r : ℝ, x < (r : EReal) ∧ (r : EReal) < y := by
  cases x using EReal.rec <;> cases y using EReal.rec
  · exact absurd h (lt_irrefl _)
  · exact ⟨_ - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  · exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
  · exact absurd h not_lt_bot
  · rename_i a b; have hab : a < b := EReal.coe_lt_coe_iff.mp h
    exact ⟨(a + b) / 2, EReal.coe_lt_coe_iff.mpr (by linarith),
      EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  · rename_i a; exact ⟨a + 1, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
  all_goals exact absurd h (by simp)
private lemma ereal_coe_max₂ (x y : ℝ) : ((max x y : ℝ) : EReal) = max (x : EReal) (y : EReal) := by
  rcases le_total x y with h | h <;> simp [h]
private lemma mem_jumpSet_iff_mem_and_jump_ne {a b r : ℝ} {u : PCFun a b} :
    r ∈ u.jumpSet ↔ r ∈ Ioo a b ∧ u.jump r ≠ 0 := by
  rw [PCFun.jumpSet_def, mem_pcJumpSet, PCFun.jump_def]

/-! ### 1. Counting Measure `ℋ⁰` and the Nonlocal Supremal Energy `H(u)` -/
section NonlocalEnergy

/-- Every singleton has nonzero `0`-dimensional Hausdorff measure (`μH[0] {p} = 1 ≠ 0`). -/
theorem hausdorffMeasure_zero_ne_zero_singleton {α : Type*} [MeasurableSpace α]
    [EMetricSpace α] [BorelSpace α] (p : α) :
    (Measure.hausdorffMeasure 0 : Measure α) {p} ≠ 0 := by
  rw [Measure.hausdorffMeasure_zero_singleton]; exact one_ne_zero
/-- On any measurable subset `A ⊆ ℝ × ℝ`, the `μH[0]`-essential supremum of `F : ℝ × ℝ → EReal`
coincides with the pointwise supremum `⨆ p ∈ A, F p`. -/
theorem essSup_hausdorffMeasure_zero_restrict_eq_iSup {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) (F : ℝ × ℝ → EReal) :
    essSup F ((Measure.hausdorffMeasure 0 : Measure (ℝ × ℝ)).restrict A) = ⨆ p ∈ A, F p := by
  rw [essSup_eq_sInf]
  refine le_antisymm (sInf_le ?_) (le_sInf fun c hc ↦ iSup₂_le fun p hp ↦ ?_)
  · simp only [Set.mem_ofPred_eq, Measure.restrict_apply' hA]
    have hemp : {x : ℝ × ℝ | ⨆ p ∈ A, F p < F x} ∩ A = ∅ := by
      ext x; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun hlt hxA ↦ hlt.not_ge (le_biSup F hxA)
    rw [hemp, measure_empty]
  · simp only [Set.mem_ofPred_eq, Measure.restrict_apply' hA] at hc
    by_contra hnot; push Not at hnot
    have hsub : ({p} : Set (ℝ × ℝ)) ⊆ {x : ℝ × ℝ | c < F x} ∩ A := fun x hx ↦ by
      rw [mem_singleton_iff] at hx; subst hx; exact ⟨hnot, hp⟩
    exact hausdorffMeasure_zero_ne_zero_singleton p (measure_mono_null hsub hc)

/-- The nonlocal supremal jump energy `H(u)` in `EReal`, defined as the `μH[0]`-essential supremum
of `(s, t) ↦ h([u](s), [u](t))` over `S(u) × S(u)`. -/
def nonlocalJumpEnergyEReal (a b : ℝ) (h : ℝ × ℝ → EReal) (u : PCFun a b) : EReal :=
  essSup (fun p : ℝ × ℝ ↦ h (u.jump p.1, u.jump p.2))
    ((Measure.hausdorffMeasure 0 : Measure (ℝ × ℝ)).restrict (u.jumpSet ×ˢ u.jumpSet))
theorem nonlocalJumpEnergyEReal_def (a b : ℝ) (h : ℝ × ℝ → EReal) (u : PCFun a b) :
    nonlocalJumpEnergyEReal a b h u =
      essSup (fun p : ℝ × ℝ ↦ h (u.jump p.1, u.jump p.2))
        ((Measure.hausdorffMeasure 0 : Measure (ℝ × ℝ)).restrict (u.jumpSet ×ˢ u.jumpSet)) := rfl

/-- Pointwise supremum representation of `nonlocalJumpEnergyEReal`:
`H(u) = ⨆ s ∈ S(u), ⨆ t ∈ S(u), h([u](s), [u](t))`. -/
theorem nonlocalJumpEnergyEReal_eq_iSup {a b : ℝ} (h : ℝ × ℝ → EReal) (u : PCFun a b) :
    nonlocalJumpEnergyEReal a b h u =
      ⨆ s ∈ u.jumpSet, ⨆ t ∈ u.jumpSet, h (u.jump s, u.jump t) := by
  have hmeas : MeasurableSet (u.jumpSet ×ˢ u.jumpSet) :=
    (u.finite_jumpSet.prod u.finite_jumpSet).measurableSet
  rw [nonlocalJumpEnergyEReal_def, essSup_hausdorffMeasure_zero_restrict_eq_iSup hmeas]
  exact le_antisymm
    (iSup₂_le fun p hp ↦ le_iSup₂_of_le p.1 hp.1 (le_iSup₂_of_le p.2 hp.2 le_rfl))
    (iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ le_iSup₂_of_le (s, t) ⟨hs, ht⟩ le_rfl)
/-- `nonlocalJumpEnergyEReal` depends only on the values of `h` on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem nonlocalJumpEnergyEReal_congr_nonzero {a b : ℝ} {h₁ h₂ : ℝ × ℝ → EReal}
    (heq : ∀ ξ η : ℝ, ξ ≠ 0 → η ≠ 0 → h₁ (ξ, η) = h₂ (ξ, η)) (u : PCFun a b) :
    nonlocalJumpEnergyEReal a b h₁ u = nonlocalJumpEnergyEReal a b h₂ u := by
  rw [nonlocalJumpEnergyEReal_eq_iSup, nonlocalJumpEnergyEReal_eq_iSup]
  exact iSup_congr fun s ↦ iSup_congr fun hs ↦ iSup_congr fun t ↦ iSup_congr fun ht ↦
    heq _ _ (mem_jumpSet_iff_mem_and_jump_ne.mp hs).2 (mem_jumpSet_iff_mem_and_jump_ne.mp ht).2
/-- Monotonicity of `nonlocalJumpEnergyEReal` in the density `h` on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem nonlocalJumpEnergyEReal_mono {a b : ℝ} {h₁ h₂ : ℝ × ℝ → EReal}
    (hle : ∀ ξ η : ℝ, ξ ≠ 0 → η ≠ 0 → h₁ (ξ, η) ≤ h₂ (ξ, η)) (u : PCFun a b) :
    nonlocalJumpEnergyEReal a b h₁ u ≤ nonlocalJumpEnergyEReal a b h₂ u := by
  rw [nonlocalJumpEnergyEReal_eq_iSup, nonlocalJumpEnergyEReal_eq_iSup]
  exact iSup₂_mono fun s hs ↦ iSup₂_mono fun t ht ↦
    hle _ _ (mem_jumpSet_iff_mem_and_jump_ne.mp hs).2 (mem_jumpSet_iff_mem_and_jump_ne.mp ht).2

/-- The nonlocal supremal jump energy `H(u)` for a real-valued density `h : ℝ × ℝ → ℝ`, valued in
`EReal`. -/
def nonlocalJumpEnergy (a b : ℝ) (h : ℝ × ℝ → ℝ) (u : PCFun a b) : EReal :=
  nonlocalJumpEnergyEReal a b (fun p ↦ (h p : EReal)) u
theorem nonlocalJumpEnergy_def (a b : ℝ) (h : ℝ × ℝ → ℝ) (u : PCFun a b) :
    nonlocalJumpEnergy a b h u = nonlocalJumpEnergyEReal a b (fun p ↦ (h p : EReal)) u := rfl
theorem nonlocalJumpEnergy_eq_iSup {a b : ℝ} (h : ℝ × ℝ → ℝ) (u : PCFun a b) :
    nonlocalJumpEnergy a b h u =
      ⨆ s ∈ u.jumpSet, ⨆ t ∈ u.jumpSet, (h (u.jump s, u.jump t) : EReal) :=
  nonlocalJumpEnergyEReal_eq_iSup (fun p ↦ (h p : EReal)) u

/-- For any `u ∈ PC(a, b)` with nonempty jump set `S(u)`, the `μH[0]`-essential supremum of the
zero-axis extended density `zeroExtendDensity h` over `(a, b) × (a, b)` coincides with `H(u)`. -/
theorem nonlocalJumpEnergyEReal_eq_full_essSup {a b : ℝ} (h : ℝ × ℝ → EReal) (u : PCFun a b)
    (hne : u.jumpSet.Nonempty) :
    essSup (fun p : ℝ × ℝ ↦ zeroExtendDensity h (u.jump p.1, u.jump p.2))
      ((Measure.hausdorffMeasure 0 : Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo a b)) =
      nonlocalJumpEnergyEReal a b h u := by
  have hmeas : MeasurableSet (Ioo a b ×ˢ Ioo a b) :=
    isOpen_Ioo.measurableSet.prod isOpen_Ioo.measurableSet
  rw [essSup_hausdorffMeasure_zero_restrict_eq_iSup hmeas, nonlocalJumpEnergyEReal_eq_iSup]
  obtain ⟨s₀, hs₀⟩ := hne
  have hs₀' : u.jump s₀ ≠ 0 := (mem_jumpSet_iff_mem_and_jump_ne.mp hs₀).2
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_) (iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ ?_)
  · by_cases h1 : u.jump p.1 = 0
    · rw [h1, zeroExtendDensity_of_eq_zero_left]
      exact ((iInf₂_le (u.jump s₀) hs₀').trans (iInf₂_le (u.jump s₀) hs₀')).trans
        (le_iSup₂_of_le s₀ hs₀ (le_iSup₂_of_le s₀ hs₀ le_rfl))
    · by_cases h2 : u.jump p.2 = 0
      · rw [h2, zeroExtendDensity_of_eq_zero_right]
        exact ((iInf₂_le (u.jump s₀) hs₀').trans (iInf₂_le (u.jump s₀) hs₀')).trans
          (le_iSup₂_of_le s₀ hs₀ (le_iSup₂_of_le s₀ hs₀ le_rfl))
      · rw [zeroExtendDensity_of_ne_zero h h1 h2]
        exact le_iSup₂_of_le p.1 (mem_jumpSet_iff_mem_and_jump_ne.mpr ⟨hp.1, h1⟩)
          (le_iSup₂_of_le p.2 (mem_jumpSet_iff_mem_and_jump_ne.mpr ⟨hp.2, h2⟩) le_rfl)
  · obtain ⟨hs1, hs2⟩ := mem_jumpSet_iff_mem_and_jump_ne.mp hs
    obtain ⟨ht1, ht2⟩ := mem_jumpSet_iff_mem_and_jump_ne.mp ht
    rw [← zeroExtendDensity_of_ne_zero h hs2 ht2]
    exact le_iSup₂_of_le (s, t) ⟨hs1, ht1⟩ le_rfl

/-- Real-valued nonlocal jump energy `nonlocalJumpEnergyReal`: equals
`(nonlocalJumpEnergy a b h u).toReal` when `u.jumpSet.Nonempty`, and takes the infimal value
`sInf (h '' ({x | x ≠ 0} ×ˢ {x | x ≠ 0}))` when `u.jumpSet` is empty. -/
def nonlocalJumpEnergyReal (a b : ℝ) (h : ℝ × ℝ → ℝ) (u : PCFun a b) : ℝ :=
  have := Classical.propDecidable u.jumpSet.Nonempty
  if u.jumpSet.Nonempty then (nonlocalJumpEnergy a b h u).toReal
  else sInf (h '' ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}))
theorem nonlocalJumpEnergyReal_def (a b : ℝ) (h : ℝ × ℝ → ℝ) (u : PCFun a b) :
    nonlocalJumpEnergyReal a b h u =
      (have := Classical.propDecidable u.jumpSet.Nonempty
       if u.jumpSet.Nonempty then (nonlocalJumpEnergy a b h u).toReal
       else sInf (h '' ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}))) := rfl

private lemma nonlocalJumpEnergyReal_of_nonempty {a b : ℝ} (h : ℝ × ℝ → ℝ) {u : PCFun a b}
    (hne : u.jumpSet.Nonempty) :
    nonlocalJumpEnergyReal a b h u = (nonlocalJumpEnergy a b h u).toReal := by
  simp [nonlocalJumpEnergyReal, hne]
private lemma nonlocalJumpEnergyReal_of_not_nonempty {a b : ℝ} (h : ℝ × ℝ → ℝ) {u : PCFun a b}
    (hnot : ¬ u.jumpSet.Nonempty) :
    nonlocalJumpEnergyReal a b h u = sInf (h '' ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0})) := by
  simp [nonlocalJumpEnergyReal, hnot]
private lemma not_lt_nonlocalJumpEnergy_of_not_nonempty {a b : ℝ} (h : ℝ × ℝ → ℝ)
    {u : PCFun a b} (hnot : ¬ u.jumpSet.Nonempty) {y : EReal} :
    ¬ y < nonlocalJumpEnergy a b h u := by
  rw [nonlocalJumpEnergy_eq_iSup, Set.not_nonempty_iff_eq_empty.mp hnot]
  simp [not_lt_bot]

private lemma nonlocalJumpEnergy_eq_finset_max_of_nonempty {a b : ℝ} (h : ℝ × ℝ → ℝ)
    {u : PCFun a b} (hne : u.jumpSet.Nonempty) :
    ∃ s₀ ∈ u.jumpSet, ∃ t₀ ∈ u.jumpSet,
      nonlocalJumpEnergy a b h u = (h (u.jump s₀, u.jump t₀) : EReal) ∧
        ∀ s ∈ u.jumpSet, ∀ t ∈ u.jumpSet, h (u.jump s, u.jump t) ≤ h (u.jump s₀, u.jump t₀) := by
  classical
  let F : Finset ℝ := u.finite_jumpSet.toFinset
  obtain ⟨s₁, hs₁⟩ := hne
  have hs₁F : s₁ ∈ F := u.finite_jumpSet.mem_toFinset.mpr hs₁
  let vals : Finset ℝ := (F ×ˢ F).image (fun p ↦ h (u.jump p.1, u.jump p.2))
  have hvals_ne : vals.Nonempty :=
    Finset.Nonempty.image ⟨(s₁, s₁), Finset.mem_product.mpr ⟨hs₁F, hs₁F⟩⟩ _
  obtain ⟨⟨s₀, t₀⟩, hstP, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem vals hvals_ne)
  obtain ⟨hs₀F, ht₀F⟩ := Finset.mem_product.mp hstP
  have hs₀ : s₀ ∈ u.jumpSet := u.finite_jumpSet.mem_toFinset.mp hs₀F
  have ht₀ : t₀ ∈ u.jumpSet := u.finite_jumpSet.mem_toFinset.mp ht₀F
  have hall : ∀ s ∈ u.jumpSet, ∀ t ∈ u.jumpSet,
      h (u.jump s, u.jump t) ≤ h (u.jump s₀, u.jump t₀) := fun s hs t ht ↦
    hmax ▸ Finset.le_max' vals _ (Finset.mem_image.mpr ⟨(s, t),
      Finset.mem_product.mpr ⟨u.finite_jumpSet.mem_toFinset.mpr hs,
        u.finite_jumpSet.mem_toFinset.mpr ht⟩, rfl⟩)
  refine ⟨s₀, hs₀, t₀, ht₀, ?_, hall⟩
  rw [nonlocalJumpEnergy_eq_iSup]
  exact le_antisymm
    (iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ EReal.coe_le_coe_iff.mpr (hall s hs t ht))
    (le_iSup₂_of_le s₀ hs₀ (le_iSup₂_of_le t₀ ht₀ le_rfl))

/-- Whenever `u.jumpSet` is nonempty, `nonlocalJumpEnergy a b h u` is finite and equals
`(nonlocalJumpEnergyReal a b h u : EReal)`. -/
theorem coe_nonlocalJumpEnergyReal_of_nonempty {a b : ℝ} (h : ℝ × ℝ → ℝ) {u : PCFun a b}
    (hne : u.jumpSet.Nonempty) :
    (nonlocalJumpEnergyReal a b h u : EReal) = nonlocalJumpEnergy a b h u := by
  obtain ⟨_, _, _, _, heq, _⟩ := nonlocalJumpEnergy_eq_finset_max_of_nonempty h hne
  rw [nonlocalJumpEnergyReal_of_nonempty h hne, heq, EReal.toReal_coe]

private lemma sInf_le_nonlocalJumpEnergyReal {a b : ℝ} {h : ℝ × ℝ → ℝ}
    (hbdd : BddBelow (h '' ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}))) (u : PCFun a b) :
    sInf (h '' ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0})) ≤ nonlocalJumpEnergyReal a b h u := by
  by_cases hne : u.jumpSet.Nonempty
  · obtain ⟨s₀, hs₀, t₀, ht₀, heq, _⟩ := nonlocalJumpEnergy_eq_finset_max_of_nonempty h hne
    rw [nonlocalJumpEnergyReal_of_nonempty h hne, heq, EReal.toReal_coe]
    exact csInf_le hbdd ⟨(u.jump s₀, u.jump t₀),
      ⟨(mem_jumpSet_iff_mem_and_jump_ne.mp hs₀).2, (mem_jumpSet_iff_mem_and_jump_ne.mp ht₀).2⟩, rfl⟩
  · rw [nonlocalJumpEnergyReal_of_not_nonempty h hne]

/-- Full-square `(a, b) × (a, b)` `μH[0]`-essential supremum representation of
`nonlocalJumpEnergyReal` for any bounded-below density `h : ℝ × ℝ → ℝ` and any `u ∈ PC(a, b)`. -/
theorem nonlocalJumpEnergyReal_eq_full_essSup {a b : ℝ} {h : ℝ × ℝ → ℝ}
    (hbdd : BddBelow (h '' ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}))) (u : PCFun a b) :
    essSup (fun p : ℝ × ℝ ↦
        if u.jump p.1 ≠ 0 ∧ u.jump p.2 ≠ 0 then h (u.jump p.1, u.jump p.2)
        else sInf (h '' ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0})))
      ((Measure.hausdorffMeasure 0 : Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo a b)) =
      nonlocalJumpEnergyReal a b h u := by
  set m₀ := sInf (h '' ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}))
  let F : ℝ × ℝ → ℝ := fun p ↦
    if u.jump p.1 ≠ 0 ∧ u.jump p.2 ≠ 0 then h (u.jump p.1, u.jump p.2) else m₀
  set R := nonlocalJumpEnergyReal a b h u
  have hab : a < b := u.isPiecewiseConstantOn.lt
  have hQ_meas : MeasurableSet (Ioo a b ×ˢ Ioo a b) :=
    isOpen_Ioo.measurableSet.prod isOpen_Ioo.measurableSet
  have hle_R : ∀ p ∈ Ioo a b ×ˢ Ioo a b, F p ≤ R := by
    rintro ⟨s, t⟩ ⟨hs_ab, ht_ab⟩
    dsimp only [F]; split_ifs with hst
    · have hs_j := mem_jumpSet_iff_mem_and_jump_ne.mpr ⟨hs_ab, hst.1⟩
      have ht_j := mem_jumpSet_iff_mem_and_jump_ne.mpr ⟨ht_ab, hst.2⟩
      obtain ⟨w₁, _, w₂, _, heq, hall⟩ := nonlocalJumpEnergy_eq_finset_max_of_nonempty h ⟨s, hs_j⟩
      have hR_eq : R = h (u.jump w₁, u.jump w₂) := by
        dsimp only [R]; rw [nonlocalJumpEnergyReal_of_nonempty h ⟨s, hs_j⟩, heq, EReal.toReal_coe]
      rw [hR_eq]
      exact hall s hs_j t ht_j
    · exact sInf_le_nonlocalJumpEnergyReal hbdd u
  have hatt : ∃ p₀ ∈ Ioo a b ×ˢ Ioo a b, F p₀ = R := by
    by_cases hne : u.jumpSet.Nonempty
    · obtain ⟨s₀, hs₀, t₀, ht₀, heq, _⟩ := nonlocalJumpEnergy_eq_finset_max_of_nonempty h hne
      obtain ⟨hs₀_ab, hs₀_ne⟩ := mem_jumpSet_iff_mem_and_jump_ne.mp hs₀
      obtain ⟨ht₀_ab, ht₀_ne⟩ := mem_jumpSet_iff_mem_and_jump_ne.mp ht₀
      refine ⟨(s₀, t₀), ⟨hs₀_ab, ht₀_ab⟩, ?_⟩
      have hF_eq : F (s₀, t₀) = h (u.jump s₀, u.jump t₀) := by simp [F, hs₀_ne, ht₀_ne]
      have hR_eq : R = h (u.jump s₀, u.jump t₀) := by
        dsimp only [R]; rw [nonlocalJumpEnergyReal_of_nonempty h hne, heq, EReal.toReal_coe]
      rw [hF_eq, hR_eq]
    · refine ⟨((a + b) / 2, (a + b) / 2), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        ?_⟩
      have h0 : u.jump ((a + b) / 2) = 0 := by
        by_contra hj
        exact hne ⟨(a + b) / 2,
          mem_jumpSet_iff_mem_and_jump_ne.mpr ⟨⟨by linarith, by linarith⟩, hj⟩⟩
      have hF_eq : F ((a + b) / 2, (a + b) / 2) = m₀ := by simp [F, h0]
      rw [hF_eq, show R = m₀ from nonlocalJumpEnergyReal_of_not_nonempty h hne]
  obtain ⟨p₀, hp₀, hp₀_eq⟩ := hatt
  rw [essSup_eq_sInf]
  have hR_mem : R ∈ {c : ℝ | ((Measure.hausdorffMeasure 0 : Measure (ℝ × ℝ)).restrict
      (Ioo a b ×ˢ Ioo a b)) {x | c < F x} = 0} := by
    simp only [Set.mem_ofPred_eq, Measure.restrict_apply' hQ_meas]
    have hemp : {x : ℝ × ℝ | R < F x} ∩ (Ioo a b ×ˢ Ioo a b) = ∅ := by
      ext x; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun hlt hx ↦ hlt.not_ge (hle_R x hx)
    rw [hemp, measure_empty]
  have hR_low : ∀ c ∈ {c : ℝ | ((Measure.hausdorffMeasure 0 : Measure (ℝ × ℝ)).restrict
      (Ioo a b ×ˢ Ioo a b)) {x | c < F x} = 0}, R ≤ c := by
    intro c hc
    simp only [Set.mem_ofPred_eq, Measure.restrict_apply' hQ_meas] at hc
    by_contra hlt; push Not at hlt
    have hsub : ({p₀} : Set (ℝ × ℝ)) ⊆ {x : ℝ × ℝ | c < F x} ∩ (Ioo a b ×ˢ Ioo a b) := by
      intro x hx; rw [mem_singleton_iff] at hx; subst hx
      exact ⟨by simpa [hp₀_eq] using hlt, hp₀⟩
    exact hausdorffMeasure_zero_ne_zero_singleton p₀ (measure_mono_null hsub hc)
  exact le_antisymm (csInf_le ⟨R, hR_low⟩ hR_mem) (le_csInf ⟨R, hR_mem⟩ hR_low)

/-- Order-isomorphism postcomposition commutes with `nonlocalJumpEnergyEReal`. -/
theorem nonlocalJumpEnergyEReal_comp_orderIso {a b : ℝ} (h : ℝ × ℝ → EReal)
    (φ : EReal ≃o EReal) (u : PCFun a b) :
    nonlocalJumpEnergyEReal a b (fun p ↦ φ (h p)) u = φ (nonlocalJumpEnergyEReal a b h u) := by
  rw [nonlocalJumpEnergyEReal_eq_iSup, nonlocalJumpEnergyEReal_eq_iSup]
  simp only [OrderIso.map_iSup]

/-- Stability of nonempty jump sets under `L¹(a, b)` convergence in `PCFun a b`: if `u_n → u_lim`
and `u_lim` has at least one jump point in `(a, b)`, then `(u n).jumpSet` is nonempty for all
sufficiently large `n`. -/
theorem eventually_jumpSet_nonempty_of_tendsto {a b : ℝ} {u : ℕ → PCFun a b} {u_lim : PCFun a b}
    (htend : Tendsto u atTop (𝓝 u_lim)) (hne : u_lim.jumpSet.Nonempty) :
    ∀ᶠ n in atTop, (u n).jumpSet.Nonempty := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨φ, hφ_mono, hφ_empty⟩ := Filter.extraction_of_frequently_atTop hnot
  have hab : a < b := u_lim.isPiecewiseConstantOn.lt
  have hc_ex : ∀ k : ℕ, ∃ c : ℝ,
      ∀ᵐ x ∂volume.restrict (Ioo a b), ((u (φ k)).toL1 : ℝ → ℝ) x = c := fun k ↦ by
    have hemp : pcJumpSet a b ((u (φ k)).toL1 : ℝ → ℝ) = ∅ := by
      rw [← PCFun.jumpSet_def]; exact Set.not_nonempty_iff_eq_empty.mp (hφ_empty k)
    exact (u (φ k)).isPiecewiseConstantOn.ae_eq_const_of_disjoint_pcJumpSet hab Subset.rfl
      (by rw [hemp]; exact Set.disjoint_left.mpr fun _ h ↦ False.elim h)
  choose c hc using hc_ex
  have htend_L1 : Tendsto (fun k ↦ (u (φ k)).toL1) atTop (𝓝 u_lim.toL1) :=
    (PCFun.tendsto_iff_tendsto_toL1.mp htend).comp hφ_mono.tendsto_atTop
  obtain ⟨ψ, _, hae_lim⟩ := (tendstoInMeasure_of_tendsto_Lp htend_L1).exists_seq_tendsto_ae
  have hae_const : ∀ᵐ x ∂volume.restrict (Ioo a b),
      ∀ m : ℕ, ((u (φ (ψ m))).toL1 : ℝ → ℝ) x = c (ψ m) := ae_all_iff.mpr fun m ↦ hc (ψ m)
  have hcomb := hae_lim.and hae_const
  have hvol_ne : (volume.restrict (Ioo a b)) univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hex : ∃ x₀ : ℝ,
      Tendsto (fun m ↦ ((u (φ (ψ m))).toL1 : ℝ → ℝ) x₀) atTop (𝓝 ((u_lim.toL1 : ℝ → ℝ) x₀)) ∧
        ∀ m : ℕ, ((u (φ (ψ m))).toL1 : ℝ → ℝ) x₀ = c (ψ m) := by
    by_contra hall
    have hfalse : ∀ᵐ _ ∂volume.restrict (Ioo a b), False :=
      hcomb.mono fun x hx ↦ hall ⟨x, hx.1, hx.2⟩
    rw [ae_iff] at hfalse; simp only [not_false_eq_true, Set.ofPred_true] at hfalse
    exact hvol_ne hfalse
  obtain ⟨x₀, hx₀_lim, hx₀_eq⟩ := hex
  have hc_lim : Tendsto (fun m ↦ c (ψ m)) atTop (𝓝 ((u_lim.toL1 : ℝ → ℝ) x₀)) :=
    hx₀_lim.congr hx₀_eq
  have hulim_const : (u_lim.toL1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun _ ↦ (u_lim.toL1 : ℝ → ℝ) x₀ := by
    filter_upwards [hae_lim, hae_const] with x hx_lim hx_eq
    exact tendsto_nhds_unique (hx_lim.congr hx_eq) hc_lim
  have hsub_empty : pcJumpSet a b (u_lim.toL1 : ℝ → ℝ) ⊆ (∅ : Set ℝ) := by
    rw [pcJumpSet_congr_ae hulim_const]
    exact IsPiecewiseConstantOn.pcJumpSet_subset_of_ae_const finite_empty
      fun _ _ _ _ _ ↦ ⟨(u_lim.toL1 : ℝ → ℝ) x₀, Eventually.of_forall fun _ ↦ rfl⟩
  obtain ⟨s₀, hs₀⟩ := hne
  rw [PCFun.jumpSet_def] at hs₀
  exact hsub_empty hs₀

private lemma eventually_nhds_jumpSet_nonempty {a b : ℝ} {u_lim : PCFun a b}
    (hne : u_lim.jumpSet.Nonempty) : ∀ᶠ u in 𝓝 u_lim, u.jumpSet.Nonempty := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hex : ∀ n : ℕ, ∃ v : PCFun a b,
      dist v u_lim < 1 / ((n : ℝ) + 1) ∧ ¬ v.jumpSet.Nonempty := fun n ↦ by
    obtain ⟨v, hv_not, hv_ball⟩ :=
      (hnot.and_eventually (Metric.ball_mem_nhds u_lim
        (one_div_pos.mpr (Nat.cast_add_one_pos n)))).exists
    exact ⟨v, Metric.mem_ball.mp hv_ball, hv_not⟩
  choose v hv_dist hv_empty using hex
  have htend : Tendsto v atTop (𝓝 u_lim) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hv_dist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n, hn⟩ := (eventually_jumpSet_nonempty_of_tendsto htend hne).exists
  exact hv_empty n hn

private lemma nonlocalJumpEnergyReal_arctan_of_nonempty {a b : ℝ} (h : ℝ × ℝ → ℝ) {u : PCFun a b}
    (hne : u.jumpSet.Nonempty) :
    nonlocalJumpEnergyReal a b (fun p ↦ Real.arctan (h p)) u =
      Real.arctan (nonlocalJumpEnergyReal a b h u) := by
  obtain ⟨s₀, hs₀, t₀, ht₀, heq, hall⟩ := nonlocalJumpEnergy_eq_finset_max_of_nonempty h hne
  have heq_arc : nonlocalJumpEnergy a b (fun p ↦ Real.arctan (h p)) u =
      (Real.arctan (h (u.jump s₀, u.jump t₀)) : EReal) := by
    rw [nonlocalJumpEnergy_eq_iSup]
    exact le_antisymm
      (iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦
        EReal.coe_le_coe_iff.mpr (Real.arctan_mono (hall s hs t ht)))
      (le_iSup₂_of_le s₀ hs₀ (le_iSup₂_of_le t₀ ht₀ le_rfl))
  rw [nonlocalJumpEnergyReal_of_nonempty h hne, heq, EReal.toReal_coe,
    nonlocalJumpEnergyReal_of_nonempty _ hne, heq_arc, EReal.toReal_coe]

/-- Replacing `h : ℝ × ℝ → ℝ` by `p ↦ Real.arctan (h p)` preserves `L¹(a, b)` lower semicontinuity
of `nonlocalJumpEnergy a b`. -/
theorem lowerSemicontinuous_nonlocalJumpEnergy_arctan_iff {a b : ℝ} (h : ℝ × ℝ → ℝ) :
    LowerSemicontinuous (nonlocalJumpEnergy a b (fun p ↦ Real.arctan (h p))) ↔
      LowerSemicontinuous (nonlocalJumpEnergy a b h) := by
  constructor
  · intro hlsc_arc u_lim y hy
    by_cases hne : u_lim.jumpSet.Nonempty
    · rw [← coe_nonlocalJumpEnergyReal_of_nonempty h hne] at hy
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_real_btwn_ereal hy
      have harc_lt : (Real.arctan q : EReal) <
          nonlocalJumpEnergy a b (fun p ↦ Real.arctan (h p)) u_lim := by
        rw [← coe_nonlocalJumpEnergyReal_of_nonempty _ hne,
          nonlocalJumpEnergyReal_arctan_of_nonempty h hne, EReal.coe_lt_coe_iff,
          Real.arctan_lt_arctan_iff]
        exact EReal.coe_lt_coe_iff.mp hq_lt
      filter_upwards [eventually_nhds_jumpSet_nonempty hne,
        hlsc_arc u_lim (Real.arctan q : EReal) harc_lt] with u hu_ne hu_gt
      have hu_lt : (Real.arctan q : EReal) <
          nonlocalJumpEnergy a b (fun p ↦ Real.arctan (h p)) u := hu_gt
      rw [← coe_nonlocalJumpEnergyReal_of_nonempty _ hu_ne,
        nonlocalJumpEnergyReal_arctan_of_nonempty h hu_ne, EReal.coe_lt_coe_iff,
        Real.arctan_lt_arctan_iff] at hu_lt
      rw [← coe_nonlocalJumpEnergyReal_of_nonempty h hu_ne]
      exact hq_gt.trans (EReal.coe_lt_coe_iff.mpr hu_lt)
    · exact absurd hy (not_lt_nonlocalJumpEnergy_of_not_nonempty h hne)
  · intro hlsc u_lim y hy
    by_cases hne : u_lim.jumpSet.Nonempty
    · rw [← coe_nonlocalJumpEnergyReal_of_nonempty _ hne,
        nonlocalJumpEnergyReal_arctan_of_nonempty h hne] at hy
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_real_btwn_ereal hy
      set r₀ := nonlocalJumpEnergyReal a b h u_lim
      have hq_lt_r : q < Real.arctan r₀ := EReal.coe_lt_coe_iff.mp hq_lt
      let q' : ℝ := max q ((Real.arctan r₀ + -(Real.pi / 2)) / 2)
      have hq'_gt : y < (q' : EReal) :=
        hq_gt.trans_le (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
      have hq'_lt : q' < Real.arctan r₀ :=
        max_lt hq_lt_r (by linarith [Real.neg_pi_div_two_lt_arctan r₀])
      have hq'_low : -(Real.pi / 2) < q' :=
        (by linarith [Real.neg_pi_div_two_lt_arctan r₀] :
          -(Real.pi / 2) < (Real.arctan r₀ + -(Real.pi / 2)) / 2).trans_le (le_max_right _ _)
      have hq'_high : q' < Real.pi / 2 := hq'_lt.trans (Real.arctan_lt_pi_div_two r₀)
      have htan_lt : (Real.tan q' : EReal) < nonlocalJumpEnergy a b h u_lim := by
        rw [← coe_nonlocalJumpEnergyReal_of_nonempty h hne, EReal.coe_lt_coe_iff]
        rwa [← Real.arctan_lt_arctan_iff, Real.arctan_tan hq'_low hq'_high]
      filter_upwards [eventually_nhds_jumpSet_nonempty hne,
        hlsc u_lim (Real.tan q' : EReal) htan_lt] with u hu_ne hu_gt
      have hu_lt : (Real.tan q' : EReal) < nonlocalJumpEnergy a b h u := hu_gt
      rw [← coe_nonlocalJumpEnergyReal_of_nonempty h hu_ne, EReal.coe_lt_coe_iff] at hu_lt
      rw [← coe_nonlocalJumpEnergyReal_of_nonempty _ hu_ne,
        nonlocalJumpEnergyReal_arctan_of_nonempty h hu_ne]
      refine hq'_gt.trans (EReal.coe_lt_coe_iff.mpr ?_)
      rwa [← Real.arctan_tan hq'_low hq'_high, Real.arctan_lt_arctan_iff]
    · exact absurd hy (not_lt_nonlocalJumpEnergy_of_not_nonempty _ hne)

end NonlocalEnergy

/-! ### 2. Diagonal-Envelope Invariance and Canonical Step Function Energies -/

section EnvelopeAndStepEnergies

/-- Replacing any extended-real density `h` by `diagEnvelopeEReal h` leaves
`nonlocalJumpEnergyEReal a b` unchanged on every `u ∈ PC(a, b)`. -/
theorem nonlocalJumpEnergyEReal_diagEnvelopeEReal {a b : ℝ} (h : ℝ × ℝ → EReal) (u : PCFun a b) :
    nonlocalJumpEnergyEReal a b (diagEnvelopeEReal h) u = nonlocalJumpEnergyEReal a b h u := by
  refine le_antisymm ?_ (nonlocalJumpEnergyEReal_mono (fun _ _ _ _ ↦ le_diagEnvelopeEReal h _) u)
  rw [nonlocalJumpEnergyEReal_eq_iSup, nonlocalJumpEnergyEReal_eq_iSup]
  refine iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ ?_
  rw [diagEnvelopeEReal_eq_max]
  exact max_le
    (max_le (le_iSup₂_of_le s hs (le_iSup₂_of_le s hs le_rfl))
      (le_iSup₂_of_le t ht (le_iSup₂_of_le t ht le_rfl)))
    (max_le (le_iSup₂_of_le t ht (le_iSup₂_of_le s hs le_rfl))
      (le_iSup₂_of_le s hs (le_iSup₂_of_le t ht le_rfl)))
/-- Replacing any real-valued density `h` by `diagEnvelope h` leaves `nonlocalJumpEnergy a b`
unchanged on every `u ∈ PC(a, b)`. -/
theorem nonlocalJumpEnergy_diagEnvelope {a b : ℝ} (h : ℝ × ℝ → ℝ) (u : PCFun a b) :
    nonlocalJumpEnergy a b (diagEnvelope h) u = nonlocalJumpEnergy a b h u := by
  rw [nonlocalJumpEnergy_def, nonlocalJumpEnergy_def]
  have hcoe : (fun p : ℝ × ℝ ↦ (diagEnvelope h p : EReal)) =
      diagEnvelopeEReal (fun p ↦ (h p : EReal)) := funext fun p ↦ (diagEnvelopeEReal_coe h p).symm
  rw [hcoe]
  exact nonlocalJumpEnergyEReal_diagEnvelopeEReal (fun p ↦ (h p : EReal)) u
/-- Exact evaluation of `nonlocalJumpEnergyEReal` on a two-jump step function `twoJumpStep` for a
symmetric, diagonal density `h`: `H(u) = h(w, v)`. -/
theorem nonlocalJumpEnergyEReal_twoJumpStep {a b t₀ t₁ : ℝ} {h : ℝ × ℝ → EReal}
    (hdiag : IsDiagDensityEReal h) (z : ℝ) {w v : ℝ} (hw : w ≠ 0) (hv : v ≠ 0)
    (ht₀ : a < t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ < b) :
    nonlocalJumpEnergyEReal a b h
        (PCFun.ofFun (twoJumpStep z w v t₀ t₁)
          (isPiecewiseConstantOn_twoJumpStep z w v ht₀ ht₀₁ ht₁)) = h (w, v) := by
  have hpc := isPiecewiseConstantOn_twoJumpStep z w v ht₀ ht₀₁ ht₁
  rw [nonlocalJumpEnergyEReal_eq_iSup, PCFun.jumpSet_ofFun,
    pcJumpSet_twoJumpStep z hw hv ht₀ ht₀₁ ht₁]
  have hj0 : (PCFun.ofFun (twoJumpStep z w v t₀ t₁) hpc).jump t₀ = w := by
    rw [PCFun.jump_ofFun hpc ⟨ht₀, ht₀₁.trans ht₁⟩, approxJump_twoJumpStep_left z w v ht₀₁]
  have hj1 : (PCFun.ofFun (twoJumpStep z w v t₀ t₁) hpc).jump t₁ = v := by
    rw [PCFun.jump_ofFun hpc ⟨ht₀.trans ht₀₁, ht₁⟩, approxJump_twoJumpStep_right z w v ht₀₁]
  obtain ⟨hsym, hle⟩ := isDiagDensityEReal_iff.mp hdiag
  rw [isSymmDensity_iff] at hsym
  refine le_antisymm (iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ ?_)
    (le_iSup₂_of_le t₀ (Or.inl rfl) (le_iSup₂_of_le t₁ (Or.inr rfl) (by rw [hj0, hj1])))
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · rw [hj0]; exact hle w v hw hv
  · rw [hj0, hj1]
  · rw [hj0, hj1, hsym v w hv hw]
  · rw [hj1, hsym w v hw hv]; exact hle v w hv hw
/-- Real-valued density specialization of `nonlocalJumpEnergyEReal_twoJumpStep`. -/
theorem nonlocalJumpEnergy_twoJumpStep {a b t₀ t₁ : ℝ} {h : ℝ × ℝ → ℝ}
    (hdiag : IsDiagDensity h) (z : ℝ) {w v : ℝ} (hw : w ≠ 0) (hv : v ≠ 0)
    (ht₀ : a < t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ < b) :
    nonlocalJumpEnergy a b h
        (PCFun.ofFun (twoJumpStep z w v t₀ t₁)
          (isPiecewiseConstantOn_twoJumpStep z w v ht₀ ht₀₁ ht₁)) = (h (w, v) : EReal) :=
  nonlocalJumpEnergyEReal_twoJumpStep (isDiagDensityEReal_coe_iff.mpr hdiag) z hw hv ht₀ ht₀₁ ht₁
/-- Exact evaluation of `nonlocalJumpEnergyEReal` on a three-jump step function `threeJumpStep`
for a symmetric, diagonal density `h`: `H(u) = max (max (h(y, w₁)) (h(y, w₂))) (h(w₁, w₂))`. -/
theorem nonlocalJumpEnergyEReal_threeJumpStep {a b t₀ t₁ t₂ : ℝ} {h : ℝ × ℝ → EReal}
    (hdiag : IsDiagDensityEReal h) (z : ℝ) {y w₁ w₂ : ℝ}
    (hy : y ≠ 0) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (ht₀ : a < t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < b) :
    nonlocalJumpEnergyEReal a b h
        (PCFun.ofFun (threeJumpStep z y w₁ w₂ t₀ t₁ t₂)
          (isPiecewiseConstantOn_threeJumpStep z y w₁ w₂ ht₀ ht₀₁ ht₁₂ ht₂)) =
      max (max (h (y, w₁)) (h (y, w₂))) (h (w₁, w₂)) := by
  have hpc := isPiecewiseConstantOn_threeJumpStep z y w₁ w₂ ht₀ ht₀₁ ht₁₂ ht₂
  rw [nonlocalJumpEnergyEReal_eq_iSup, PCFun.jumpSet_ofFun,
    pcJumpSet_threeJumpStep z hy hw₁ hw₂ ht₀ ht₀₁ ht₁₂ ht₂]
  have hj0 : (PCFun.ofFun (threeJumpStep z y w₁ w₂ t₀ t₁ t₂) hpc).jump t₀ = y := by
    rw [PCFun.jump_ofFun hpc ⟨ht₀, (ht₀₁.trans ht₁₂).trans ht₂⟩,
      approxJump_threeJumpStep_0 z y w₁ w₂ ht₀₁]
  have hj1 : (PCFun.ofFun (threeJumpStep z y w₁ w₂ t₀ t₁ t₂) hpc).jump t₁ = w₁ := by
    rw [PCFun.jump_ofFun hpc ⟨ht₀.trans ht₀₁, ht₁₂.trans ht₂⟩,
      approxJump_threeJumpStep_1 z y w₁ w₂ ht₀₁ ht₁₂]
  have hj2 : (PCFun.ofFun (threeJumpStep z y w₁ w₂ t₀ t₁ t₂) hpc).jump t₂ = w₂ := by
    rw [PCFun.jump_ofFun hpc ⟨(ht₀.trans ht₀₁).trans ht₁₂, ht₂⟩,
      approxJump_threeJumpStep_2 z y w₁ w₂ ht₀₁ ht₁₂]
  obtain ⟨hsym, hle⟩ := isDiagDensityEReal_iff.mp hdiag
  rw [isSymmDensity_iff] at hsym
  refine le_antisymm (iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ ?_)
    (max_le (max_le (le_iSup₂_of_le t₀ (Or.inl rfl)
        (le_iSup₂_of_le t₁ (Or.inr (Or.inl rfl)) (by rw [hj0, hj1])))
      (le_iSup₂_of_le t₀ (Or.inl rfl)
        (le_iSup₂_of_le t₂ (Or.inr (Or.inr rfl)) (by rw [hj0, hj2]))))
      (le_iSup₂_of_le t₁ (Or.inr (Or.inl rfl))
        (le_iSup₂_of_le t₂ (Or.inr (Or.inr rfl)) (by rw [hj1, hj2]))))
  rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
  · rw [hj0]; exact (hle y w₁ hy hw₁).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  · rw [hj0, hj1]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  · rw [hj0, hj2]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  · rw [hj0, hj1, hsym w₁ y hw₁ hy]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  · rw [hj1]; exact (hle w₁ w₂ hw₁ hw₂).trans (le_max_right _ _)
  · rw [hj1, hj2]; exact le_max_right _ _
  · rw [hj0, hj2, hsym w₂ y hw₂ hy]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  · rw [hj1, hj2, hsym w₂ w₁ hw₂ hw₁]; exact le_max_right _ _
  · rw [hj2, hsym w₁ w₂ hw₁ hw₂]; exact (hle w₂ w₁ hw₂ hw₁).trans (le_max_right _ _)
/-- Real-valued density specialization of `nonlocalJumpEnergyEReal_threeJumpStep`. -/
theorem nonlocalJumpEnergy_threeJumpStep {a b t₀ t₁ t₂ : ℝ} {h : ℝ × ℝ → ℝ}
    (hdiag : IsDiagDensity h) (z : ℝ) {y w₁ w₂ : ℝ}
    (hy : y ≠ 0) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (ht₀ : a < t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < b) :
    nonlocalJumpEnergy a b h
        (PCFun.ofFun (threeJumpStep z y w₁ w₂ t₀ t₁ t₂)
          (isPiecewiseConstantOn_threeJumpStep z y w₁ w₂ ht₀ ht₀₁ ht₁₂ ht₂)) =
      ((max (max (h (y, w₁)) (h (y, w₂))) (h (w₁, w₂)) : ℝ) : EReal) := by
  rw [ereal_coe_max₂, ereal_coe_max₂]
  exact nonlocalJumpEnergyEReal_threeJumpStep (isDiagDensityEReal_coe_iff.mpr hdiag) z
    hy hw₁ hw₂ ht₀ ht₀₁ ht₁₂ ht₂

end EnvelopeAndStepEnergies

/-! ### 3. Main Characterization of `L¹(a, b)` Lower Semicontinuity -/

section MainCharacterization

private lemma exists_isolated_radius_Ioo {c d r : ℝ} {F : Set ℝ} (hF : F.Finite)
    (hr : r ∈ Ioo c d) :
    ∃ δ > 0, Ioo (r - δ) (r + δ) ⊆ Ioo c d ∧ Disjoint (F \ {r}) (Ioo (r - δ) (r + δ)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.sdiff hF.sdiff.isClosed) r
    ⟨hr, fun (h : r ∈ F \ {r}) ↦ h.2 rfl⟩
  have hsub : Ioo (r - δ) (r + δ) ⊆ Ioo c d \ (F \ {r}) := fun x hx ↦ hball
    (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  exact ⟨δ, hδ, hsub.trans sdiff_subset,
    Set.disjoint_left.mpr fun _ hxF hxI ↦ (hsub hxI).2 hxF⟩
private lemma exists_good_eps_four_shifts {t t' δ₀ : ℝ} (hδ₀ : 0 < δ₀) {Bad : Set ℝ}
    (hBad : volume Bad = 0) :
    ∃ ε ∈ Ioo 0 δ₀, t - ε ∉ Bad ∧ t + ε ∉ Bad ∧ t' - ε ∉ Bad ∧ t' + ε ∉ Bad := by
  have hplus : ∀ r : ℝ, volume ((fun ε : ℝ ↦ r + ε) ⁻¹' Bad) = 0 := fun r ↦ by
    rw [measure_preimage_add, hBad]
  have hminus : ∀ r : ℝ, volume ((fun ε : ℝ ↦ r - ε) ⁻¹' Bad) = 0 := fun r ↦ by
    have hpre : (fun ε : ℝ ↦ r - ε) ⁻¹' Bad = ((-1 : ℝ) * ·) ⁻¹' ((r + ·) ⁻¹' Bad) := by
      ext ε; simp [sub_eq_add_neg]
    rw [hpre, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0),
      measure_preimage_add, hBad, mul_zero]
  let U : Set ℝ := ((fun ε ↦ t - ε) ⁻¹' Bad) ∪ ((fun ε ↦ t + ε) ⁻¹' Bad) ∪
    ((fun ε ↦ t' - ε) ⁻¹' Bad) ∪ ((fun ε ↦ t' + ε) ⁻¹' Bad)
  have hU : volume U = 0 :=
    measure_union_null (measure_union_null (measure_union_null (hminus t) (hplus t)) (hminus t'))
      (hplus t')
  have hI_ne : volume (Ioo 0 δ₀) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]; exact (ENNReal.ofReal_pos.mpr hδ₀).ne'
  obtain ⟨ε, hεI, hεU⟩ := Set.not_subset.mp fun hsub ↦ hI_ne (measure_mono_null hsub hU)
  exact ⟨ε, hεI, fun h1 ↦ hεU (Or.inl (Or.inl (Or.inl h1))),
    fun h2 ↦ hεU (Or.inl (Or.inl (Or.inr h2))), fun h3 ↦ hεU (Or.inl (Or.inr h3)),
    fun h4 ↦ hεU (Or.inr h4)⟩
private lemma single_jump_diff_eq {a b r ε : ℝ} (u : PCFun a b) (hr : r ∈ u.jumpSet)
    (hε : 0 < ε) (hdisj : Disjoint (u.jumpSet \ {r}) (Ioo (r - ε) (r + ε)))
    (hL_eq : (u.toL1 : ℝ → ℝ) (r + ε) = approxLeftLim (u.toL1 : ℝ → ℝ) (r + ε))
    (hR_eq : (u.toL1 : ℝ → ℝ) (r - ε) = approxRightLim (u.toL1 : ℝ → ℝ) (r - ε))
    (hm_mem : r - ε ∈ Ioo a b) (hp_mem : r + ε ∈ Ioo a b) :
    (u.toL1 : ℝ → ℝ) (r + ε) - (u.toL1 : ℝ → ℝ) (r - ε) = u.jump r := by
  classical
  rw [hL_eq, hR_eq, u.isPiecewiseConstantOn.approxLim_sub_eq_sum_pcJumpSet hm_mem hp_mem
    (by linarith)]
  let F : Finset ℝ := (u.isPiecewiseConstantOn.finite_pcJumpSet.inter_of_left
    (Ioo (r - ε) (r + ε))).toFinset
  have hF_singleton : F = {r} := by
    ext s; simp only [F, Finite.mem_toFinset, mem_inter_iff, Finset.mem_singleton]
    rw [← PCFun.jumpSet_def]
    exact ⟨fun ⟨hs_j, hs_I⟩ ↦ by by_contra hne; exact Set.disjoint_left.mp hdisj ⟨hs_j, hne⟩ hs_I,
      by rintro rfl; exact ⟨hr, by linarith, by linarith⟩⟩
  change ∑ s ∈ F, approxJump (u.toL1 : ℝ → ℝ) s = u.jump r
  rw [hF_singleton, Finset.sum_singleton, PCFun.jump_def]

/-- Sufficiency under `L¹_loc(a, b)` convergence: if `h : ℝ × ℝ → EReal` is symmetric, lower
semicontinuous, and Cartesian submaximal on `(ℝ \ {0}) × (ℝ \ {0})`, and `u_n → u_lim` in
`L¹(c, d)` on every compactly contained subinterval `(c, d) ⊂⊂ (a, b)`, then
`H(u_lim) ≤ liminf_{n → ∞} H(u_n)`. -/
theorem liminf_nonlocalJumpEnergyEReal_ge_of_tendsto_L1_loc {a b : ℝ} {h : ℝ × ℝ → EReal}
    (hsym : IsSymmDensity h)
    (hlsc : LowerSemicontinuousOn h ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}))
    (hc : IsCartesianSubmaximalEReal h)
    {u : ℕ → PCFun a b} {u_lim : PCFun a b}
    (hloc : ∀ c d : ℝ, a < c → c < d → d < b →
      Tendsto (fun n ↦ eLpNorm (((u n).toL1 : ℝ → ℝ) - (u_lim.toL1 : ℝ → ℝ)) 1
        (volume.restrict (Ioo c d))) atTop (𝓝 0)) :
    nonlocalJumpEnergyEReal a b h u_lim ≤
      liminf (fun n ↦ nonlocalJumpEnergyEReal a b h (u n)) atTop := by
  rw [nonlocalJumpEnergyEReal_eq_iSup]
  refine iSup₂_le fun t ht ↦ iSup₂_le fun t' ht' ↦ ?_
  by_contra hlt_top; push Not at hlt_top
  obtain ⟨r, hlim_lt_r, hr_lt⟩ := exists_real_btwn_ereal hlt_top
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_lt_r)
  have ht_ab := mem_jumpSet_iff_mem_and_jump_ne.mp ht
  have ht'_ab := mem_jumpSet_iff_mem_and_jump_ne.mp ht'
  let c : ℝ := (a + min t t') / 2
  let d : ℝ := (max t t' + b) / 2
  have hac : a < c := by dsimp [c]; linarith [lt_min ht_ab.1.1 ht'_ab.1.1]
  have hdb : d < b := by dsimp [d]; linarith [max_lt ht_ab.1.2 ht'_ab.1.2]
  have ht_cd : t ∈ Ioo c d :=
    ⟨by dsimp [c]; linarith [min_le_left t t', lt_min ht_ab.1.1 ht'_ab.1.1],
      by dsimp [d]; linarith [le_max_left t t', max_lt ht_ab.1.2 ht'_ab.1.2]⟩
  have ht'_cd : t' ∈ Ioo c d :=
    ⟨by dsimp [c]; linarith [min_le_right t t', lt_min ht_ab.1.1 ht'_ab.1.1],
      by dsimp [d]; linarith [le_max_right t t', max_lt ht_ab.1.2 ht'_ab.1.2]⟩
  have hcd_sub : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hac.le hdb.le
  obtain ⟨ψ, _, hae_v⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    ((hloc c d hac (ht_cd.1.trans ht_cd.2) hdb).comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
  let v : ℕ → PCFun a b := fun m ↦ u (φ (ψ m))
  obtain ⟨δ₁, hδ₁, hsub₁, hdisj₁⟩ := exists_isolated_radius_Ioo u_lim.finite_jumpSet ht_cd
  obtain ⟨δ₂, hδ₂, hsub₂, hdisj₂⟩ := exists_isolated_radius_Ioo u_lim.finite_jumpSet ht'_cd
  let δ₀ : ℝ := min δ₁ δ₂
  let Good : ℝ → Prop := fun x ↦
    Tendsto (fun m ↦ ((v m).toL1 : ℝ → ℝ) x) atTop (𝓝 ((u_lim.toL1 : ℝ → ℝ) x)) ∧
      (x ∉ u_lim.jumpSet ∧
        (u_lim.toL1 : ℝ → ℝ) x = approxRightLim (u_lim.toL1 : ℝ → ℝ) x ∧
        (u_lim.toL1 : ℝ → ℝ) x = approxLeftLim (u_lim.toL1 : ℝ → ℝ) x) ∧
      ∀ m : ℕ, x ∉ (v m).jumpSet ∧
        ((v m).toL1 : ℝ → ℝ) x = approxRightLim ((v m).toL1 : ℝ → ℝ) x ∧
        ((v m).toL1 : ℝ → ℝ) x = approxLeftLim ((v m).toL1 : ℝ → ℝ) x
  have hae_good : ∀ᵐ x ∂volume.restrict (Ioo c d), Good x :=
    hae_v.and (((PCFun.ae_notMem_jumpSet_and_eq_approxLim u_lim).filter_mono
      (ae_mono (Measure.restrict_mono hcd_sub le_rfl))).and
      (ae_all_iff.mpr fun m ↦ (PCFun.ae_notMem_jumpSet_and_eq_approxLim (v m)).filter_mono
        (ae_mono (Measure.restrict_mono hcd_sub le_rfl))))
  let Bad : Set ℝ := {x ∈ Ioo c d | ¬ Good x}
  have hBad_zero : volume Bad = 0 := by
    rw [ae_restrict_iff' isOpen_Ioo.measurableSet] at hae_good
    have heq : Bad = {x : ℝ | ¬ (x ∈ Ioo c d → Good x)} := by
      ext x; simp only [Bad, Set.mem_ofPred_eq]; tauto
    rw [heq]; exact ae_iff.mp hae_good
  obtain ⟨ε, ⟨hε0, hεδ₀⟩, htm_nb, htp_nb, ht'm_nb, ht'p_nb⟩ :=
    exists_good_eps_four_shifts (lt_min hδ₁ hδ₂) hBad_zero
  have hsub₁' : Ioo (t - ε) (t + ε) ⊆ Ioo (t - δ₁) (t + δ₁) :=
    Ioo_subset_Ioo (by linarith [min_le_left δ₁ δ₂]) (by linarith [min_le_left δ₁ δ₂])
  have hsub₂' : Ioo (t' - ε) (t' + ε) ⊆ Ioo (t' - δ₂) (t' + δ₂) :=
    Ioo_subset_Ioo (by linarith [min_le_right δ₁ δ₂]) (by linarith [min_le_right δ₁ δ₂])
  have htm_cd : t - ε ∈ Ioo c d := hsub₁ ⟨by linarith [min_le_left δ₁ δ₂],
    by linarith [min_le_left δ₁ δ₂]⟩
  have htp_cd : t + ε ∈ Ioo c d := hsub₁ ⟨by linarith [min_le_left δ₁ δ₂],
    by linarith [min_le_left δ₁ δ₂]⟩
  have ht'm_cd : t' - ε ∈ Ioo c d := hsub₂ ⟨by linarith [min_le_right δ₁ δ₂],
    by linarith [min_le_right δ₁ δ₂]⟩
  have ht'p_cd : t' + ε ∈ Ioo c d := hsub₂ ⟨by linarith [min_le_right δ₁ δ₂],
    by linarith [min_le_right δ₁ δ₂]⟩
  have hgood_of : ∀ {x : ℝ}, x ∈ Ioo c d → x ∉ Bad → Good x := fun hx hnb ↦ by
    by_contra h1; exact hnb ⟨hx, h1⟩
  have htm_g := hgood_of htm_cd htm_nb; have htp_g := hgood_of htp_cd htp_nb
  have ht'm_g := hgood_of ht'm_cd ht'm_nb; have ht'p_g := hgood_of ht'p_cd ht'p_nb
  have hdiff_lim₁ : (u_lim.toL1 : ℝ → ℝ) (t + ε) - (u_lim.toL1 : ℝ → ℝ) (t - ε) = u_lim.jump t :=
    single_jump_diff_eq u_lim ht hε0 (hdisj₁.mono_right hsub₁')
      htp_g.2.1.2.2 htm_g.2.1.2.1 (hcd_sub htm_cd) (hcd_sub htp_cd)
  have hdiff_lim₂ :
      (u_lim.toL1 : ℝ → ℝ) (t' + ε) - (u_lim.toL1 : ℝ → ℝ) (t' - ε) = u_lim.jump t' :=
    single_jump_diff_eq u_lim ht' hε0 (hdisj₂.mono_right hsub₂')
      ht'p_g.2.1.2.2 ht'm_g.2.1.2.1 (hcd_sub ht'm_cd) (hcd_sub ht'p_cd)
  let Δ₁ : ℕ → ℝ := fun m ↦ ((v m).toL1 : ℝ → ℝ) (t + ε) - ((v m).toL1 : ℝ → ℝ) (t - ε)
  let Δ₂ : ℕ → ℝ := fun m ↦ ((v m).toL1 : ℝ → ℝ) (t' + ε) - ((v m).toL1 : ℝ → ℝ) (t' - ε)
  have htend_pair : Tendsto (fun m ↦ (Δ₁ m, Δ₂ m)) atTop (𝓝 (u_lim.jump t, u_lim.jump t')) :=
    hdiff_lim₁ ▸ hdiff_lim₂ ▸ (htp_g.1.sub htm_g.1).prodMk_nhds (ht'p_g.1.sub ht'm_g.1)
  have hopenD : IsOpen ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}) := isOpen_ne.prod isOpen_ne
  have hmemD : (u_lim.jump t, u_lim.jump t') ∈ {x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0} :=
    ⟨ht_ab.2, ht'_ab.2⟩
  have hlsc_at : ∀ᶠ q in 𝓝 (u_lim.jump t, u_lim.jump t'), (r : EReal) < h q :=
    hopenD.nhdsWithin_eq hmemD ▸ hlsc (u_lim.jump t, u_lim.jump t') hmemD (r : EReal) hr_lt
  obtain ⟨m, hm_ne, hm_gt⟩ :=
    ((htend_pair.eventually (hopenD.mem_nhds hmemD)).and (htend_pair.eventually hlsc_at)).exists
  classical
  let A : Finset ℝ := ((v m).isPiecewiseConstantOn.finite_pcJumpSet.inter_of_left
    (Ioo (t - ε) (t + ε))).toFinset
  let B : Finset ℝ := ((v m).isPiecewiseConstantOn.finite_pcJumpSet.inter_of_left
    (Ioo (t' - ε) (t' + ε))).toFinset
  have hΔ₁_sum : Δ₁ m = ∑ s ∈ A, (v m).jump s := by
    simp only [Δ₁, (htp_g.2.2 m).2.2, (htm_g.2.2 m).2.1, PCFun.jump_def]
    exact (v m).isPiecewiseConstantOn.approxLim_sub_eq_sum_pcJumpSet
      (hcd_sub htm_cd) (hcd_sub htp_cd) (by linarith)
  have hΔ₂_sum : Δ₂ m = ∑ s ∈ B, (v m).jump s := by
    simp only [Δ₂, (ht'p_g.2.2 m).2.2, (ht'm_g.2.2 m).2.1, PCFun.jump_def]
    exact (v m).isPiecewiseConstantOn.approxLim_sub_eq_sum_pcJumpSet
      (hcd_sub ht'm_cd) (hcd_sub ht'p_cd) (by linarith)
  have hmem_inter : ∀ {I : Set ℝ} {s : ℝ},
      s ∈ ((v m).isPiecewiseConstantOn.finite_pcJumpSet.inter_of_left I).toFinset →
      s ∈ (v m).jumpSet ∧ (v m).jump s ≠ 0 := by
    intro I s hs
    have hs' : s ∈ (v m).jumpSet := by
      rw [PCFun.jumpSet_def]
      exact (((v m).isPiecewiseConstantOn.finite_pcJumpSet.inter_of_left I).mem_toFinset.mp hs).1
    exact ⟨hs', (mem_jumpSet_iff_mem_and_jump_ne.mp hs').2⟩
  have hle_energy : h (Δ₁ m, Δ₂ m) ≤ nonlocalJumpEnergyEReal a b h (v m) := by
    rw [hΔ₁_sum, hΔ₂_sum, nonlocalJumpEnergyEReal_eq_iSup]
    refine (hc.finset_sum_both_le hsym (fun _ hs ↦ (hmem_inter hs).2) (fun _ hs ↦ (hmem_inter hs).2)
      (hΔ₁_sum ▸ hm_ne.1) (hΔ₂_sum ▸ hm_ne.2)).trans
      (iSup₂_le fun s hs ↦ iSup₂_le fun s' hs' ↦ ?_)
    exact le_iSup₂_of_le s
      ((Finset.mem_union.mp hs).elim (fun h1 ↦ (hmem_inter h1).1) (fun h1 ↦ (hmem_inter h1).1))
      (le_iSup₂_of_le s'
        ((Finset.mem_union.mp hs').elim (fun h1 ↦ (hmem_inter h1).1) (fun h1 ↦ (hmem_inter h1).1))
        le_rfl)
  exact (hm_gt.trans_le hle_energy).not_gt (hφ_lt (ψ m))

private lemma lowerSemicontinuous_iff_seq_liminf {X : Type*} [MetricSpace X] {F : X → EReal} :
    LowerSemicontinuous F ↔
      ∀ (u : ℕ → X) (u_lim : X), Tendsto u atTop (𝓝 u_lim) →
        F u_lim ≤ liminf (fun n ↦ F (u n)) atTop := by
  refine ⟨fun hlsc u u_lim htend ↦ ?_, fun hseq u_lim y hy ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨r, hlim_lt, hr_lt⟩ := exists_real_btwn_ereal hlt
    exact hlim_lt.not_ge (le_liminf_of_le (by isBoundedDefault)
      ((htend.eventually (hlsc u_lim (r : EReal) hr_lt)).mono fun _ h ↦ h.le))
  · by_contra hnot; rw [Filter.not_eventually] at hnot; simp only [not_lt] at hnot
    have hex : ∀ n : ℕ, ∃ v : X, dist v u_lim < 1 / ((n : ℝ) + 1) ∧ F v ≤ y := fun n ↦ by
      obtain ⟨v, hFv, hv_b⟩ := (hnot.and_eventually
        (Metric.ball_mem_nhds u_lim (one_div_pos.mpr (Nat.cast_add_one_pos n)))).exists
      exact ⟨v, Metric.mem_ball.mp hv_b, hFv⟩
    choose u hu_dist hu_le using hex
    exact hy.not_ge ((hseq u u_lim (tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hu_dist n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat))).trans
      (liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall hu_le))))

/-- Extended-real lower-semicontinuity characterization on `PC(a, b)`: for `a < b` and any
symmetric, diagonal density `h : ℝ × ℝ → EReal`, `nonlocalJumpEnergyEReal a b h` is lower
semicontinuous with respect to `L¹(a, b)` convergence if and only if `h` is lower semicontinuous
and Cartesian submaximal on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem lowerSemicontinuous_nonlocalJumpEnergyEReal_iff {a b : ℝ} (hab : a < b)
    {h : ℝ × ℝ → EReal} (hdiag : IsDiagDensityEReal h) :
    LowerSemicontinuous (nonlocalJumpEnergyEReal a b h) ↔
      LowerSemicontinuousOn h ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}) ∧
        IsCartesianSubmaximalEReal h := by
  constructor
  · intro hlsc
    refine ⟨?_, ?_⟩
    · let t₀ : ℝ := (2 * a + b) / 3
      let t₁ : ℝ := (a + 2 * b) / 3
      have ht₀ : a < t₀ := by dsimp [t₀]; linarith
      have ht₀₁ : t₀ < t₁ := by dsimp [t₀, t₁]; linarith
      have ht₁ : t₁ < b := by dsimp [t₁]; linarith
      let Φ : ℝ × ℝ → PCFun a b := fun q ↦
        PCFun.ofFun (twoJumpStep 0 q.1 q.2 t₀ t₁)
          (isPiecewiseConstantOn_twoJumpStep 0 q.1 q.2 ht₀ ht₀₁ ht₁)
      have hΦ_cont : Continuous Φ := continuous_iff_seqContinuous.mpr fun pq p₀ hpq ↦
        tendsto_ofFun_twoJumpStep 0 ht₀ ht₀₁ ht₁ (continuous_fst.continuousAt.tendsto.comp hpq)
          (continuous_snd.continuousAt.tendsto.comp hpq)
      have hlsc_comp := (hlsc.comp hΦ_cont).lowerSemicontinuousOn
        ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0})
      intro ⟨w, v⟩ ⟨hw, hv⟩ y hy
      have heq_wv : nonlocalJumpEnergyEReal a b h (Φ (w, v)) = h (w, v) :=
        nonlocalJumpEnergyEReal_twoJumpStep hdiag 0 hw hv ht₀ ht₀₁ ht₁
      have hy' : y < nonlocalJumpEnergyEReal a b h (Φ (w, v)) := by rwa [heq_wv]
      filter_upwards [hlsc_comp (w, v) ⟨hw, hv⟩ y hy', self_mem_nhdsWithin] with
        ⟨w', v'⟩ hgt ⟨hw', hv'⟩
      have hlt' : y < nonlocalJumpEnergyEReal a b h (Φ (w', v')) := hgt
      rwa [nonlocalJumpEnergyEReal_twoJumpStep hdiag 0 hw' hv' ht₀ ht₀₁ ht₁] at hlt'
    · rw [isCartesianSubmaximalEReal_iff]
      intro w₁ w₂ y hw₁ hw₂ hy hsum
      let t₀ : ℝ := a + (b - a) / 4
      let t₁ : ℝ := a + (b - a) / 2
      have ht₀ : a < t₀ := by dsimp [t₀]; linarith
      have ht₀₁ : t₀ < t₁ := by dsimp [t₀, t₁]; linarith
      let δ : ℕ → ℝ := fun n ↦ (b - t₁) / ((n : ℝ) + 2)
      have hbt₁ : 0 < b - t₁ := by dsimp [t₁]; linarith
      have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦
        div_pos hbt₁ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hδ_lt : ∀ n : ℕ, t₁ + δ n < b := fun n ↦ by
        have hle : δ n ≤ (b - t₁) / 2 := div_le_div_of_nonneg_left hbt₁.le zero_lt_two
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      have hδ_lim : Tendsto δ atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (b - t₁) * (1 / (((n + 1 : ℕ) : ℝ) + 1)))
            atTop (𝓝 ((b - t₁) * 0)) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul _
        rw [mul_zero] at h1
        exact h1.congr fun n ↦ by dsimp [δ]; push_cast; ring
      have htend := tendsto_ofFun_threeJumpStep_collapse 0 y w₁ w₂ ht₀ ht₀₁ hδ_pos hδ_lt hδ_lim
      set M : EReal := max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂))
      have hsym := isSymmDensity_iff.mp (isDiagDensityEReal_def.mp hdiag).1
      have hM_eq : max (max (h (y, w₁)) (h (y, w₂))) (h (w₁, w₂)) = M := by
        rw [hsym y w₁ hy hw₁, hsym y w₂ hy hw₂]
      by_contra hlt; push Not at hlt
      have hulim_eq : nonlocalJumpEnergyEReal a b h
          (PCFun.ofFun (twoJumpStep 0 y (w₁ + w₂) t₀ t₁)
            (isPiecewiseConstantOn_twoJumpStep 0 y (w₁ + w₂) ht₀ ht₀₁
              ((lt_add_of_pos_right t₁ (hδ_pos 0)).trans (hδ_lt 0)))) = h (w₁ + w₂, y) := by
        rw [nonlocalJumpEnergyEReal_twoJumpStep hdiag 0 hy hsum ht₀ ht₀₁
          ((lt_add_of_pos_right t₁ (hδ_pos 0)).trans (hδ_lt 0)), hsym y (w₁ + w₂) hy hsum]
      have hlt' : M < nonlocalJumpEnergyEReal a b h
          (PCFun.ofFun (twoJumpStep 0 y (w₁ + w₂) t₀ t₁)
            (isPiecewiseConstantOn_twoJumpStep 0 y (w₁ + w₂) ht₀ ht₀₁
              ((lt_add_of_pos_right t₁ (hδ_pos 0)).trans (hδ_lt 0)))) := by rwa [hulim_eq]
      obtain ⟨n, hn⟩ := (htend.eventually (hlsc _ M hlt')).exists
      have hn' : M < nonlocalJumpEnergyEReal a b h _ := hn
      rw [nonlocalJumpEnergyEReal_threeJumpStep hdiag 0 hy hw₁ hw₂ ht₀ ht₀₁
        (lt_add_of_pos_right t₁ (hδ_pos n)) (hδ_lt n), hM_eq] at hn'
      exact lt_irrefl M hn'
  · rintro ⟨hlsc, hc⟩
    rw [lowerSemicontinuous_iff_seq_liminf]
    intro u u_lim htend
    refine liminf_nonlocalJumpEnergyEReal_ge_of_tendsto_L1_loc (isDiagDensityEReal_def.mp hdiag).1
      hlsc hc fun c d hac _ hdb ↦ ?_
    have hL1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
      (PCFun.tendsto_iff_tendsto_toL1.mp htend)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL1
      (Eventually.of_forall fun _ ↦ zero_le)
      (Eventually.of_forall fun _ ↦ eLpNorm_mono_measure _
        (Measure.restrict_mono (Ioo_subset_Ioo hac.le hdb.le) le_rfl))

private lemma lowerSemicontinuousOn_ereal_coe_iff {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {s : Set α} :
    LowerSemicontinuousOn (fun x ↦ (f x : EReal)) s ↔ LowerSemicontinuousOn f s :=
  ⟨fun hlsc x hx b hb ↦ (hlsc x hx (b : EReal) (EReal.coe_lt_coe_iff.mpr hb)).mono
    fun _ hx' ↦ EReal.coe_lt_coe_iff.mp hx', fun hlsc x hx y hy ↦ by
    obtain ⟨b, hyb, hbf⟩ := exists_real_btwn_ereal hy
    exact (hlsc x hx b (EReal.coe_lt_coe_iff.mp hbf)).mono
      fun _ hx' ↦ hyb.trans (EReal.coe_lt_coe_iff.mpr hx')⟩

/-- Main lower-semicontinuity characterization for real-valued densities on `PC(a, b)`: for `a < b`
and any symmetric, diagonal density `h : ℝ × ℝ → ℝ`, `nonlocalJumpEnergy a b h` is lower
semicontinuous on `PC(a, b)` with respect to `L¹(a, b)` convergence if and only if `h` is lower
semicontinuous and Cartesian submaximal on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem lowerSemicontinuous_nonlocalJumpEnergy_iff {a b : ℝ} (hab : a < b)
    {h : ℝ × ℝ → ℝ} (hdiag : IsDiagDensity h) :
    LowerSemicontinuous (nonlocalJumpEnergy a b h) ↔
      LowerSemicontinuousOn h ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}) ∧
        IsCartesianSubmaximal h := by
  rw [show nonlocalJumpEnergy a b h = nonlocalJumpEnergyEReal a b (fun p ↦ (h p : EReal)) from rfl,
    lowerSemicontinuous_nonlocalJumpEnergyEReal_iff hab (isDiagDensityEReal_coe_iff.mpr hdiag),
    lowerSemicontinuousOn_ereal_coe_iff, isCartesianSubmaximalEReal_coe_iff]
/-- Sequential `L¹(a, b)` formulation of `lowerSemicontinuous_nonlocalJumpEnergy_iff`. -/
theorem seqLowerSemicontinuous_nonlocalJumpEnergy_iff {a b : ℝ} (hab : a < b)
    {h : ℝ × ℝ → ℝ} (hdiag : IsDiagDensity h) :
    (∀ (u : ℕ → PCFun a b) (u_lim : PCFun a b),
        Tendsto (fun n ↦ (u n).toL1) atTop (𝓝 u_lim.toL1) →
          nonlocalJumpEnergy a b h u_lim ≤ liminf (fun n ↦ nonlocalJumpEnergy a b h (u n)) atTop) ↔
      LowerSemicontinuousOn h ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}) ∧
        IsCartesianSubmaximal h := by
  rw [← lowerSemicontinuous_nonlocalJumpEnergy_iff hab hdiag, lowerSemicontinuous_iff_seq_liminf]
  exact forall₂_congr fun _ _ ↦ imp_congr_left PCFun.tendsto_iff_tendsto_toL1.symm
/-- Bounded-below real-valued functional characterization: for `a < b` and any symmetric, diagonal
density `h : ℝ × ℝ → ℝ` bounded below on `(ℝ \ {0}) × (ℝ \ {0})`, `nonlocalJumpEnergyReal a b h` is
lower semicontinuous on `PC(a, b)` if and only if `h` is lower semicontinuous and Cartesian
submaximal on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem lowerSemicontinuous_nonlocalJumpEnergyReal_iff {a b : ℝ} (hab : a < b)
    {h : ℝ × ℝ → ℝ} (hdiag : IsDiagDensity h)
    (hbdd : BddBelow (h '' ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}))) :
    LowerSemicontinuous (nonlocalJumpEnergyReal a b h) ↔
      LowerSemicontinuousOn h ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}) ∧
        IsCartesianSubmaximal h := by
  rw [← lowerSemicontinuous_nonlocalJumpEnergy_iff hab hdiag]
  constructor
  · intro hlscR u_lim y hy
    by_cases hne : u_lim.jumpSet.Nonempty
    · rw [← coe_nonlocalJumpEnergyReal_of_nonempty h hne] at hy
      obtain ⟨r, hyr, hr_lt⟩ := exists_real_btwn_ereal hy
      filter_upwards [eventually_nhds_jumpSet_nonempty hne,
        hlscR u_lim r (EReal.coe_lt_coe_iff.mp hr_lt)] with u hu_ne hu_gt
      rw [← coe_nonlocalJumpEnergyReal_of_nonempty h hu_ne]
      exact hyr.trans (EReal.coe_lt_coe_iff.mpr hu_gt)
    · exact absurd hy (not_lt_nonlocalJumpEnergy_of_not_nonempty h hne)
  · intro hlscE u_lim r hr
    by_cases hne : u_lim.jumpSet.Nonempty
    · have hrE : (r : EReal) < nonlocalJumpEnergy a b h u_lim := by
        rw [← coe_nonlocalJumpEnergyReal_of_nonempty h hne, EReal.coe_lt_coe_iff]; exact hr
      filter_upwards [eventually_nhds_jumpSet_nonempty hne, hlscE u_lim (r : EReal) hrE] with
        u hu_ne hu_gt
      have hu_lt : (r : EReal) < nonlocalJumpEnergy a b h u := hu_gt
      rw [← coe_nonlocalJumpEnergyReal_of_nonempty h hu_ne] at hu_lt
      exact EReal.coe_lt_coe_iff.mp hu_lt
    · have hr' : r < sInf (h '' ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0})) := by
        rwa [nonlocalJumpEnergyReal_of_not_nonempty h hne] at hr
      exact Eventually.of_forall fun u ↦ hr'.trans_le (sInf_le_nonlocalJumpEnergyReal hbdd u)
end MainCharacterization

/-! ### 4. Concrete Intended-Domain Instantiations and Counterexample Corollaries -/

section ConcreteCorollaries
/-- Concrete finite-valued witness: `nonlocalJumpEnergy a b boundedSincMaxDensity` is lower
semicontinuous on `PC(a, b)` for every nonempty bounded open interval `(a, b)`. -/
theorem lowerSemicontinuous_nonlocalJumpEnergy_boundedSincMaxDensity {a b : ℝ} (hab : a < b) :
    LowerSemicontinuous (nonlocalJumpEnergy a b boundedSincMaxDensity) :=
  (lowerSemicontinuous_nonlocalJumpEnergy_iff hab isDiagDensity_boundedSincMaxDensity).mpr
    ⟨lowerSemicontinuousOn_boundedSincMaxDensity, isCartesianSubmaximal_boundedSincMaxDensity⟩
/-- Concrete real-valued witness: `nonlocalJumpEnergyReal a b boundedSincMaxDensity` is lower
semicontinuous on `PC(a, b)` for every nonempty bounded open interval `(a, b)`. -/
theorem lowerSemicontinuous_nonlocalJumpEnergyReal_boundedSincMaxDensity {a b : ℝ} (hab : a < b) :
    LowerSemicontinuous (nonlocalJumpEnergyReal a b boundedSincMaxDensity) := by
  have hbdd : BddBelow (boundedSincMaxDensity '' ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0})) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨w, y⟩, -, rfl⟩
    by_cases hpos : 0 < w ∧ 0 < y
    · rw [boundedSincMaxDensity_def, posQuadrantExtend_of_pos _ hpos.1 hpos.2, sincRatio_def]
      exact (div_nonneg (abs_nonneg _) hpos.1.le).trans (le_max_left _ _)
    · rw [boundedSincMaxDensity_of_not_pos hpos]; exact zero_le_one
  exact (lowerSemicontinuous_nonlocalJumpEnergyReal_iff hab
    isDiagDensity_boundedSincMaxDensity hbdd).mpr
    ⟨lowerSemicontinuousOn_boundedSincMaxDensity, isCartesianSubmaximal_boundedSincMaxDensity⟩
/-- Concrete extended-real witness: `nonlocalJumpEnergyEReal a b sincMaxDensity` is lower
semicontinuous on `PC(a, b)` for every nonempty bounded open interval `(a, b)`. -/
theorem lowerSemicontinuous_nonlocalJumpEnergyEReal_sincMaxDensity {a b : ℝ} (hab : a < b) :
    LowerSemicontinuous (nonlocalJumpEnergyEReal a b sincMaxDensity) :=
  (lowerSemicontinuous_nonlocalJumpEnergyEReal_iff hab isDiagDensityEReal_sincMaxDensity).mpr
    ⟨lowerSemicontinuousOn_sincMaxDensity, isCartesianSubmaximalEReal_sincMaxDensity⟩
/-- Non-lower-semicontinuity of the nonlocal jump energy generated by
`sincSumDensity (x, y) = |sin(x + y)| / (x + y)` on `(a, b)` (`a < b`). -/
theorem not_lowerSemicontinuous_nonlocalJumpEnergy_sincSumDensity {a b : ℝ} (hab : a < b) :
    ¬ LowerSemicontinuous (nonlocalJumpEnergy a b sincSumDensity) := by
  intro hlsc
  have heq : nonlocalJumpEnergy a b sincSumDensity =
      nonlocalJumpEnergy a b (diagEnvelope sincSumDensity) :=
    funext fun u ↦ (nonlocalJumpEnergy_diagEnvelope sincSumDensity u).symm
  rw [heq, lowerSemicontinuous_nonlocalJumpEnergy_iff hab (isDiagDensity_diagEnvelope _)] at hlsc
  exact not_isCartesianSubmaximal_diagEnvelope_sincSumDensity hlsc.2
/-- Non-lower-semicontinuity of the nonlocal jump energy generated by
`posZeroTopExtend aeAntitoneCounterexample` on `(a, b)` (`a < b`), demonstrating that `a.e.`
monotonicity without continuity does not yield `L¹(a, b)` lower semicontinuity of `H`. -/
theorem not_lowerSemicontinuous_nonlocalJumpEnergyEReal_aeAntitoneCounterexample {a b : ℝ}
    (hab : a < b) :
    ¬ LowerSemicontinuous
      (nonlocalJumpEnergyEReal a b (posZeroTopExtend aeAntitoneCounterexample)) := by
  rw [lowerSemicontinuous_nonlocalJumpEnergyEReal_iff hab
    isDiagDensityEReal_posZeroTopExtend_aeAntitoneCounterexample]
  exact fun h ↦ not_isCartesianSubmaximalEReal_posZeroTopExtend_aeAntitoneCounterexample h.2
end ConcreteCorollaries

end Papers.arxiv_2501_02218
