module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.LogarithmicBell
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log
public import Papers.arxiv_2501_08151.WickGaussian

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cumulant Expansion of the Partition Function (`prop:cumulant_F`)

Formalizes the formal cumulant expansion of the partition function from Section 4.2 of Yvain
Bruned and Yingtong Hou, *Renormalising Feynman diagrams with multi-indices*
(`arXiv:2501.08151v3`), under standard Lean axioms:

- Combinatorial weights `\Upsilon_\mathbf{F}^\alpha`, `\Upsilon_\mathbf{M}^\alpha`, and
  vertex-permutation symmetry factor `\hat{S}_\mathbf{F}`, together with the forest ratio
  identity relating `forestPairingCount F / rawHatSymmFactorM (forestTotalMultiIndex F)` to the
  connected-component product of `diagramPairingCount Γ / hatSymmFactorF Γ` and `(F Γ)!⁻¹`.
- Finite size-`n` diagram, multi-index, and forest index sets restricted to a finite interaction
  support `S`.
- Extension of the spatial Gaussian pairing-problem formula `eq_pairing_problem` to arbitrary
  raw multi-indices `β` satisfying `β 0 = 0`.
- Complete exponential Bell polynomial identity for `interactionMoment` and logarithmic Bell
  inversion establishing `prop:cumulant_F` (`prop_cumulant_F`, `coeff_logOf_diagramMomentSeries`)
  and its multi-index counterpart (`prop_cumulant_M`, `coeff_logOf_diagramMomentSeries_multi`).

## Main declarations

- `upsilonRaw`, `upsilonF`, `upsilonM`, `hatSymmFactorF`,
  `forestPairingCount_div_rawHatSymmFactorM`: combinatorial weights, vertex-permutation symmetry
  factor, and forest ratio identity.
- `rawMultiIndexOfSizeWithRule`, `multiIndexOfSizeWithRule`, `diagramOfSizeWithRule`,
  `forestOfSizeWithRule`: finite size-`n` index sets with interaction arity support `S`.
- `eq_pairing_problem_raw`: pairing-problem expansion for arbitrary raw multi-indices with
  `β 0 = 0`.
- `vertexAction`, `interactionMoment`, `diagramMomentSeries`, `connectedCumulantDiagramSeq`,
  `connectedCumulantMultiSeq`: interaction action, partition-function moment series, and connected
  cumulant sequences.
- `interactionMoment_eq_completeBellPoly`, `prop_cumulant_F`, `coeff_logOf_diagramMomentSeries`,
  `prop_cumulant_M`, `coeff_logOf_diagramMomentSeries_multi`: main cumulant-expansion theorems.

## Source correspondence

- Feynman-diagram cumulant expansion (`multi_indices_QFT.tex`, `prop:cumulant_F`, `L2793–2841`)
- Multi-index cumulant expansion (`multi_indices_QFT.tex`, `L2870–2879`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators Nat
open MeasureTheory ProbabilityTheory

public section

/-! ### 1. Combinatorial Weights and Symmetry-Factor Ratio -/

/-- Interaction weight `\Upsilon^\alpha(z^\beta) = \prod_k (-\alpha_k)^{\beta(k)}` on raw
multi-indices. -/
noncomputable def upsilonRaw (α : ℕ →₀ ℝ) (β : RawMultiIndex) : ℝ :=
  ∏ k ∈ β.support, (-α k) ^ (β k)

/-- Unfolding lemma for `upsilonRaw`. -/
theorem upsilonRaw_def (α : ℕ →₀ ℝ) (β : RawMultiIndex) :
    upsilonRaw α β = ∏ k ∈ β.support, (-α k) ^ (β k) := by rfl

@[simp]
theorem upsilonRaw_zero (α : ℕ →₀ ℝ) : upsilonRaw α 0 = 1 := by
  simp [upsilonRaw]

@[simp]
theorem upsilonRaw_single (α : ℕ →₀ ℝ) (k c : ℕ) :
    upsilonRaw α (Finsupp.single k c) = (-α k) ^ c := by
  by_cases hc : c = 0
  · subst hc; simp [upsilonRaw]
  · simp [upsilonRaw, Finsupp.support_single, hc]

@[simp]
theorem upsilonRaw_add (α : ℕ →₀ ℝ) (β₁ β₂ : RawMultiIndex) :
    upsilonRaw α (β₁ + β₂) = upsilonRaw α β₁ * upsilonRaw α β₂ := by
  classical
  have h1 : (∏ k ∈ (β₁ + β₂).support, (-α k) ^ ((β₁ + β₂) k)) =
      ∏ k ∈ β₁.support ∪ β₂.support, (-α k) ^ (β₁ k + β₂ k) := by
    refine Finset.prod_subset Finsupp.support_add fun k _ hk ↦ ?_
    have h0 : (β₁ + β₂) k = 0 := Finsupp.notMem_support_iff.mp hk
    simp only [Finsupp.add_apply] at h0 ⊢
    rw [h0, pow_zero]
  have h2 : (∏ k ∈ β₁.support, (-α k) ^ (β₁ k)) =
      ∏ k ∈ β₁.support ∪ β₂.support, (-α k) ^ (β₁ k) := by
    refine Finset.prod_subset Finset.subset_union_left fun k _ hk ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
  have h3 : (∏ k ∈ β₂.support, (-α k) ^ (β₂ k)) =
      ∏ k ∈ β₁.support ∪ β₂.support, (-α k) ^ (β₂ k) := by
    refine Finset.prod_subset Finset.subset_union_right fun k _ hk ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
  rw [upsilonRaw_def, upsilonRaw_def, upsilonRaw_def, h1, h2, h3, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ pow_add _ _ _

/-- Multiplicativity of `upsilonRaw` over finite sums. -/
theorem upsilonRaw_sum {ι : Type*} (s : Finset ι) (α : ℕ →₀ ℝ) (f : ι → RawMultiIndex) :
    upsilonRaw α (∑ i ∈ s, f i) = ∏ i ∈ s, upsilonRaw α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Finset.prod_insert ha, ih]

@[simp]
theorem upsilonRaw_nsmul (α : ℕ →₀ ℝ) (c : ℕ) (β : RawMultiIndex) :
    upsilonRaw α (c • β) = (upsilonRaw α β) ^ c := by
  induction c with
  | zero => simp
  | succ c ih => rw [succ_nsmul, upsilonRaw_add, ih, pow_succ]

/-- Interaction weight `\Upsilon_\mathbf{F}^\alpha(\Gamma) = \Upsilon^\alpha(\Phi(\Gamma))`
on connected Feynman diagrams. -/
noncomputable def upsilonF (α : ℕ →₀ ℝ) (Γ : FeynmanDiagram) : ℝ :=
  upsilonRaw α (countingMap Γ).1

/-- Unfolding lemma for `upsilonF`. -/
theorem upsilonF_def (α : ℕ →₀ ℝ) (Γ : FeynmanDiagram) :
    upsilonF α Γ = upsilonRaw α (countingMap Γ).1 := by rfl

/-- Interaction weight `\Upsilon_\mathbf{M}^\alpha(z^\beta)` on populated multi-indices. -/
noncomputable def upsilonM (α : ℕ →₀ ℝ) (β : MultiIndex) : ℝ :=
  upsilonRaw α β.1

/-- Unfolding lemma for `upsilonM`. -/
theorem upsilonM_def (α : ℕ →₀ ℝ) (β : MultiIndex) :
    upsilonM α β = upsilonRaw α β.1 := by rfl

@[simp]
theorem upsilonM_countingMap (α : ℕ →₀ ℝ) (Γ : FeynmanDiagram) :
    upsilonM α (countingMap Γ) = upsilonF α Γ := by rfl

/-- Vertex-permutation symmetry factor `\hat{S}_\mathbf{F}(\Gamma) = \prod_k \beta(\Gamma, k)!`
on connected Feynman diagrams (`L2801`). -/
noncomputable def hatSymmFactorF (Γ : FeynmanDiagram) : ℕ :=
  rawHatSymmFactorM (countingMap Γ).1

/-- Unfolding lemma for `hatSymmFactorF`. -/
theorem hatSymmFactorF_def (Γ : FeynmanDiagram) :
    hatSymmFactorF Γ = rawHatSymmFactorM (countingMap Γ).1 := by rfl

/-- `hatSymmFactorF` is strictly positive. -/
theorem hatSymmFactorF_pos (Γ : FeynmanDiagram) : 0 < hatSymmFactorF Γ :=
  rawHatSymmFactorM_pos _

@[simp]
theorem hatSymmFactorM_countingMap (Γ : FeynmanDiagram) :
    hatSymmFactorM (countingMap Γ) = hatSymmFactorF Γ := by
  rw [hatSymmFactorM_def, hatSymmFactorF_def]

/-- Forest multiplicativity of `upsilonRaw`:
`\Upsilon^\alpha(\mathrm{total}(F)) = \prod_{\Gamma \in \mathrm{supp}(F)}
\Upsilon_\mathbf{F}^\alpha(\Gamma)^{F(\Gamma)}`. -/
theorem upsilonRaw_forestTotalMultiIndex (α : ℕ →₀ ℝ) (F : DiagramForest) :
    upsilonRaw α (forestTotalMultiIndex F) = ∏ Γ ∈ F.support, (upsilonF α Γ) ^ (F Γ) := by
  rw [forestTotalMultiIndex_def, Finsupp.sum, upsilonRaw_sum]
  exact Finset.prod_congr rfl fun Γ _ ↦ by rw [upsilonRaw_nsmul, upsilonF_def]

private theorem prod_factorial_pow_forestTotalMultiIndex (F : DiagramForest) :
    (∏ k ∈ (forestTotalMultiIndex F).support, (k.factorial) ^ (forestTotalMultiIndex F k)) =
      ∏ Γ ∈ F.support,
        (∏ k ∈ (countingMap Γ).1.support, (k.factorial) ^ ((countingMap Γ).1 k)) ^ (F Γ) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F₁ F₂ h1 h2 =>
    classical
    rw [forestTotalMultiIndex_add, prod_factorial_pow_add, h1, h2,
      Finset.prod_subset (s₂ := F₁.support ∪ F₂.support) Finset.subset_union_left
        (fun Γ _ hΓ ↦ by rw [Finsupp.notMem_support_iff.mp hΓ, pow_zero]),
      Finset.prod_subset (s₂ := F₁.support ∪ F₂.support) Finset.subset_union_right
        (fun Γ _ hΓ ↦ by rw [Finsupp.notMem_support_iff.mp hΓ, pow_zero]),
      Finset.prod_subset (s₂ := F₁.support ∪ F₂.support) Finsupp.support_add
        (fun Γ _ hΓ ↦ by rw [Finsupp.notMem_support_iff.mp hΓ, pow_zero]),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun Γ _ ↦ (pow_add _ _ _).symm
  | single Γ r =>
    rw [forestTotalMultiIndex_single]
    by_cases hr : r = 0
    · subst hr; simp
    · rw [Finsupp.support_single Γ hr, Finset.prod_singleton, Finsupp.single_eq_same]
      induction r with
      | zero => exact absurd rfl hr
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0; simp
        · rw [succ_nsmul, prod_factorial_pow_add, ih hr0, pow_succ]

/-- Symmetry-factor ratio identity for any diagram forest `F`:
`N(F) / \hat{S}_\mathbf{M}(\mathrm{total}(F)) =
\prod_\Gamma (N(\Gamma) / \hat{S}_\mathbf{F}(\Gamma))^{F(\Gamma)} / F(\Gamma)!`. -/
theorem forestPairingCount_div_rawHatSymmFactorM (F : DiagramForest) :
    (forestPairingCount F : ℝ) / (rawHatSymmFactorM (forestTotalMultiIndex F) : ℝ) =
      ∏ Γ ∈ F.support,
        ((diagramPairingCount Γ : ℝ) / (hatSymmFactorF Γ : ℝ)) ^ (F Γ) /
          ((F Γ).factorial : ℝ) := by
  set β := forestTotalMultiIndex F
  have hA : (rawHatSymmFactorM β : ℝ) * (∏ k ∈ β.support, (k.factorial : ℝ) ^ (β k)) =
      (forestPairingCount F : ℝ) * (∏ Γ ∈ F.support, ((F Γ).factorial : ℝ)) *
        (∏ Γ ∈ F.support, (symmFactorF Γ : ℝ) ^ (F Γ)) := by
    have hnat : rawHatSymmFactorM β * (∏ k ∈ β.support, (k.factorial) ^ (β k)) =
        forestPairingCount F * (∏ Γ ∈ F.support, (F Γ).factorial) *
          (∏ Γ ∈ F.support, (symmFactorF Γ) ^ (F Γ)) := by
      rw [← rawSymmFactorM_eq_hat_mul, rawSymmFactorM_forestTotalMultiIndex F,
        forestSymmFactorF_def, Finset.prod_mul_distrib, mul_assoc]
    exact_mod_cast hnat
  have hB : (∏ Γ ∈ F.support, (hatSymmFactorF Γ : ℝ) ^ (F Γ)) *
        (∏ k ∈ β.support, (k.factorial : ℝ) ^ (β k)) =
      (∏ Γ ∈ F.support, (diagramPairingCount Γ : ℝ) ^ (F Γ)) *
        (∏ Γ ∈ F.support, (symmFactorF Γ : ℝ) ^ (F Γ)) := by
    have hnat : (∏ Γ ∈ F.support, (hatSymmFactorF Γ) ^ (F Γ)) *
          (∏ k ∈ β.support, (k.factorial) ^ (β k)) =
        (∏ Γ ∈ F.support, (diagramPairingCount Γ) ^ (F Γ)) *
          (∏ Γ ∈ F.support, (symmFactorF Γ) ^ (F Γ)) := by
      rw [prod_factorial_pow_forestTotalMultiIndex F, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun Γ _ ↦ ?_
      rw [← mul_pow, ← mul_pow, hatSymmFactorF_def, ← rawSymmFactorM_eq_hat_mul,
        ← symmFactorM_def, prop_Sta_Orb Γ]
    exact_mod_cast hnat
  have hrhs :
      (∏ Γ ∈ F.support,
          ((diagramPairingCount Γ : ℝ) / (hatSymmFactorF Γ : ℝ)) ^ (F Γ) /
            ((F Γ).factorial : ℝ)) =
        (∏ Γ ∈ F.support, (diagramPairingCount Γ : ℝ) ^ (F Γ)) /
          ((∏ Γ ∈ F.support, (hatSymmFactorF Γ : ℝ) ^ (F Γ)) *
            (∏ Γ ∈ F.support, ((F Γ).factorial : ℝ))) := by
    simp_rw [div_pow, div_div, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hhatβ : (rawHatSymmFactorM β : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (rawHatSymmFactorM_pos β).ne'
  have hden : (∏ Γ ∈ F.support, (hatSymmFactorF Γ : ℝ) ^ (F Γ)) *
      (∏ Γ ∈ F.support, ((F Γ).factorial : ℝ)) ≠ 0 :=
    mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun Γ _ ↦
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (hatSymmFactorF_pos Γ).ne'))
      (Finset.prod_ne_zero_iff.mpr fun Γ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hP : (∏ k ∈ β.support, (k.factorial : ℝ) ^ (β k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hS : (∏ Γ ∈ F.support, (symmFactorF Γ : ℝ) ^ (F Γ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun Γ _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (symmFactorF_pos Γ).ne')
  rw [hrhs, div_eq_div_iff hhatβ hden]
  apply mul_right_cancel₀ (mul_ne_zero hP hS)
  calc
    (forestPairingCount F : ℝ) *
          ((∏ Γ ∈ F.support, (hatSymmFactorF Γ : ℝ) ^ (F Γ)) *
            (∏ Γ ∈ F.support, ((F Γ).factorial : ℝ))) *
        ((∏ k ∈ β.support, (k.factorial : ℝ) ^ (β k)) *
          (∏ Γ ∈ F.support, (symmFactorF Γ : ℝ) ^ (F Γ)))
      = ((forestPairingCount F : ℝ) * (∏ Γ ∈ F.support, ((F Γ).factorial : ℝ)) *
            (∏ Γ ∈ F.support, (symmFactorF Γ : ℝ) ^ (F Γ))) *
          ((∏ Γ ∈ F.support, (hatSymmFactorF Γ : ℝ) ^ (F Γ)) *
            (∏ k ∈ β.support, (k.factorial : ℝ) ^ (β k))) := by ring
    _ = ((rawHatSymmFactorM β : ℝ) * (∏ k ∈ β.support, (k.factorial : ℝ) ^ (β k))) *
          ((∏ Γ ∈ F.support, (diagramPairingCount Γ : ℝ) ^ (F Γ)) *
            (∏ Γ ∈ F.support, (symmFactorF Γ : ℝ) ^ (F Γ))) := by rw [← hA, hB]
    _ = (∏ Γ ∈ F.support, (diagramPairingCount Γ : ℝ) ^ (F Γ)) * (rawHatSymmFactorM β : ℝ) *
          ((∏ k ∈ β.support, (k.factorial : ℝ) ^ (β k)) *
            (∏ Γ ∈ F.support, (symmFactorF Γ : ℝ) ^ (F Γ))) := by ring

/-! ### 2. Finite Size-`n` Index Sets Restricted to Interaction Support -/

/-- Finiteness of raw multi-indices of norm `n` whose support is contained in `S`. -/
theorem finite_rawMultiIndex_sizeWithRule (S : Finset ℕ) (n : ℕ) :
    Set.Finite { β : RawMultiIndex | multiNorm β = n ∧ β.support ⊆ S } := by
  refine (finite_rawMultiIndex_le n (n * S.sup id)).subset fun β ⟨hn, hsub⟩ ↦ ?_
  refine ⟨le_of_eq hn, ?_⟩
  calc
    multiEdgeSum β = ∑ k ∈ β.support, k * β k := by rw [multiEdgeSum_def, Finsupp.sum]
    _ ≤ ∑ k ∈ β.support, (S.sup id) * β k := Finset.sum_le_sum fun k hk ↦
        Nat.mul_le_mul_right _ (Finset.le_sup (f := id) (hsub hk))
    _ = (S.sup id) * multiNorm β := by rw [← Finset.mul_sum, multiNorm_def, Finsupp.sum]
    _ = n * S.sup id := by rw [hn, mul_comm]

/-- Finite set of raw multi-indices of norm `n` supported in `S`. -/
noncomputable def rawMultiIndexOfSizeWithRule (S : Finset ℕ) (n : ℕ) : Finset RawMultiIndex :=
  (finite_rawMultiIndex_sizeWithRule S n).toFinset

@[simp]
theorem mem_rawMultiIndexOfSizeWithRule {S : Finset ℕ} {n : ℕ} {β : RawMultiIndex} :
    β ∈ rawMultiIndexOfSizeWithRule S n ↔ multiNorm β = n ∧ β.support ⊆ S := by
  simp [rawMultiIndexOfSizeWithRule]

/-- Finiteness of populated multi-indices of norm `n` whose support is contained in `S`. -/
theorem finite_multiIndex_sizeWithRule (S : Finset ℕ) (n : ℕ) :
    Set.Finite { β : MultiIndex | multiNorm β.1 = n ∧ β.1.support ⊆ S } :=
  (finite_rawMultiIndex_sizeWithRule S n).preimage (fun _ _ _ _ h ↦ Subtype.ext h)

/-- Finite set of populated multi-indices of norm `n` supported in `S`. -/
noncomputable def multiIndexOfSizeWithRule (S : Finset ℕ) (n : ℕ) : Finset MultiIndex :=
  (finite_multiIndex_sizeWithRule S n).toFinset

@[simp]
theorem mem_multiIndexOfSizeWithRule {S : Finset ℕ} {n : ℕ} {β : MultiIndex} :
    β ∈ multiIndexOfSizeWithRule S n ↔ multiNorm β.1 = n ∧ β.1.support ⊆ S := by
  simp [multiIndexOfSizeWithRule]

/-- Finite set of connected Feynman diagrams with `n` vertices and vertex arities in `S`. -/
noncomputable def diagramOfSizeWithRule (S : Finset ℕ) (n : ℕ) : Finset FeynmanDiagram := by
  classical exact (multiIndexOfSizeWithRule S n).biUnion fiberFinset

@[simp]
theorem mem_diagramOfSizeWithRule {S : Finset ℕ} {n : ℕ} {Γ : FeynmanDiagram} :
    Γ ∈ diagramOfSizeWithRule S n ↔ Γ.numVertices = n ∧ (countingMap Γ).1.support ⊆ S := by
  classical
  simp only [diagramOfSizeWithRule, Finset.mem_biUnion, mem_multiIndexOfSizeWithRule,
    mem_fiberFinset]
  constructor
  · rintro ⟨β, ⟨hnorm, hsub⟩, rfl⟩
    rw [countingMap_val] at hnorm
    exact ⟨(multiNorm_countingMapRaw Γ).symm.trans hnorm, hsub⟩
  · rintro ⟨hnv, hsub⟩
    refine ⟨countingMap Γ, ⟨?_, hsub⟩, rfl⟩
    rw [countingMap_val]
    exact (multiNorm_countingMapRaw Γ).trans hnv

/-- Support of `forestTotalMultiIndex F` is the union of component supports. -/
theorem mem_support_forestTotalMultiIndex {F : DiagramForest} {k : ℕ} :
    k ∈ (forestTotalMultiIndex F).support ↔ ∃ Γ ∈ F.support, k ∈ (countingMap Γ).1.support := by
  rw [Finsupp.mem_support_iff, forestTotalMultiIndex_def, Finsupp.sum]
  change (Finsupp.applyAddHom k) (∑ Γ ∈ F.support, F Γ • (countingMap Γ).1) ≠ 0 ↔ _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul, ne_eq,
    Finset.sum_eq_zero_iff, Finsupp.mem_support_iff]
  push Not
  constructor
  · rintro ⟨Γ, hΓ, hmul⟩
    exact ⟨Γ, hΓ, (mul_ne_zero_iff.mp hmul).2⟩
  · rintro ⟨Γ, hΓ, hk⟩
    exact ⟨Γ, hΓ, mul_ne_zero hΓ hk⟩

/-- Vertex-count norm of `forestTotalMultiIndex F`. -/
theorem multiNorm_forestTotalMultiIndex (F : DiagramForest) :
    multiNorm (forestTotalMultiIndex F) = ∑ Γ ∈ F.support, F Γ * Γ.numVertices := by
  rw [forestTotalMultiIndex_def, Finsupp.sum, multiNorm_sum]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [multiNorm_def, Finsupp.sum_of_support_subset _ (Finsupp.support_smul) _ (fun _ _ ↦ rfl)]
  simp only [Finsupp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [countingMap_val, ← multiNorm_countingMapRaw Γ, multiNorm_def, Finsupp.sum]

/-- Finite set of diagram forests with total vertex count `n` and component arities in `S`. -/
noncomputable def forestOfSizeWithRule (S : Finset ℕ) (n : ℕ) : Finset DiagramForest := by
  classical exact (rawMultiIndexOfSizeWithRule S n).biUnion forestFiberOfTotal

@[simp]
theorem mem_forestOfSizeWithRule {S : Finset ℕ} {n : ℕ} {F : DiagramForest} :
    F ∈ forestOfSizeWithRule S n ↔
      multiNorm (forestTotalMultiIndex F) = n ∧
        ∀ Γ ∈ F.support, (countingMap Γ).1.support ⊆ S := by
  classical
  simp only [forestOfSizeWithRule, Finset.mem_biUnion, mem_rawMultiIndexOfSizeWithRule,
    mem_forestFiberOfTotal]
  constructor
  · rintro ⟨β, ⟨hnorm, hsub⟩, rfl⟩
    exact ⟨hnorm, fun Γ hΓ k hk ↦
      hsub (mem_support_forestTotalMultiIndex.mpr ⟨Γ, hΓ, hk⟩)⟩
  · rintro ⟨hnorm, hall⟩
    refine ⟨forestTotalMultiIndex F, ⟨hnorm, fun k hk ↦ ?_⟩, rfl⟩
    obtain ⟨Γ, hΓ, hkΓ⟩ := mem_support_forestTotalMultiIndex.mp hk
    exact hall Γ hΓ hkΓ

/-- Finiteness of diagram forests of total size `n` with component arities in `S`. -/
theorem finite_forest_sizeWithRule (S : Finset ℕ) (n : ℕ) :
    Set.Finite { F : DiagramForest |
      multiNorm (forestTotalMultiIndex F) = n ∧
        ∀ Γ ∈ F.support, (countingMap Γ).1.support ⊆ S } := by
  refine (forestOfSizeWithRule S n).finite_toSet.subset fun F hF ↦ ?_
  exact mem_forestOfSizeWithRule.mpr hF

/-! ### 3. Raw Multi-Index Pairing Problem (`β 0 = 0`) -/

private theorem volume_restrict_pi_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    (volume : Measure (ι → EuclideanSpace ℝ (Fin d))).restrict (Set.pi Set.univ fun _ ↦ Λ) =
      Measure.pi (fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Λ) := by
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]

private theorem measurePreserving_piCurry_symm {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] {E : Type*} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) ↦ E)).symm
      (Measure.pi fun i : ι ↦ Measure.pi fun _ : κ i ↦ μ)
      (Measure.pi fun _ : (i : ι) × κ i ↦ μ) := by
  let e := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) ↦ E)
  refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : e.symm ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦ s ⟨i, j⟩ := by
    ext z; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, e]
    exact ⟨fun h i j ↦ h ⟨i, j⟩, fun h ⟨i, j⟩ ↦ h i j⟩
  rw [hpre, Measure.pi_pi]; simp_rw [Measure.pi_pi]
  exact (Fintype.prod_sigma (fun p : (i : ι) × κ i ↦ μ (s p))).symm

private theorem prod_integral_scaledHermite_eq {d : ℕ} {Ω : Type*}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (β : RawMultiIndex) (ω : Ω) :
    (∏ r ∈ β.support, (∫ x in Λ, (scaledHermite r (K 0)).eval (X x ω)) ^ (β r)) =
      ∫ x : Fin (multiNorm β) → EuclideanSpace ℝ (Fin d) in Set.pi Set.univ (fun _ ↦ Λ),
        ∏ j : Fin (multiNorm β),
          (scaledHermite ((Fintype.equivFinOfCardEq (card_preVertex β)).symm j).1.1
            (K 0)).eval (X (x j) ω) := by
  let eV : PreVertex β ≃ Fin (multiNorm β) := Fintype.equivFinOfCardEq (card_preVertex β)
  let k : Fin (multiNorm β) → ℕ := fun j ↦ (eV.symm j).1.1
  rw [volume_restrict_pi_eq,
    integral_fintype_prod_eq_prod (f := fun j x ↦ (scaledHermite (k j) (K 0)).eval (X x ω)),
    ← Equiv.prod_comp eV (fun j : Fin (multiNorm β) ↦
      ∫ x in Λ, (scaledHermite (k j) (K 0)).eval (X x ω))]
  simp_rw [show ∀ v : PreVertex β, k (eV v) = v.1.1 from fun v ↦ by simp [k]]
  rw [Fintype.prod_sigma]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (Finset.prod_coe_sort β.support fun r ↦
    (∫ x in Λ, (scaledHermite r (K 0)).eval (X x ω)) ^ (β r)).symm

private theorem integrable_raw_vertex_prod {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] (β : RawMultiIndex) :
    Integrable (fun ω ↦ ∏ k ∈ β.support,
      (∫ x in Λ, (scaledHermite k (K 0)).eval (X x ω)) ^ (β k)) P := by
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have _ : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Λ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hG.volume_ne_top.lt_top⟩
  let eV : PreVertex β ≃ Fin (multiNorm β) := Fintype.equivFinOfCardEq (card_preVertex β)
  let k : Fin (multiNorm β) → ℕ := fun j ↦ (eV.symm j).1.1
  have _ : IsFiniteMeasure
      ((volume : Measure (Fin (multiNorm β) → EuclideanSpace ℝ (Fin d))).restrict
        (Set.pi Set.univ fun _ : Fin (multiNorm β) ↦ Λ)) := by
    rw [volume_restrict_pi_eq]; infer_instance
  exact (hG.integrable_prod_scaledHermite k).integral_prod_right.congr
    (Filter.Eventually.of_forall fun ω ↦ (prod_integral_scaledHermite_eq Λ K X β ω).symm)

/-- Raw multi-index pairing-problem expansion (`eq:pairing_problem`, `L1920–1922`) for any
`β : RawMultiIndex` with `β 0 = 0` (possibly disconnected or zero). -/
theorem eq_pairing_problem_raw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] (β : RawMultiIndex) (hβ0 : β 0 = 0) :
    ∫ ω, (∏ k ∈ β.support,
        (∫ x in Λ, (scaledHermite k (K 0)).eval (X x ω)) ^ (β k)) ∂P =
      ∑ F ∈ forestFiberOfTotal β,
        (forestPairingCount F : ℝ) * piFAlg Λ K hG.kernel_symm (forestMonomialF F) := by
  classical
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have _ : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Λ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hG.volume_ne_top.lt_top⟩
  let m : ℕ := multiNorm β
  let eV : PreVertex β ≃ Fin m := Fintype.equivFinOfCardEq (card_preVertex β)
  let k : Fin m → ℕ := fun j ↦ (eV.symm j).1.1
  simp_rw [prod_integral_scaledHermite_eq Λ K X β]
  rw [← MeasureTheory.integral_integral_swap (hG.integrable_prod_scaledHermite k)]
  have hinner : ∀ x : Fin m → EuclideanSpace ℝ (Fin d), x ∈ Set.pi Set.univ (fun _ ↦ Λ) →
      (∫ ω, (∏ j : Fin m, (scaledHermite (k j) (K 0)).eval (X (x j) ω)) ∂P) =
        ∑ Q ∈ looplessVertexPairings k,
          ∏ B ∈ Q.parts,
            pairBlockWeight (fun u v : Σ j : Fin m, Fin (k j) ↦ K (x u.1 - x v.1)) B :=
    fun x hx ↦ by
      have hx' := fun j ↦ hx j (Set.mem_univ j)
      simpa [Matrix.of_apply, sub_self] using
        wick_prod_scaledHermite (hG.hasLaw_fin x hx') (hG.cov_posSemidef x hx') k
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ hG.measurableSet_domain) hinner]
  let ΨV := MeasurableEquiv.piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin d)) eV
  have hΨV : ∀ y j, ΨV y j = y (eV.symm j) := fun y j ↦ by
    conv_lhs => rw [← eV.apply_symm_apply j]
    exact Equiv.piCongrLeft_apply_apply (fun _ ↦ EuclideanSpace ℝ (Fin d)) eV y (eV.symm j)
  have hpreV : ΨV ⁻¹' (Set.pi Set.univ fun _ : Fin m ↦ Λ) =
      Set.pi Set.univ fun _ : PreVertex β ↦ Λ := by
    ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, hΨV]
    exact ⟨fun hy v ↦ by simpa using hy (eV v), fun hy j ↦ hy (eV.symm j)⟩
  rw [← (volume_measurePreserving_piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin d))
    eV).setIntegral_preimage_emb ΨV.measurableEmbedding, hpreV]
  let eH : (Σ j : Fin m, Fin (k j)) ≃ PreHalfEdge β :=
    (Equiv.sigmaCongrLeft' (β := fun v : PreVertex β ↦ Fin v.1.1) eV).symm
  have heH_fst : ∀ u : Σ j : Fin m, Fin (k j), (eH u).1 = eV.symm u.1 := fun _ ↦ rfl
  have heH_symm_fst : ∀ u : PreHalfEdge β, (eH.symm u).1 = eV u.1 := fun _ ↦ rfl
  let eqvQ : { Q // Q ∈ looplessVertexPairings k } ≃ LooplessPairing β :=
    { toFun := fun ⟨Q, hQ⟩ ↦ ⟨mapUnivFinpartition eH Q, by
        obtain ⟨hPair, hLoop⟩ := mem_looplessVertexPairings.mp hQ
        rw [isLooplessPairing_iff]
        refine ⟨Finpartition.isPairing_iff.mpr fun B hB ↦ ?_, fun B hB u hu v hv huv ↦ ?_⟩
        · rw [mapUnivFinpartition_parts] at hB; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
          rw [Finset.card_image_of_injective _ eH.injective]
          exact Finpartition.isPairing_iff.mp hPair C hC
        · rw [mapUnivFinpartition_parts] at hB; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
          obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
          rw [heH_fst, heH_fst]
          exact fun h ↦ hLoop C hC u₀ hu₀ v₀ hv₀ (fun h' ↦ huv (congrArg eH h'))
            (eV.symm.injective h)⟩
      invFun := fun ⟨Q, hQ⟩ ↦ ⟨mapUnivFinpartition eH.symm Q, by
        obtain ⟨hPair, hLoop⟩ := (isLooplessPairing_iff Q).mp hQ
        rw [mem_looplessVertexPairings]
        refine ⟨Finpartition.isPairing_iff.mpr fun B hB ↦ ?_, fun B hB u hu v hv huv ↦ ?_⟩
        · rw [mapUnivFinpartition_parts] at hB; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
          rw [Finset.card_image_of_injective _ eH.symm.injective]
          exact Finpartition.isPairing_iff.mp hPair C hC
        · rw [mapUnivFinpartition_parts] at hB; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
          obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
          rw [heH_symm_fst, heH_symm_fst]
          exact fun h ↦ hLoop C hC u₀ hu₀ v₀ hv₀ (fun h' ↦ huv (congrArg eH.symm h'))
            (eV.injective h)⟩
      left_inv := fun ⟨Q, _⟩ ↦ Subtype.ext <| Finpartition.ext <| by
        rw [mapUnivFinpartition_parts, mapUnivFinpartition_parts, Finset.image_image]
        have hid : (Finset.image eH.symm ∘ Finset.image eH) = id := funext fun s ↦ by
          simp [Function.comp_def, Finset.image_image]
        rw [hid, Finset.image_id]
      right_inv := fun ⟨Q, _⟩ ↦ Subtype.ext <| Finpartition.ext <| by
        rw [mapUnivFinpartition_parts, mapUnivFinpartition_parts, Finset.image_image]
        have hid : (Finset.image eH ∘ Finset.image eH.symm) = id := funext fun s ↦ by
          simp [Function.comp_def, Finset.image_image]
        rw [hid, Finset.image_id] }
  have hsym : ∀ u v : EuclideanSpace ℝ (Fin d), K (u - v) = K (v - u) := fun u v ↦ by
    rw [← neg_sub, hG.kernel_symm]
  have hsumQ : ∀ y : PreVertex β → EuclideanSpace ℝ (Fin d),
      (∑ Q ∈ looplessVertexPairings k,
        ∏ B ∈ Q.parts, pairBlockWeight (fun u v ↦ K (ΨV y u.1 - ΨV y v.1)) B) =
      ∑ Q : LooplessPairing β,
        ∏ B ∈ Q.1.parts, pairBlockWeight (fun u v : PreHalfEdge β ↦ K (y u.1 - y v.1)) B :=
    fun y ↦ by
      rw [← Finset.sum_coe_sort (looplessVertexPairings k)]
      refine Fintype.sum_equiv eqvQ _ _ fun ⟨Q, hQ⟩ ↦ ?_
      change (∏ B ∈ Q.parts, _) = ∏ B ∈ (mapUnivFinpartition eH Q).parts, _
      rw [mapUnivFinpartition_parts, Finset.prod_image fun _ _ _ _ h ↦
        Finset.image_injective eH.injective h]
      refine Finset.prod_congr rfl fun B hB ↦ ?_
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp
        (Finpartition.isPairing_iff.mp (mem_looplessVertexPairings.mp hQ).1 B hB)
      rw [show ({a, b} : Finset _).image eH = {eH a, eH b} by simp,
        pairBlockWeight_pair hab (hsym _ _),
        pairBlockWeight_pair (fun h ↦ hab (eH.injective h)) (hsym _ _), hΨV, hΨV,
        heH_fst, heH_fst]
  dsimp only [ΨV] at hsumQ
  simp_rw [hsumQ]
  let μΛ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Λ
  have hpair_fact : ∀ Q : LooplessPairing β,
      Integrable (fun y : PreVertex β → EuclideanSpace ℝ (Fin d) ↦
        ∏ B ∈ Q.1.parts, pairBlockWeight (fun u v : PreHalfEdge β ↦ K (y u.1 - y v.1)) B)
        (volume.restrict (Set.pi Set.univ fun _ : PreVertex β ↦ Λ)) ∧
      (∫ y in Set.pi Set.univ (fun _ : PreVertex β ↦ Λ),
        ∏ B ∈ Q.1.parts, pairBlockWeight (fun u v : PreHalfEdge β ↦ K (y u.1 - y v.1)) B) =
        piFAlg Λ K hG.kernel_symm (forestMonomialF (pairingToForest Q)) := fun Q ↦ by
    let _ : Fintype (pairingGraph Q).ConnectedComponent := Fintype.ofFinite _
    let eVert := pairingSigmaVertexEquiv hβ0 Q
    let eEdge := pairingSigmaEdgeEquiv Q
    let Φ : ((C : (pairingGraph Q).ConnectedComponent) →
        Fin (pairingCompDiagram Q C).nv → EuclideanSpace ℝ (Fin d)) ≃ᵐ
        (PreVertex β → EuclideanSpace ℝ (Fin d)) :=
      (MeasurableEquiv.piCurry (fun _ _ ↦ EuclideanSpace ℝ (Fin d))).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin d)) eVert)
    have hmpΦ : MeasurePreserving Φ
        (Measure.pi fun C ↦ Measure.pi fun _ : Fin (pairingCompDiagram Q C).nv ↦ μΛ)
        (Measure.pi fun _ : PreVertex β ↦ μΛ) :=
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ μΛ) eVert).comp
        (measurePreserving_piCurry_symm μΛ)
    have hpt : ∀ z : (C : (pairingGraph Q).ConnectedComponent) →
        Fin (pairingCompDiagram Q C).nv → EuclideanSpace ℝ (Fin d),
        (∏ B ∈ Q.1.parts, pairBlockWeight (fun u v : PreHalfEdge β ↦ K (Φ z u.1 - Φ z v.1)) B) =
        ∏ C : (pairingGraph Q).ConnectedComponent,
          concreteIntegrand K (pairingCompDiagram Q C) (z C) := fun z ↦ by
      rw [← Finset.prod_coe_sort Q.1.parts,
        ← Fintype.prod_equiv eEdge
          (fun p : (C : (pairingGraph Q).ConnectedComponent) × Fin (pairingCompDiagram Q C).ne ↦
            edgeWeight K (pairingCompDiagram Q p.1) (z p.1) p.2)
          (fun B : Q.1.parts ↦
            pairBlockWeight (fun u v : PreHalfEdge β ↦ K (Φ z u.1 - Φ z v.1)) B.1)
          (fun ⟨C, e⟩ ↦ ?_), Fintype.prod_sigma]
      · simp_rw [concreteIntegrand_def]
      · obtain ⟨hne, ⟨x, hx, hxfst⟩, ⟨w, hw, hwfst⟩⟩ :=
          (pairingCompDiagram_isLink_iff hβ0 Q C e (edgeEnd₁ _ e) (edgeEnd₂ _ e)).mp
            (isLink_edgeEnd (pairingCompDiagram Q C) e)
        have hxw : x ≠ w := fun h ↦ hne <| eq_of_heq (Sigma.mk.inj_iff.mp
          (eVert.injective (by rw [← hxfst, ← hwfst, h]))).2
        have hcard : (eEdge ⟨C, e⟩).1.card = 2 :=
          Finpartition.isPairing_iff.mp ((isLooplessPairing_iff Q.1).mp Q.2).1 _ (eEdge ⟨C, e⟩).2
        have hBeq : (eEdge ⟨C, e⟩).1 = {x, w} := (Finset.eq_of_subset_of_card_le
          (fun a ha ↦
            (Finset.mem_insert.mp ha).elim (· ▸ hx) fun h ↦ Finset.mem_singleton.mp h ▸ hw)
          (by rw [hcard, Finset.card_pair hxw])).symm
        have hΦ : ∀ p : (C : (pairingGraph Q).ConnectedComponent) ×
            Fin (pairingCompDiagram Q C).nv,
            Φ z (pairingSigmaVertexEquiv hβ0 Q p) = z p.1 p.2 := fun p ↦ by
          change (Equiv.piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin d)) eVert)
            ((MeasurableEquiv.piCurry (fun _ _ ↦ EuclideanSpace ℝ (Fin d))).symm z) (eVert p) =
            z p.1 p.2
          rw [Equiv.piCongrLeft_apply_apply]
          rfl
        rw [hBeq, pairBlockWeight_pair hxw (hsym _ _), edgeWeight_def, hxfst, hwfst, hΦ, hΦ]
    have hint_z : Integrable (fun z : (C : (pairingGraph Q).ConnectedComponent) →
        Fin (pairingCompDiagram Q C).nv → EuclideanSpace ℝ (Fin d) ↦
        ∏ C, concreteIntegrand K (pairingCompDiagram Q C) (z C))
        (Measure.pi fun C ↦ Measure.pi fun _ : Fin (pairingCompDiagram Q C).nv ↦ μΛ) :=
      MeasureTheory.Integrable.fintype_prod_dep
        (f := fun C z ↦ concreteIntegrand K (pairingCompDiagram Q C) z)
        (μ := fun C ↦ Measure.pi fun _ : Fin (pairingCompDiagram Q C).nv ↦ μΛ)
        fun C ↦ by
          rw [← volume_restrict_pi_eq]
          exact hG.integrable_concreteIntegrand (pairingCompDiagram Q C)
    refine ⟨by
      rw [volume_restrict_pi_eq, ← hmpΦ.integrable_comp_emb Φ.measurableEmbedding]
      simpa only [Function.comp_def, hpt] using hint_z, ?_⟩
    rw [volume_restrict_pi_eq, ← hmpΦ.integral_comp' (g := fun y ↦
      ∏ B ∈ Q.1.parts, pairBlockWeight (fun u v : PreHalfEdge β ↦ K (y u.1 - y v.1)) B)]
    simp_rw [hpt]
    rw [integral_fintype_prod_eq_prod
      (f := fun C z ↦ concreteIntegrand K (pairingCompDiagram Q C) z)]
    simp_rw [show ∀ C, (∫ z, concreteIntegrand K (pairingCompDiagram Q C) z ∂(Measure.pi fun _ ↦
        μΛ)) = concretePiF Λ K (pairingCompDiagram Q C) from fun C ↦ by
      rw [concretePiF_def, volume_restrict_pi_eq], pairingToForest_eq_sum_comp]
    have hmon : ∀ s : Finset (pairingGraph Q).ConnectedComponent,
        (∏ C ∈ s, concretePiF Λ K (pairingCompDiagram Q C)) =
          piFAlg Λ K hG.kernel_symm (forestMonomialF
            (∑ C ∈ s, Finsupp.single (pairingCompDiagram Q C).toFeynmanDiagram 1)) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simp [forestMonomialF_def]
      | cons C s hCs ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, ← piF_mk Λ K hG.kernel_symm]
        have hX : piF Λ K hG.kernel_symm (pairingCompDiagram Q C).toFeynmanDiagram =
            piFAlg Λ K hG.kernel_symm
              (forestMonomialF (Finsupp.single (pairingCompDiagram Q C).toFeynmanDiagram 1)) := by
          rw [piFAlg_forestMonomialF, Finsupp.support_single _ one_ne_zero,
            Finset.prod_singleton, Finsupp.single_eq_same, pow_one]
        rw [hX, ← map_mul]; congr 1; simp [forestMonomialF_def]
    exact hmon Finset.univ
  rw [MeasureTheory.integral_finsetSum _ fun Q _ ↦ (hpair_fact Q).1]
  simp_rw [fun Q ↦ (hpair_fact Q).2]
  rw [← Finset.sum_fiberwise_of_maps_to (g := pairingToForest) (t := forestFiberOfTotal β)
    fun Q _ ↦ mem_forestFiberOfTotal.mpr (forestTotalMultiIndex_pairingToForest hβ0 Q)]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  rw [Finset.sum_congr rfl (fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2]), Finset.sum_const,
    nsmul_eq_mul]
  congr 1; norm_cast
  have hcard : ∀ γ : RawMultiIndex, forestTotalMultiIndex F = γ →
      forestPairingCount F =
        (Finset.univ.filter fun P : LooplessPairing γ ↦ pairingToForest P = F).card := by
    intro γ hγ; subst hγ; exact forestPairingCount_eq_card_filter F
  exact (hcard β (mem_forestFiberOfTotal.mp hF)).symm

/-! ### 4. Interaction Action, Moments, and Cumulant Sequences -/

/-- Spatial interaction action `-\sum_k \alpha_k \int_\Lambda H_k(X(x)) dx`. -/
noncomputable def vertexAction {d : ℕ} {Ω : Type*}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (α : ℕ →₀ ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ α.support, (-α k) * ∫ x in Λ, (scaledHermite k (K 0)).eval (X x ω)

/-- Unfolding lemma for `vertexAction`. -/
theorem vertexAction_def {d : ℕ} {Ω : Type*}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (α : ℕ →₀ ℝ) (ω : Ω) :
    vertexAction Λ K X α ω =
      ∑ k ∈ α.support, (-α k) * ∫ x in Λ, (scaledHermite k (K 0)).eval (X x ω) := by rfl

/-- `n`-th moment `\mathbb{E}[(-\sum_k \alpha_k \int_\Lambda H_k(X(x)) dx)^n]` of the
interaction action. -/
noncomputable def interactionMoment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    (α : ℕ →₀ ℝ) (n : ℕ) : ℝ :=
  ∫ ω, (vertexAction Λ K X α ω) ^ n ∂P

/-- Unfolding lemma for `interactionMoment`. -/
theorem interactionMoment_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    (α : ℕ →₀ ℝ) (n : ℕ) :
    interactionMoment Λ K X P α n = ∫ ω, (vertexAction Λ K X α ω) ^ n ∂P := by rfl

@[simp]
theorem interactionMoment_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] (α : ℕ →₀ ℝ) :
    interactionMoment Λ K X P α 0 = 1 := by
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  simp [interactionMoment_def]

/-- Formal exponential moment-generating series `Z(\alpha) / Z(0)` of the interaction action. -/
noncomputable def diagramMomentSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    (α : ℕ →₀ ℝ) : PowerSeries ℝ :=
  1 + PowerSeries.expGenSeries (interactionMoment Λ K X P α)

/-- Unfolding lemma for `diagramMomentSeries`. -/
theorem diagramMomentSeries_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    (α : ℕ →₀ ℝ) :
    diagramMomentSeries Λ K X P α =
      1 + PowerSeries.expGenSeries (interactionMoment Λ K X P α) := by rfl

@[simp]
theorem constantCoeff_diagramMomentSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (α : ℕ →₀ ℝ) :
    PowerSeries.constantCoeff (diagramMomentSeries Λ K X P α) = 1 := by
  simp [diagramMomentSeries_def]

@[simp]
theorem coeff_diagramMomentSeries_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (α : ℕ →₀ ℝ) :
    PowerSeries.coeff 0 (diagramMomentSeries Λ K X P α) = 1 := by
  simp [diagramMomentSeries_def]

@[simp]
theorem coeff_diagramMomentSeries_succ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (α : ℕ →₀ ℝ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (diagramMomentSeries Λ K X P α) =
      algebraMap ℚ ℝ (((n + 1).factorial : ℚ)⁻¹) * interactionMoment Λ K X P α (n + 1) := by
  rw [diagramMomentSeries_def, map_add, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero n), zero_add, PowerSeries.coeff_expGenSeries_succ]

/-- Connected `m`-vertex Feynman-diagram cumulant coefficient (multiplied by `m!`). -/
noncomputable def connectedCumulantDiagramSeq {d : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (hK : ∀ z, K (-z) = K z) (α : ℕ →₀ ℝ) (m : ℕ) : ℝ :=
  (m.factorial : ℝ) * ∑ Γ ∈ diagramOfSizeWithRule α.support m,
    (upsilonF α Γ * (diagramPairingCount Γ : ℝ) / (hatSymmFactorF Γ : ℝ)) * piF Λ K hK Γ

/-- Unfolding lemma for `connectedCumulantDiagramSeq`. -/
theorem connectedCumulantDiagramSeq_def {d : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (hK : ∀ z, K (-z) = K z) (α : ℕ →₀ ℝ) (m : ℕ) :
    connectedCumulantDiagramSeq Λ K hK α m =
      (m.factorial : ℝ) * ∑ Γ ∈ diagramOfSizeWithRule α.support m,
        (upsilonF α Γ * (diagramPairingCount Γ : ℝ) / (hatSymmFactorF Γ : ℝ)) *
          piF Λ K hK Γ := by rfl

@[simp]
theorem connectedCumulantDiagramSeq_zero {d : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (hK : ∀ z, K (-z) = K z) (α : ℕ →₀ ℝ) :
    connectedCumulantDiagramSeq Λ K hK α 0 = 0 := by
  have hempty : diagramOfSizeWithRule α.support 0 = ∅ := Finset.eq_empty_of_forall_notMem
    fun Γ hΓ ↦ by have := (mem_diagramOfSizeWithRule.mp hΓ).1; have := Γ.two_le_numVertices; omega
  simp [connectedCumulantDiagramSeq_def, hempty]

@[simp]
theorem connectedCumulantDiagramSeq_one {d : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (hK : ∀ z, K (-z) = K z) (α : ℕ →₀ ℝ) :
    connectedCumulantDiagramSeq Λ K hK α 1 = 0 := by
  have hempty : diagramOfSizeWithRule α.support 1 = ∅ := Finset.eq_empty_of_forall_notMem
    fun Γ hΓ ↦ by have := (mem_diagramOfSizeWithRule.mp hΓ).1; have := Γ.two_le_numVertices; omega
  simp [connectedCumulantDiagramSeq_def, hempty]

/-- Connected `m`-vertex multi-index cumulant coefficient (multiplied by `m!`). -/
noncomputable def connectedCumulantMultiSeq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    (α : ℕ →₀ ℝ) (m : ℕ) : ℝ :=
  (m.factorial : ℝ) * ∑ β ∈ multiIndexOfSizeWithRule α.support m,
    (upsilonM α β / (hatSymmFactorM β : ℝ)) * piM Λ K X P β

/-- Unfolding lemma for `connectedCumulantMultiSeq`. -/
theorem connectedCumulantMultiSeq_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    (α : ℕ →₀ ℝ) (m : ℕ) :
    connectedCumulantMultiSeq Λ K X P α m =
      (m.factorial : ℝ) * ∑ β ∈ multiIndexOfSizeWithRule α.support m,
        (upsilonM α β / (hatSymmFactorM β : ℝ)) * piM Λ K X P β := by rfl

@[simp]
theorem connectedCumulantMultiSeq_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (α : ℕ →₀ ℝ) :
    connectedCumulantMultiSeq Λ K X P α 0 = 0 := by
  have hempty : multiIndexOfSizeWithRule α.support 0 = ∅ := Finset.eq_empty_of_forall_notMem
    fun β hβ ↦ by
      have := (mem_multiIndexOfSizeWithRule.mp hβ).1; have := MultiIndex.two_le_multiNorm β; omega
  simp [connectedCumulantMultiSeq_def, hempty]

@[simp]
theorem connectedCumulantMultiSeq_one {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (α : ℕ →₀ ℝ) :
    connectedCumulantMultiSeq Λ K X P α 1 = 0 := by
  have hempty : multiIndexOfSizeWithRule α.support 1 = ∅ := Finset.eq_empty_of_forall_notMem
    fun β hβ ↦ by
      have := (mem_multiIndexOfSizeWithRule.mp hβ).1; have := MultiIndex.two_le_multiNorm β; omega
  simp [connectedCumulantMultiSeq_def, hempty]

/-- Equality of the Feynman-diagram and multi-index cumulant sequences (`L2876–2878`) via
`coro_commute` and `mapPAlg_X_eq_sum_diagramPairingCount`. -/
theorem connectedCumulantDiagramSeq_eq_multiSeq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] (α : ℕ →₀ ℝ) (m : ℕ) :
    connectedCumulantDiagramSeq Λ K hG.kernel_symm α m =
      connectedCumulantMultiSeq Λ K X P α m := by
  classical
  rw [connectedCumulantDiagramSeq_def, connectedCumulantMultiSeq_def, diagramOfSizeWithRule,
    Finset.sum_biUnion]
  · congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hterm : (∑ Γ ∈ fiberFinset β,
          (upsilonF α Γ * (diagramPairingCount Γ : ℝ) / (hatSymmFactorF Γ : ℝ)) *
            piF Λ K hG.kernel_symm Γ) =
        (upsilonM α β / (hatSymmFactorM β : ℝ)) *
          ∑ Γ ∈ fiberFinset β, (diagramPairingCount Γ : ℝ) * piF Λ K hG.kernel_symm Γ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
      rw [← mem_fiberFinset.mp hΓ, upsilonM_countingMap, hatSymmFactorM_countingMap]; ring
    have hpi : piM Λ K X P β =
        ∑ Γ ∈ fiberFinset β, (diagramPairingCount Γ : ℝ) * piF Λ K hG.kernel_symm Γ := by
      rw [coro_commute Λ K X P β, mapPAlg_X_eq_sum_diagramPairingCount, map_sum]
      simp only [map_smul, piFAlg_X, smul_eq_mul]
    rw [hterm, hpi]
  · intro β₁ _ β₂ _ hne
    exact Finset.disjoint_left.mpr fun Γ h1 h2 ↦
      hne ((mem_fiberFinset.mp h1).symm.trans (mem_fiberFinset.mp h2))

/-! ### 5. Bell Polynomial Identity and Main Cumulant Theorems (`prop:cumulant_F`) -/

/-- Expansion of `interactionMoment Λ K X P α n` as a weighted sum over diagram forests of
total size `n`. -/
theorem interactionMoment_eq_sum_forestOfSizeWithRule {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] {α : ℕ →₀ ℝ} (hα0 : α 0 = 0) (n : ℕ) :
    interactionMoment Λ K X P α n =
      (n.factorial : ℝ) * ∑ F ∈ forestOfSizeWithRule α.support n,
        ∏ Γ ∈ F.support,
          ((upsilonF α Γ * (diagramPairingCount Γ : ℝ) / (hatSymmFactorF Γ : ℝ) *
            piF Λ K hG.kernel_symm Γ) ^ (F Γ) / ((F Γ).factorial : ℝ)) := by
  classical
  let rawOf : (ℕ → ℕ) → RawMultiIndex := fun c ↦ ∑ k ∈ α.support, Finsupp.single k (c k)
  have hrawOf_apply : ∀ (c : ℕ → ℕ) (k : ℕ),
      rawOf c k = if k ∈ α.support then c k else 0 := fun c k ↦ by
    change (Finsupp.applyAddHom k) (∑ j ∈ α.support, Finsupp.single j (c j)) = _
    rw [map_sum]
    simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  have hrawOf_mem : ∀ (c : ℕ → ℕ) {k : ℕ}, k ∈ α.support → rawOf c k = c k :=
    fun c k hk ↦ (hrawOf_apply c k).trans (ite_eq_left hk)
  have hrawOf_supp : ∀ c, (rawOf c).support ⊆ α.support := fun c k hk ↦ by
    rw [Finsupp.mem_support_iff, hrawOf_apply] at hk
    by_contra hnot; exact hk (ite_eq_right hnot)
  have h0not : (0 : ℕ) ∉ α.support := fun h ↦ Finsupp.mem_support_iff.mp h hα0
  have hrawOf_zero : ∀ c, rawOf c 0 = 0 := fun c ↦ by rw [hrawOf_apply, ite_eq_right h0not]
  have hpt : ∀ ω : Ω, (vertexAction Λ K X α ω) ^ n =
      ∑ c ∈ α.support.piAntidiag n,
        ((Nat.multinomial α.support c : ℝ) * upsilonRaw α (rawOf c)) *
          ∏ k ∈ (rawOf c).support,
            (∫ x in Λ, (scaledHermite k (K 0)).eval (X x ω)) ^ (rawOf c k) := fun ω ↦ by
    rw [vertexAction_def, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [mul_pow, Finset.prod_mul_distrib]
    have hu : (∏ k ∈ α.support, (-α k) ^ (c k)) = upsilonRaw α (rawOf c) := by
      rw [upsilonRaw_def]
      refine (Finset.prod_subset (hrawOf_supp c) fun k hk hknot ↦ ?_).symm.trans
        (Finset.prod_congr rfl fun k hk ↦ by rw [hrawOf_mem c (hrawOf_supp c hk)])
      have h0 : c k = 0 := (hrawOf_mem c hk).symm.trans (Finsupp.notMem_support_iff.mp hknot)
      rw [h0, pow_zero]
    have hprod : (∏ k ∈ α.support, (∫ x in Λ, (scaledHermite k (K 0)).eval (X x ω)) ^ (c k)) =
        ∏ k ∈ (rawOf c).support,
          (∫ x in Λ, (scaledHermite k (K 0)).eval (X x ω)) ^ (rawOf c k) := by
      refine (Finset.prod_subset (hrawOf_supp c) fun k hk hknot ↦ ?_).symm.trans
        (Finset.prod_congr rfl fun k hk ↦ by rw [hrawOf_mem c (hrawOf_supp c hk)])
      have h0 : c k = 0 := (hrawOf_mem c hk).symm.trans (Finsupp.notMem_support_iff.mp hknot)
      rw [h0, pow_zero]
    rw [hu, hprod, mul_assoc]
  rw [interactionMoment_def]; simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum _ fun c _ ↦
    (integrable_raw_vertex_prod Λ K X P (rawOf c)).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul]
  have hsum_raw :
      (∑ c ∈ α.support.piAntidiag n,
        ((Nat.multinomial α.support c : ℝ) * upsilonRaw α (rawOf c)) *
          ∫ ω, (∏ k ∈ (rawOf c).support,
            (∫ x in Λ, (scaledHermite k (K 0)).eval (X x ω)) ^ (rawOf c k)) ∂P) =
      ∑ β ∈ rawMultiIndexOfSizeWithRule α.support n,
        ((n.factorial : ℝ) / (rawHatSymmFactorM β : ℝ) * upsilonRaw α β) *
          ∑ F ∈ forestFiberOfTotal β,
            (forestPairingCount F : ℝ) * piFAlg Λ K hG.kernel_symm (forestMonomialF F) := by
    refine Finset.sum_bij (fun c _ ↦ rawOf c) ?_ ?_ ?_ ?_
    · intro c hc
      rw [mem_rawMultiIndexOfSizeWithRule]
      refine ⟨?_, hrawOf_supp c⟩
      rw [multiNorm_sum]
      simpa only [multiNorm_single] using (Finset.mem_piAntidiag.mp hc).1
    · intro c₁ hc₁ c₂ hc₂ heq; ext k
      by_cases hk : k ∈ α.support
      · have h := congrFun (congrArg DFunLike.coe heq) k
        simpa [hrawOf_mem _ hk] using h
      · rw [not_imp_comm.mp ((Finset.mem_piAntidiag.mp hc₁).2 k) hk,
          not_imp_comm.mp ((Finset.mem_piAntidiag.mp hc₂).2 k) hk]
    · intro β hβ
      obtain ⟨hnorm, hsub⟩ := mem_rawMultiIndexOfSizeWithRule.mp hβ
      refine ⟨(β : ℕ → ℕ),
        Finset.mem_piAntidiag.mpr ⟨?_, fun k hk ↦ hsub (Finsupp.mem_support_iff.mpr hk)⟩, ?_⟩
      · rw [multiNorm_def, Finsupp.sum] at hnorm
        rw [← Finset.sum_subset hsub fun k _ hk ↦ Finsupp.notMem_support_iff.mp hk]; exact hnorm
      · ext k; by_cases hk : k ∈ α.support
        · exact hrawOf_mem (β : ℕ → ℕ) hk
        · rw [hrawOf_apply, ite_eq_right hk]
          exact (Finsupp.notMem_support_iff.mp fun h ↦ hk (hsub h)).symm
    · intro c hc
      rw [eq_pairing_problem_raw Λ K X P (rawOf c) (hrawOf_zero c)]
      congr 2
      have hhat :
          (∏ k ∈ α.support, ((c k).factorial : ℝ)) = (rawHatSymmFactorM (rawOf c) : ℝ) := by
        rw [rawHatSymmFactorM_def, Nat.cast_prod]
        refine (Finset.prod_subset (hrawOf_supp c) fun k hk hknot ↦ ?_).symm.trans
          (Finset.prod_congr rfl fun k hk ↦ by rw [hrawOf_mem c (hrawOf_supp c hk)])
        have h0 : c k = 0 := (hrawOf_mem c hk).symm.trans (Finsupp.notMem_support_iff.mp hknot)
        rw [h0, Nat.factorial_zero, Nat.cast_one]
      have hspec : (rawHatSymmFactorM (rawOf c) : ℝ) * (Nat.multinomial α.support c : ℝ) =
          (n.factorial : ℝ) := by
        rw [← hhat]
        exact_mod_cast (Nat.multinomial_spec α.support c).trans
          (congrArg Nat.factorial (Finset.mem_piAntidiag.mp hc).1)
      have hne : (rawHatSymmFactorM (rawOf c) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (rawHatSymmFactorM_pos _).ne'
      exact (eq_div_iff hne).mpr (by rw [mul_comm]; exact hspec)
  rw [hsum_raw]
  have hdisj : (rawMultiIndexOfSizeWithRule α.support n : Set RawMultiIndex).PairwiseDisjoint
      forestFiberOfTotal := fun β₁ _ β₂ _ hne ↦ Finset.disjoint_left.mpr fun F h1 h2 ↦
    hne ((mem_forestFiberOfTotal.mp h1).symm.trans (mem_forestFiberOfTotal.mp h2))
  have hcollapse :
      (∑ β ∈ rawMultiIndexOfSizeWithRule α.support n,
          ((n.factorial : ℝ) / (rawHatSymmFactorM β : ℝ) * upsilonRaw α β) *
            ∑ F ∈ forestFiberOfTotal β,
              (forestPairingCount F : ℝ) * piFAlg Λ K hG.kernel_symm (forestMonomialF F)) =
      ∑ F ∈ forestOfSizeWithRule α.support n,
        (n.factorial : ℝ) * (upsilonRaw α (forestTotalMultiIndex F) *
          ((forestPairingCount F : ℝ) / (rawHatSymmFactorM (forestTotalMultiIndex F) : ℝ)) *
          piFAlg Λ K hG.kernel_symm (forestMonomialF F)) := by
    simp_rw [Finset.mul_sum]
    rw [forestOfSizeWithRule, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun F hF ↦ ?_
    rw [mem_forestFiberOfTotal.mp hF]; ring
  rw [hcollapse, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [upsilonRaw_forestTotalMultiIndex α F, forestPairingCount_div_rawHatSymmFactorM F,
    piFAlg_forestMonomialF, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun Γ _ ↦ ?_
  simp_rw [mul_pow, div_pow]; ring

private theorem completeBellPoly_diagram_weights {S : Finset ℕ} (c : FeynmanDiagram → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    Combinatorics.completeBellPoly n
        (fun m ↦ (m.factorial : ℝ) * ∑ Γ ∈ diagramOfSizeWithRule S m, c Γ) =
      (n.factorial : ℝ) * ∑ F ∈ forestOfSizeWithRule S n,
        ∏ Γ ∈ F.support, ((c Γ) ^ (F Γ) / ((F Γ).factorial : ℝ)) := by
  classical
  let ι := Finset.Icc 1 n
  let L : Finset (ι → ℕ) :=
    (Fintype.piFinset fun _ : ι ↦ Finset.range (n + 1)).filter
      fun l ↦ ∑ i : ι, i.1 * l i = n
  rw [Combinatorics.completeBellPoly_eq_sum_piAntidiag hn]
  have hstep1 :
      (∑ l ∈ L,
        algebraMap ℚ ℝ ((n.factorial : ℚ) / (∏ i : ι, ((l i).factorial : ℚ))) *
          ∏ i : ι, (algebraMap ℚ ℝ ((i.1.factorial : ℚ)⁻¹) *
            ((i.1.factorial : ℝ) * ∑ Γ ∈ diagramOfSizeWithRule S i.1, c Γ)) ^ l i) =
      (n.factorial : ℝ) * ∑ l ∈ L, ∏ i : ι,
        (((l i).factorial : ℝ)⁻¹ * (∑ Γ ∈ diagramOfSizeWithRule S i.1, c Γ) ^ (l i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hq1 : algebraMap ℚ ℝ ((n.factorial : ℚ) / (∏ i : ι, ((l i).factorial : ℚ))) =
        (n.factorial : ℝ) * (∏ i : ι, ((l i).factorial : ℝ)⁻¹) := by
      simp [div_eq_mul_inv, Finset.prod_inv_distrib]
    have hq2 : ∀ i : ι, algebraMap ℚ ℝ ((i.1.factorial : ℚ)⁻¹) *
        ((i.1.factorial : ℝ) * ∑ Γ ∈ diagramOfSizeWithRule S i.1, c Γ) =
        ∑ Γ ∈ diagramOfSizeWithRule S i.1, c Γ := fun i ↦ by
      have hi : (i.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ hi, one_mul]
    have hprod2 :
        (∏ i : ι, (algebraMap ℚ ℝ ((i.1.factorial : ℚ)⁻¹) *
            ((i.1.factorial : ℝ) * ∑ Γ ∈ diagramOfSizeWithRule S i.1, c Γ)) ^ l i) =
          ∏ i : ι, (∑ Γ ∈ diagramOfSizeWithRule S i.1, c Γ) ^ l i :=
      Finset.prod_congr rfl fun i _ ↦ by rw [hq2 i]
    rw [hq1, hprod2, mul_assoc, ← Finset.prod_mul_distrib]
  rw [hstep1]
  have hprod_expand : ∀ l : ι → ℕ,
      (∏ i : ι, (((l i).factorial : ℝ)⁻¹ * (∑ Γ ∈ diagramOfSizeWithRule S i.1, c Γ) ^ (l i))) =
        ∑ p ∈ (Finset.univ : Finset ι).pi
            (fun i ↦ (diagramOfSizeWithRule S i.1).piAntidiag (l i)),
          ∏ i : ι, ∏ Γ ∈ diagramOfSizeWithRule S i.1,
            ((c Γ) ^ (p i (Finset.mem_univ i) Γ) /
              ((p i (Finset.mem_univ i) Γ).factorial : ℝ)) := fun l ↦ by
    have hfac : ∀ i : ι,
        (((l i).factorial : ℝ)⁻¹ * (∑ Γ ∈ diagramOfSizeWithRule S i.1, c Γ) ^ (l i)) =
          ∑ g ∈ (diagramOfSizeWithRule S i.1).piAntidiag (l i),
            ∏ Γ ∈ diagramOfSizeWithRule S i.1, ((c Γ) ^ (g Γ) / ((g Γ).factorial : ℝ)) :=
      fun i ↦ by
        rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g hg ↦ ?_
        have hspec : (∏ Γ ∈ diagramOfSizeWithRule S i.1, ((g Γ).factorial : ℝ)) *
              (Nat.multinomial (diagramOfSizeWithRule S i.1) g : ℝ) = ((l i).factorial : ℝ) := by
          exact_mod_cast (Nat.multinomial_spec (diagramOfSizeWithRule S i.1) g).trans
            (congrArg Nat.factorial (Finset.mem_piAntidiag.mp hg).1)
        have hl0 : ((l i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hg0 : (∏ Γ ∈ diagramOfSizeWithRule S i.1, ((g Γ).factorial : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmult :
            ((l i).factorial : ℝ)⁻¹ *
                (Nat.multinomial (diagramOfSizeWithRule S i.1) g : ℝ) =
              ∏ Γ ∈ diagramOfSizeWithRule S i.1, ((g Γ).factorial : ℝ)⁻¹ := by
          rw [Finset.prod_inv_distrib, inv_mul_eq_iff_eq_mul₀ hl0, eq_mul_inv_iff_mul_eq₀ hg0,
            mul_comm, hspec]
        rw [← mul_assoc, hmult, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun Γ _ ↦ by ring
    rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact Finset.prod_attach (Finset.univ : Finset ι)
      fun i ↦ ∏ Γ ∈ diagramOfSizeWithRule S i.1,
        ((c Γ) ^ (p i (Finset.mem_univ i) Γ) / ((p i (Finset.mem_univ i) Γ).factorial : ℝ))
  simp_rw [hprod_expand]
  rw [Finset.sum_sigma']
  congr 1
  let dom := L.sigma fun l ↦
    (Finset.univ : Finset ι).pi fun i ↦ (diagramOfSizeWithRule S i.1).piAntidiag (l i)
  let toForest : (Σ l : ι → ℕ, (i : ι) → i ∈ (Finset.univ : Finset ι) → (FeynmanDiagram → ℕ)) →
      DiagramForest := fun ⟨_, p⟩ ↦
    ∑ i : ι, ∑ Γ ∈ diagramOfSizeWithRule S i.1, Finsupp.single Γ (p i (Finset.mem_univ i) Γ)
  have hdisj : ∀ {i₁ i₂ : ι} {Γ : FeynmanDiagram},
      Γ ∈ diagramOfSizeWithRule S i₁.1 → Γ ∈ diagramOfSizeWithRule S i₂.1 → i₁ = i₂ := by
    intro i₁ i₂ Γ h1 h2
    exact Subtype.ext ((mem_diagramOfSizeWithRule.mp h1).1.symm.trans
      (mem_diagramOfSizeWithRule.mp h2).1)
  have htoForest_apply :
      ∀ (p : (i : ι) → i ∈ (Finset.univ : Finset ι) → (FeynmanDiagram → ℕ))
        (Γ : FeynmanDiagram),
      (∑ i : ι, ∑ Δ ∈ diagramOfSizeWithRule S i.1,
          Finsupp.single Δ (p i (Finset.mem_univ i) Δ)) Γ =
        ∑ i : ι, if Γ ∈ diagramOfSizeWithRule S i.1 then p i (Finset.mem_univ i) Γ else 0 := by
    intro p Γ
    change (Finsupp.applyAddHom Γ) _ = _
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  have htoForest_mem :
      ∀ (p : (i : ι) → i ∈ (Finset.univ : Finset ι) → (FeynmanDiagram → ℕ))
        (i : ι) (Γ : FeynmanDiagram), Γ ∈ diagramOfSizeWithRule S i.1 →
      (∑ j : ι, ∑ Δ ∈ diagramOfSizeWithRule S j.1,
          Finsupp.single Δ (p j (Finset.mem_univ j) Δ)) Γ =
        p i (Finset.mem_univ i) Γ := fun p i Γ hΓ ↦ by
    rw [htoForest_apply]
    exact (Finset.sum_eq_single i (fun j _ hji ↦ ite_eq_right fun hj ↦ hji (hdisj hj hΓ))
      fun h ↦ absurd (Finset.mem_univ i) h).trans (ite_eq_left hΓ)
  refine Finset.sum_bij (fun x _ ↦ toForest x) ?_ ?_ ?_ ?_
  · rintro ⟨l, p⟩ hx
    obtain ⟨hl, hp⟩ := Finset.mem_sigma.mp hx
    rw [Finset.mem_pi] at hp
    dsimp only at hl hp
    rw [mem_forestOfSizeWithRule]
    refine ⟨?_, fun Γ hΓ ↦ ?_⟩
    · have hnorm : multiNorm (forestTotalMultiIndex (toForest ⟨l, p⟩)) =
          ∑ i : ι, i.1 * l i := by
        simp only [toForest, forestTotalMultiIndex_sum, multiNorm_sum,
          forestTotalMultiIndex_single]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsum_i : ∑ Γ ∈ diagramOfSizeWithRule S i.1,
            multiNorm (p i (Finset.mem_univ i) Γ • (countingMap Γ).1) =
            ∑ Γ ∈ diagramOfSizeWithRule S i.1, i.1 * p i (Finset.mem_univ i) Γ := by
          refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
          rw [multiNorm_def,
            Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (fun _ _ ↦ rfl)]
          simp only [Finsupp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          rw [← (mem_diagramOfSizeWithRule.mp hΓ).1, ← multiNorm_countingMapRaw Γ,
            multiNorm_def, Finsupp.sum, countingMap_val, mul_comm]
        rw [hsum_i, ← Finset.mul_sum, (Finset.mem_piAntidiag.mp (hp i (Finset.mem_univ i))).1]
      exact hnorm.trans (Finset.mem_filter.mp hl).2
    · rw [Finsupp.mem_support_iff, htoForest_apply, ne_eq, Finset.sum_eq_zero_iff] at hΓ
      push Not at hΓ
      obtain ⟨i, _, hi⟩ := hΓ
      split_ifs at hi with hmem
      · exact (mem_diagramOfSizeWithRule.mp hmem).2
      · exact absurd rfl hi
  · rintro ⟨l₁, p₁⟩ hx₁ ⟨l₂, p₂⟩ hx₂ heq
    obtain ⟨_, hp₁⟩ := Finset.mem_sigma.mp hx₁
    obtain ⟨_, hp₂⟩ := Finset.mem_sigma.mp hx₂
    rw [Finset.mem_pi] at hp₁ hp₂
    dsimp only at hp₁ hp₂
    have hp_eq : p₁ = p₂ := funext fun i ↦ funext fun _ ↦ funext fun Γ ↦ by
      by_cases hΓ : Γ ∈ diagramOfSizeWithRule S i.1
      · have h1 := htoForest_mem p₁ i Γ hΓ
        have h2 := htoForest_mem p₂ i Γ hΓ
        exact h1.symm.trans ((congrFun (congrArg DFunLike.coe heq) Γ).trans h2)
      · rw [not_imp_comm.mp ((Finset.mem_piAntidiag.mp (hp₁ i (Finset.mem_univ i))).2 Γ) hΓ,
          not_imp_comm.mp ((Finset.mem_piAntidiag.mp (hp₂ i (Finset.mem_univ i))).2 Γ) hΓ]
    have hl_eq : l₁ = l₂ := funext fun i ↦ by
      have h1 := (Finset.mem_piAntidiag.mp (hp₁ i (Finset.mem_univ i))).1
      have h2 := (Finset.mem_piAntidiag.mp (hp₂ i (Finset.mem_univ i))).1
      rw [← h1, ← h2, hp_eq]
    subst hl_eq; subst hp_eq; rfl
  · intro F hF
    obtain ⟨hnorm, hall⟩ := mem_forestOfSizeWithRule.mp hF
    let l : ι → ℕ := fun i ↦ ∑ Γ ∈ diagramOfSizeWithRule S i.1, F Γ
    let p : (i : ι) → i ∈ (Finset.univ : Finset ι) → (FeynmanDiagram → ℕ) :=
      fun i _ Γ ↦ if Γ ∈ diagramOfSizeWithRule S i.1 then F Γ else 0
    have hF_mem : ∀ Γ ∈ F.support,
        ∃ i : ι, Γ ∈ diagramOfSizeWithRule S i.1 := fun Γ hΓ ↦ by
      have hle : F Γ * Γ.numVertices ≤ n := by
        rw [← hnorm, multiNorm_forestTotalMultiIndex]
        exact Finset.single_le_sum (f := fun Δ ↦ F Δ * Δ.numVertices)
          (fun _ _ ↦ Nat.zero_le _) hΓ
      have hpos : 1 ≤ F Γ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hΓ)
      have hnv : 1 ≤ Γ.numVertices ∧ Γ.numVertices ≤ n :=
        ⟨le_trans (by omega) Γ.two_le_numVertices, le_trans (Nat.le_mul_of_pos_left _ hpos) hle⟩
      exact ⟨⟨Γ.numVertices, Finset.mem_Icc.mpr hnv⟩,
        mem_diagramOfSizeWithRule.mpr ⟨rfl, hall Γ hΓ⟩⟩
    have hsum_part : ∀ (g : FeynmanDiagram → ℕ), (∀ Γ ∉ F.support, g Γ = 0) →
        (∑ i : ι, ∑ Γ ∈ diagramOfSizeWithRule S i.1, g Γ) = ∑ Γ ∈ F.support, g Γ := fun g hg ↦ by
      rw [← Finset.sum_biUnion fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun Γ h1 h2 ↦
        hne (hdisj h1 h2)]
      refine (Finset.sum_subset_zero_on_sdiff (f := g)
        (fun Γ hΓ ↦ let ⟨i, hi⟩ := hF_mem Γ hΓ
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
        (fun Γ hΓ ↦ hg Γ (Finset.mem_sdiff.mp hΓ).2) fun _ _ ↦ rfl).symm
    have hsum_il : ∑ i : ι, i.1 * l i = n := by
      have heq : ∑ i : ι, i.1 * l i =
          ∑ i : ι, ∑ Γ ∈ diagramOfSizeWithRule S i.1, F Γ * Γ.numVertices :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Γ hΓ ↦ by
            rw [(mem_diagramOfSizeWithRule.mp hΓ).1, mul_comm]
      rw [heq, hsum_part _ fun Γ hΓ ↦ by simp [Finsupp.notMem_support_iff.mp hΓ],
        ← multiNorm_forestTotalMultiIndex, hnorm]
    have hl_mem : l ∈ L := by
      refine Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_, hsum_il⟩
      have hle1 : l i ≤ i.1 * l i := Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp i.2).1
      have hle2 : i.1 * l i ≤ ∑ j : ι, j.1 * l j :=
        Finset.single_le_sum (f := fun j : ι ↦ j.1 * l j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    have hp_mem : p ∈ (Finset.univ : Finset ι).pi fun i ↦
        (diagramOfSizeWithRule S i.1).piAntidiag (l i) :=
      Finset.mem_pi.mpr fun i _ ↦ Finset.mem_piAntidiag.mpr
        ⟨Finset.sum_congr rfl fun Γ hΓ ↦ ite_eq_left hΓ, fun Γ hΓ ↦ by
          by_contra hnot; exact hΓ (ite_eq_right hnot)⟩
    refine ⟨⟨l, p⟩, Finset.mem_sigma.mpr ⟨hl_mem, hp_mem⟩, Finsupp.ext fun Γ ↦ ?_⟩
    by_cases hΓ : Γ ∈ F.support
    · obtain ⟨i, hi⟩ := hF_mem Γ hΓ
      exact (htoForest_mem p i Γ hi).trans (ite_eq_left hi)
    · have hF0 : F Γ = 0 := Finsupp.notMem_support_iff.mp hΓ
      rw [hF0, htoForest_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by dsimp only [p]; split_ifs <;> simp [hF0]
  · rintro ⟨l, p⟩ hx
    have hdisj_all : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
        (fun i ↦ diagramOfSizeWithRule S i.1) := fun i₁ _ i₂ _ hne ↦
      Finset.disjoint_left.mpr fun Γ h1 h2 ↦ hne (hdisj h1 h2)
    have hsubF : (toForest ⟨l, p⟩).support ⊆
        (Finset.univ : Finset ι).biUnion (fun i ↦ diagramOfSizeWithRule S i.1) := by
      intro Γ hΓ
      rw [Finsupp.mem_support_iff, htoForest_apply, ne_eq, Finset.sum_eq_zero_iff] at hΓ
      push Not at hΓ
      obtain ⟨i, _, hi⟩ := hΓ
      split_ifs at hi with hmem
      · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩
      · exact absurd rfl hi
    have hprod_eq : (∏ Γ ∈ (toForest ⟨l, p⟩).support,
          ((c Γ) ^ (toForest ⟨l, p⟩ Γ) / ((toForest ⟨l, p⟩ Γ).factorial : ℝ))) =
        ∏ i : ι, ∏ Γ ∈ diagramOfSizeWithRule S i.1,
          ((c Γ) ^ (toForest ⟨l, p⟩ Γ) / ((toForest ⟨l, p⟩ Γ).factorial : ℝ)) := by
      rw [← Finset.prod_biUnion hdisj_all]
      refine Finset.prod_subset hsubF fun Γ _ hnot ↦ ?_
      have h0 : (toForest ⟨l, p⟩) Γ = 0 := Finsupp.notMem_support_iff.mp hnot
      rw [h0, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [hprod_eq]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun Γ hΓ ↦ by
      rw [htoForest_mem p i Γ hΓ]

/-- Moment-cumulant Bell polynomial identity for all `n : ℕ`. -/
theorem interactionMoment_eq_completeBellPoly {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] {α : ℕ →₀ ℝ} (hα0 : α 0 = 0) (n : ℕ) :
    interactionMoment Λ K X P α n =
      Combinatorics.completeBellPoly n (connectedCumulantDiagramSeq Λ K hG.kernel_symm α) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [interactionMoment_zero, Combinatorics.completeBellPoly_zero]
  · rw [interactionMoment_eq_sum_forestOfSizeWithRule Λ K X P hα0 n]
    have hseq : connectedCumulantDiagramSeq Λ K hG.kernel_symm α =
        fun m ↦ (m.factorial : ℝ) * ∑ Γ ∈ diagramOfSizeWithRule α.support m,
          (upsilonF α Γ * (diagramPairingCount Γ : ℝ) / (hatSymmFactorF Γ : ℝ)) *
            piF Λ K hG.kernel_symm Γ :=
      funext fun m ↦ connectedCumulantDiagramSeq_def _ _ _ _ m
    rw [hseq, completeBellPoly_diagram_weights _ hn]

/-- **Lemma `prop:cumulant_F`** (`multi_indices_QFT.tex`, `L2793–2841`):
formal cumulant expansion of the partition function in terms of connected Feynman diagrams. -/
theorem prop_cumulant_F {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] {α : ℕ →₀ ℝ} (hα0 : α 0 = 0) :
    PowerSeries.logOf (diagramMomentSeries Λ K X P α) =
      PowerSeries.expGenSeries (connectedCumulantDiagramSeq Λ K hG.kernel_symm α) := by
  ext n
  rw [diagramMomentSeries_def, PowerSeries.logOf_one_add_expGenSeries,
    PowerSeries.coeff_logarithmicBellSeries,
    Combinatorics.logarithmicBellPoly_congr (n := n)
      (fun m _ _ ↦ interactionMoment_eq_completeBellPoly Λ K X P hα0 m),
    Combinatorics.logarithmicBellPoly_comp_completeBellPoly]
  cases n with
  | zero => simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), PowerSeries.coeff_expGenSeries_succ]

/-- Degree-`n` coefficient form of `prop:cumulant_F` (`L2796`). -/
theorem coeff_logOf_diagramMomentSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] {α : ℕ →₀ ℝ} (hα0 : α 0 = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (PowerSeries.logOf (diagramMomentSeries Λ K X P α)) =
      ∑ Γ ∈ diagramOfSizeWithRule α.support n,
        (upsilonF α Γ * (diagramPairingCount Γ : ℝ) / (hatSymmFactorF Γ : ℝ)) *
          piF Λ K hG.kernel_symm Γ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [prop_cumulant_F Λ K X P hα0, PowerSeries.coeff_expGenSeries_succ,
    connectedCumulantDiagramSeq_def]
  have hne : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Multi-index cumulant expansion of the partition function (`multi_indices_QFT.tex`,
`L2876–2879`). -/
theorem prop_cumulant_M {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] {α : ℕ →₀ ℝ} (hα0 : α 0 = 0) :
    PowerSeries.logOf (diagramMomentSeries Λ K X P α) =
      PowerSeries.expGenSeries (connectedCumulantMultiSeq Λ K X P α) := by
  rw [prop_cumulant_F Λ K X P hα0]
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_expGenSeries_succ, PowerSeries.coeff_expGenSeries_succ,
      connectedCumulantDiagramSeq_eq_multiSeq Λ K X P α (m + 1)]

/-- Degree-`n` coefficient form of the multi-index cumulant expansion (`L2878`). -/
theorem coeff_logOf_diagramMomentSeries_multi {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] {α : ℕ →₀ ℝ} (hα0 : α 0 = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (PowerSeries.logOf (diagramMomentSeries Λ K X P α)) =
      ∑ β ∈ multiIndexOfSizeWithRule α.support n,
        (upsilonM α β / (hatSymmFactorM β : ℝ)) * piM Λ K X P β := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [prop_cumulant_M Λ K X P hα0, PowerSeries.coeff_expGenSeries_succ,
    connectedCumulantMultiSeq_def]
  have hne : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end

end Papers.arxiv_2501_08151
