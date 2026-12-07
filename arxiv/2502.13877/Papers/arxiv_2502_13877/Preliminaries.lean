module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ray Li, Nikhil Shagrithaya, "Near-Optimal
   List-Recovery of Linear Code Families", arXiv:2502.13877 (v2),
   https://arxiv.org/abs/2502.13877. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ListRecovery
public import PaperLib.InformationTheory.Coding.LocalCodeProperties
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Section 2 Preliminaries: Code Parameters, Random Ensembles, and LCL Threshold Hypotheses

This module formalizes Section 2 and Section 2.1 of Ray Li and Nikhil Shagrithaya, *Near-Optimal
List-Recovery of Linear Code Families* (`arXiv:2502.13877v2`, lines 157–245):

1. Linear code rate (`codeRate`, `HasRate`), relative minimum Hamming distance
   (`HasRelativeDistance`), column-generator matrix presentation (`IsColumnGeneratorMatrix`) and
   its bridge to `TauCeti.LinearCode.IsGeneratorMatrix`, vector containment
   (`CodeContainsVectors`), agreement finset (`agr`), list-recovery ball (`listRecoveryBall`),
   `(ρ, ℓ, L)`-list-recoverability (`IsListRecoverable`), and `(ρ, L)`-list-decodability
   (`IsListDecodable`).
2. Uniform probability distributions for random linear codes (`rlcProb`) over generator matrices
   `G : Matrix (Fin k) (Fin n) F` and for random Reed–Solomon evaluation codes (`randomRSProb`)
   over evaluation tuples `α : Fin n → F`, together with probability laws (nonnegativity, unit
   bound, complement, monotonicity, union bound, and intersection lower bound).
3. Section 2.1 local coordinate-wise linear (`b`-LCL) code properties (`CodeProperty`,
   `IsMonotoneIncreasingCodeProperty`, `listRecoveryComplementProfiles`), the Proposition 2.2
   characterization `mem_lclCodeProperty_listRecoveryComplementProfiles_iff`, and the Equation
   (2) cardinality bounds `ncard_listRecoveryComplementProfiles_le` and
   `ncard_listRecoveryComplementProfiles_le_choose_sub`.
4. The cited Levi–Mosheiff–Shagrithaya (`arXiv:2406.02238`) random linear code threshold
   specification (`LmsRlcThresholdSpec`, `LmsRlcThresholdHypothesis`, Theorem 2.1
   `\label{thm:LMS-RLC-thresh}`), the unconditional derivation of Theorem 2.1 part (3) from
   part (2) (`lms_rlc_threshold_part3_of_part2`), the contrapositive rate upper bound
   (`rate_lt_add_of_lmsRlcThresholdSpec`), and the random Reed–Solomon threshold transfer
   hypothesis (`LmsRsReductionHypothesis`, Theorem 2.2 `\label{thm:lms-red}`, Equation (3)
   `\label{eq:MainReductionRLCtoRS}`).

## Main declarations

* `Papers.arxiv_2502_13877.codeRate`, `Papers.arxiv_2502_13877.HasRate`,
  `Papers.arxiv_2502_13877.HasRelativeDistance`,
  `Papers.arxiv_2502_13877.IsColumnGeneratorMatrix`,
  `Papers.arxiv_2502_13877.CodeContainsVectors`
* `Papers.arxiv_2502_13877.agr`, `Papers.arxiv_2502_13877.listRecoveryBall`,
  `Papers.arxiv_2502_13877.IsListRecoverable`, `Papers.arxiv_2502_13877.IsListDecodable`
* `Papers.arxiv_2502_13877.rlcProb`, `Papers.arxiv_2502_13877.randomRSProb`
* `Papers.arxiv_2502_13877.CodeProperty`,
  `Papers.arxiv_2502_13877.IsMonotoneIncreasingCodeProperty`,
  `Papers.arxiv_2502_13877.listRecoveryComplementProfiles`,
  `Papers.arxiv_2502_13877.mem_lclCodeProperty_listRecoveryComplementProfiles_iff`,
  `Papers.arxiv_2502_13877.ncard_listRecoveryComplementProfiles_le`,
  `Papers.arxiv_2502_13877.ncard_listRecoveryComplementProfiles_le_choose_sub`
* `Papers.arxiv_2502_13877.LmsRlcThresholdSpec`,
  `Papers.arxiv_2502_13877.LmsRlcThresholdHypothesis`,
  `Papers.arxiv_2502_13877.lms_rlc_threshold_part3_of_part2`,
  `Papers.arxiv_2502_13877.rate_lt_add_of_lmsRlcThresholdSpec`,
  `Papers.arxiv_2502_13877.LmsRsReductionHypothesis`

## Source correspondence

* `main.tex` (`arXiv:2502.13877v2`), Section 2 and Section 2.1
  (lines 157–245):
  Equation (2),
  Theorem 2.1,
  Theorem 2.2,
  Equation (3).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2502_13877

/-! ### Section 2: Linear code parameters, generator matrices, and list-recovery -/

section CodeParameters

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The **rate** `codeRate C = dim_F(C) / |ι|` of a linear code `C : TauCeti.LinearCode F ι`
(`main.tex` line 164). -/
def codeRate (C : TauCeti.LinearCode F ι) : ℝ :=
  (Module.finrank F C : ℝ) / (Fintype.card ι : ℝ)

/-- Explicit ratio formula for `codeRate`. -/
theorem codeRate_def (C : TauCeti.LinearCode F ι) :
    codeRate C = (Module.finrank F C : ℝ) / (Fintype.card ι : ℝ) := (rfl)

/-- The rate of a linear code is nonnegative. -/
theorem codeRate_nonneg (C : TauCeti.LinearCode F ι) : 0 ≤ codeRate C := by
  rw [codeRate_def]
  positivity

/-- The rate of a linear code is at most `1`. -/
theorem codeRate_le_one (C : TauCeti.LinearCode F ι) : codeRate C ≤ 1 := by
  rw [codeRate_def]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · simp [hn]
  · rw [div_le_one (Nat.cast_pos.mpr hn)]
    have hle : Module.finrank F C ≤ Module.finrank F (ι → F) := Submodule.finrank_le C
    rw [Module.finrank_fintype_fun_eq_card] at hle
    exact Nat.cast_le.mpr hle

/-- Coordinate reindexing preserves the rate of a linear code. -/
@[simp]
theorem codeRate_reindex {κ : Type*} [Fintype κ] (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) :
    codeRate (TauCeti.reindex C e) = codeRate C := by
  simp [codeRate_def, Fintype.card_congr e]

/-- A linear code `C : TauCeti.LinearCode F ι` has rate `R ∈ (0, 1)` if `0 < R < 1` and
`codeRate C = R` (`main.tex` line 164). -/
def HasRate (C : TauCeti.LinearCode F ι) (R : ℝ) : Prop :=
  0 < R ∧ R < 1 ∧ codeRate C = R

/-- Explicit conjunction formula for `HasRate`. -/
theorem hasRate_def (C : TauCeti.LinearCode F ι) (R : ℝ) :
    HasRate C R = (0 < R ∧ R < 1 ∧ codeRate C = R) := (rfl)

/-- Unfolding equivalence for `HasRate`. -/
@[simp, grind =]
theorem hasRate_iff {C : TauCeti.LinearCode F ι} {R : ℝ} :
    HasRate C R ↔ 0 < R ∧ R < 1 ∧ codeRate C = R :=
  Iff.rfl

/-- A linear code `C : TauCeti.LinearCode F ι` has **relative distance** `δ` if every nonzero
codeword `c ∈ C` has Hamming weight at least `δ * Fintype.card ι` (`main.tex` line 165). -/
def HasRelativeDistance [DecidableEq F] (C : TauCeti.LinearCode F ι) (δ : ℝ) : Prop :=
  ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ)

/-- Explicit quantifier formula for `HasRelativeDistance`. -/
theorem hasRelativeDistance_def [DecidableEq F] (C : TauCeti.LinearCode F ι) (δ : ℝ) :
    HasRelativeDistance C δ =
      (∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ)) := (rfl)

/-- Unfolding equivalence for `HasRelativeDistance`. -/
@[simp, grind =]
theorem hasRelativeDistance_iff [DecidableEq F] {C : TauCeti.LinearCode F ι} {δ : ℝ} :
    HasRelativeDistance C δ ↔
      ∀ c ∈ C, c ≠ 0 → δ * (Fintype.card ι : ℝ) ≤ (hammingNorm c : ℝ) :=
  Iff.rfl

/-- `HasRelativeDistance C δ` is monotone decreasing in the threshold `δ`. -/
theorem HasRelativeDistance.mono [DecidableEq F] {C : TauCeti.LinearCode F ι} {δ₁ δ₂ : ℝ}
    (h : HasRelativeDistance C δ₂) (hδ : δ₁ ≤ δ₂) :
    HasRelativeDistance C δ₁ := by
  intro c hc hc0
  have hn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right hδ hn).trans (h c hc hc0)

/-- Any subcode `V ≤ C` inherits `HasRelativeDistance` from `C`. -/
theorem HasRelativeDistance.subcode [DecidableEq F] {V C : TauCeti.LinearCode F ι} {δ : ℝ}
    (h : HasRelativeDistance C δ) (hVC : V ≤ C) :
    HasRelativeDistance V δ :=
  fun c hc ↦ h c (hVC hc)

/-- The **agreement set** `agr x S = {i ∈ ι | x i ∈ S i}` (`main.tex` lines 169–171), bridged to
`InformationTheory.agreementFinset`. -/
abbrev agr {α : Type*} [DecidableEq α] (x : ι → α) (S : ι → Finset α) : Finset ι :=
  InformationTheory.agreementFinset x S

/-- The **`ρ`-radius list-recovery ball** `B(ρ, S)` (`main.tex` lines 173–177), bridged to
`InformationTheory.listRecoveryBall`. -/
abbrev listRecoveryBall {α : Type*} [DecidableEq α] (ρ : ℝ) (S : ι → Finset α) : Set (ι → α) :=
  InformationTheory.listRecoveryBall ρ S

/-- **`(ρ, ℓ, L)`-list-recoverability** of a code `C : Set (ι → α)` (`main.tex` lines 37, 178–179),
bridged to `InformationTheory.IsListRecoverable`. -/
abbrev IsListRecoverable {α : Type*} [DecidableEq α]
    (C : Set (ι → α)) (ρ : ℝ) (ℓ L : ℕ) : Prop :=
  InformationTheory.IsListRecoverable C ρ ℓ L

/-- **`(ρ, L)`-list-decodability** of a code `C : Set (ι → α)` (`main.tex` line 37), bridged to
`InformationTheory.IsListDecodable`. -/
abbrev IsListDecodable {α : Type*} [DecidableEq α] (C : Set (ι → α)) (ρ : ℝ) (L : ℕ) : Prop :=
  InformationTheory.IsListDecodable C ρ L

end CodeParameters

section ColumnGeneratorAndContainment

variable {F ι : Type*} [Field F]

/-- A matrix `G : Matrix ι ρ F` with linearly independent columns is a **column generator matrix**
for `C : TauCeti.LinearCode F ι` (`main.tex` line 166) if its transpose `Gᵀ : Matrix ρ ι F` has
linearly independent rows and generates `C` (`C.IsGeneratorMatrix Gᵀ`). -/
def IsColumnGeneratorMatrix {ρ : Type*} [Fintype ρ]
    (C : TauCeti.LinearCode F ι) (G : Matrix ι ρ F) : Prop :=
  LinearIndependent F Gᵀ.row ∧ C.IsGeneratorMatrix Gᵀ

/-- Explicit conjunction formula for `IsColumnGeneratorMatrix`. -/
theorem isColumnGeneratorMatrix_def {ρ : Type*} [Fintype ρ]
    (C : TauCeti.LinearCode F ι) (G : Matrix ι ρ F) :
    IsColumnGeneratorMatrix C G = (LinearIndependent F Gᵀ.row ∧ C.IsGeneratorMatrix Gᵀ) := (rfl)

/-- Unfolding equivalence for `IsColumnGeneratorMatrix`. -/
@[simp, grind =]
theorem isColumnGeneratorMatrix_iff {ρ : Type*} [Fintype ρ]
    {C : TauCeti.LinearCode F ι} {G : Matrix ι ρ F} :
    IsColumnGeneratorMatrix C G ↔ LinearIndependent F Gᵀ.row ∧ C.IsGeneratorMatrix Gᵀ :=
  Iff.rfl

/-- If `G : Matrix ι ρ F` is a column generator matrix for `C`, then a word `c : ι → F` belongs to
`C` if and only if `c = G *ᵥ a` for some coefficient vector `a : ρ → F` (`main.tex` line 166). -/
theorem mem_of_isColumnGeneratorMatrix_iff {ρ : Type*} [Fintype ρ]
    {C : TauCeti.LinearCode F ι} {G : Matrix ι ρ F}
    (hG : IsColumnGeneratorMatrix C G) (c : ι → F) :
    c ∈ C ↔ ∃ a : ρ → F, G *ᵥ a = c := by
  have hgen : Gᵀ.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C Gᵀ).mp hG.2
  rw [← hgen, Matrix.mem_generatedBy_iff]
  simp [Matrix.vecMul_transpose]

/-- A code `C : Set α` **contains** a tuple of vectors `s : Fin b → α` if `s j ∈ C` for every
`j : Fin b` (`main.tex` line 167). -/
def CodeContainsVectors {α : Type*} (C : Set α) {b : ℕ} (s : Fin b → α) : Prop :=
  ∀ j : Fin b, s j ∈ C

/-- Explicit quantifier formula for `CodeContainsVectors`. -/
theorem codeContainsVectors_def {α : Type*} (C : Set α) {b : ℕ} (s : Fin b → α) :
    CodeContainsVectors C s = (∀ j : Fin b, s j ∈ C) := (rfl)

/-- Unfolding equivalence for `CodeContainsVectors`. -/
@[simp, grind =]
theorem codeContainsVectors_iff {α : Type*} {C : Set α} {b : ℕ} {s : Fin b → α} :
    CodeContainsVectors C s ↔ ∀ j : Fin b, s j ∈ C :=
  Iff.rfl

end ColumnGeneratorAndContainment

/-! ### Uniform probability distributions for random linear codes and random Reed–Solomon codes -/

section RandomCodeProbabilities

variable (F : Type*) [Field F] [Fintype F]

/-- **Random Linear Code (RLC) probability** (`main.tex` line 180), bridged to
`InformationTheory.rlcProb`. -/
abbrev rlcProb (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) : ℝ :=
  InformationTheory.rlcProb F n k P

/-- Explicit counting-ratio formula for `rlcProb`. -/
theorem rlcProb_def (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) [DecidablePred P] :
    rlcProb F n k P =
      ((Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦ P G.generatedBy).card : ℝ) /
        (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) :=
  InformationTheory.rlcProb_def F n k P

/-- `rlcProb F n k P` is nonnegative. -/
theorem rlcProb_nonneg (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) :
    0 ≤ rlcProb F n k P :=
  InformationTheory.rlcProb_nonneg F n k P

/-- `rlcProb F n k P` is at most `1`. -/
theorem rlcProb_le_one (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) :
    rlcProb F n k P ≤ 1 :=
  InformationTheory.rlcProb_le_one F n k P

/-- Complement law for `rlcProb`: `Pr[¬ P(C)] = 1 - Pr[P(C)]`. -/
theorem rlcProb_not (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) :
    rlcProb F n k (fun C ↦ ¬ P C) = 1 - rlcProb F n k P :=
  InformationTheory.rlcProb_not F n k P

/-- Monotonicity of `rlcProb` with respect to implication `∀ C, P C → Q C`. -/
theorem rlcProb_mono {n k : ℕ} {P Q : TauCeti.LinearCode F (Fin n) → Prop}
    (hPQ : ∀ C, P C → Q C) :
    rlcProb F n k P ≤ rlcProb F n k Q :=
  InformationTheory.rlcProb_mono F hPQ

/-- Union bound for `rlcProb`: `Pr[P(C) ∨ Q(C)] ≤ Pr[P(C)] + Pr[Q(C)]`. -/
theorem rlcProb_or_le (n k : ℕ) (P Q : TauCeti.LinearCode F (Fin n) → Prop) :
    rlcProb F n k (fun C ↦ P C ∨ Q C) ≤ rlcProb F n k P + rlcProb F n k Q :=
  InformationTheory.rlcProb_or_le F n k P Q

/-- Intersection lower bound for `rlcProb`:
`1 - Pr[¬ P(C)] - Pr[¬ Q(C)] ≤ Pr[P(C) ∧ Q(C)]`. -/
theorem one_sub_le_rlcProb_and (n k : ℕ) (P Q : TauCeti.LinearCode F (Fin n) → Prop) :
    1 - rlcProb F n k (fun C ↦ ¬ P C) - rlcProb F n k (fun C ↦ ¬ Q C) ≤
      rlcProb F n k (fun C ↦ P C ∧ Q C) :=
  InformationTheory.one_sub_le_rlcProb_and F n k P Q

/-- **Random Reed–Solomon (RS) code probability** (`main.tex` lines 181–183), bridged to
`InformationTheory.randomRSProb`. -/
abbrev randomRSProb (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) : ℝ :=
  InformationTheory.randomRSProb F n k P

/-- Explicit counting-ratio formula for `randomRSProb`. -/
theorem randomRSProb_def (n k : ℕ)
    (P : TauCeti.LinearCode F (Fin n) → Prop) [DecidablePred P] :
    randomRSProb F n k P =
      ((Finset.univ.filter fun α : Fin n → F ↦ P (TauCeti.reedSolomonCode α k)).card : ℝ) /
        (Fintype.card (Fin n → F) : ℝ) :=
  InformationTheory.randomRSProb_def F n k P

/-- `randomRSProb F n k P` is nonnegative. -/
theorem randomRSProb_nonneg (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) :
    0 ≤ randomRSProb F n k P :=
  InformationTheory.randomRSProb_nonneg F n k P

/-- `randomRSProb F n k P` is at most `1`. -/
theorem randomRSProb_le_one (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) :
    randomRSProb F n k P ≤ 1 :=
  InformationTheory.randomRSProb_le_one F n k P

/-- Complement law for `randomRSProb`: `Pr[¬ P(C)] = 1 - Pr[P(C)]`. -/
theorem randomRSProb_not (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) :
    randomRSProb F n k (fun C ↦ ¬ P C) = 1 - randomRSProb F n k P :=
  InformationTheory.randomRSProb_not F n k P

/-- Monotonicity of `randomRSProb` with respect to implication `∀ C, P C → Q C`. -/
theorem randomRSProb_mono {n k : ℕ} {P Q : TauCeti.LinearCode F (Fin n) → Prop}
    (hPQ : ∀ C, P C → Q C) :
    randomRSProb F n k P ≤ randomRSProb F n k Q :=
  InformationTheory.randomRSProb_mono F hPQ

/-- Union bound for `randomRSProb`: `Pr[P(C) ∨ Q(C)] ≤ Pr[P(C)] + Pr[Q(C)]`. -/
theorem randomRSProb_or_le (n k : ℕ) (P Q : TauCeti.LinearCode F (Fin n) → Prop) :
    randomRSProb F n k (fun C ↦ P C ∨ Q C) ≤ randomRSProb F n k P + randomRSProb F n k Q :=
  InformationTheory.randomRSProb_or_le F n k P Q

end RandomCodeProbabilities

/-! ### Section 2.1: Local coordinate-wise linear (LCL) properties and Theorem 2.1 / 2.2 -/

section LclAndThresholds

/-- A **code property** `P_n` for codes of block length `n` over `F` is a family of codes in
`Fin n → F` (`main.tex` line 186). -/
abbrev CodeProperty (F : Type*) (n : ℕ) : Type _ :=
  Set (Set (Fin n → F))

/-- A code property `P : CodeProperty F n` is **monotone-increasing** if `C ∈ P` and `C ⊆ C'`
imply `C' ∈ P` (`main.tex` lines 189–190). -/
def IsMonotoneIncreasingCodeProperty {F : Type*} {n : ℕ} (P : CodeProperty F n) : Prop :=
  ∀ ⦃C C' : Set (Fin n → F)⦄, C ∈ P → C ⊆ C' → C' ∈ P

/-- Explicit quantifier formula for `IsMonotoneIncreasingCodeProperty`. -/
theorem isMonotoneIncreasingCodeProperty_def {F : Type*} {n : ℕ} (P : CodeProperty F n) :
    IsMonotoneIncreasingCodeProperty P =
      (∀ ⦃C C' : Set (Fin n → F)⦄, C ∈ P → C ⊆ C' → C' ∈ P) := (rfl)

/-- Unfolding equivalence for `IsMonotoneIncreasingCodeProperty`. -/
@[simp, grind =]
theorem isMonotoneIncreasingCodeProperty_iff {F : Type*} {n : ℕ} {P : CodeProperty F n} :
    IsMonotoneIncreasingCodeProperty P ↔
      ∀ ⦃C C' : Set (Fin n → F)⦄, C ∈ P → C ⊆ C' → C' ∈ P :=
  Iff.rfl

/-- Every `b`-LCL code property `InformationTheory.lclCodeProperty ℱ` is monotone-increasing
(`main.tex` lines 188–199). -/
theorem isMonotoneIncreasingCodeProperty_lclCodeProperty {F : Type*} [Semiring F] {n b : ℕ}
    (ℱ : Set (InformationTheory.LocalProfile F (Fin n) b)) :
    IsMonotoneIncreasingCodeProperty (InformationTheory.lclCodeProperty ℱ) :=
  fun _ _ hC hsub ↦ InformationTheory.lclCodeProperty_mono_code hC hsub

/-- The `(L + 1)`-local profile family `ℱ_n` associated with the complement of
`(ρ, ℓ, L)`-list-recoverability at agreement count `m` (`main.tex` lines 205–216). -/
def listRecoveryComplementProfiles (F : Type*) [Semiring F] (n m ℓ L : ℕ) :
    Set (InformationTheory.LocalProfile F (Fin n) (L + 1)) :=
  InformationTheory.listRecoveryLocalProfileFamily F (Fin n) m ℓ L

/-- `listRecoveryComplementProfiles` is `InformationTheory.listRecoveryLocalProfileFamily` on
`Fin n`. -/
theorem listRecoveryComplementProfiles_def (F : Type*) [Semiring F] (n m ℓ L : ℕ) :
    listRecoveryComplementProfiles F n m ℓ L =
      InformationTheory.listRecoveryLocalProfileFamily F (Fin n) m ℓ L := (rfl)

/-- **Proposition 2.2** (`main.tex` lines 201–216; Levi–Mosheiff–Shagrithaya 2024,
Proposition 2.2): when `1 ≤ ℓ ≤ Fintype.card F` and `m = ⌈(1 - ρ) * n⌉₊`, the `(L + 1)`-LCL code
property generated by `listRecoveryComplementProfiles F n m ℓ L` is the exact complement of
`(ρ, ℓ, L)`-list-recoverability. -/
theorem mem_lclCodeProperty_listRecoveryComplementProfiles_iff
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n m ℓ L : ℕ} {ρ : ℝ} {C : Set (Fin n → F)}
    (hℓ1 : 1 ≤ ℓ) (hℓF : ℓ ≤ Fintype.card F) (hm : m = ⌈(1 - ρ) * (n : ℝ)⌉₊) :
    C ∈ InformationTheory.lclCodeProperty (listRecoveryComplementProfiles F n m ℓ L) ↔
      ¬ IsListRecoverable C ρ ℓ L := by
  rw [listRecoveryComplementProfiles_def]
  exact InformationTheory.mem_lclCodeProperty_listRecoveryLocalProfileFamily_iff hℓ1 hℓF
    (by simpa using hm)

/-- **Equation (2)** (`\label{eq:up-bound-fam}`, `main.tex` lines 219–221, direct form in terms of
agreement count `m`):
`|(listRecoveryComplementProfiles F n m ℓ L)| ≤ (n.choose m) ^ (L + 1) * ℓ ^ (n * (L + 1))`. -/
theorem ncard_listRecoveryComplementProfiles_le (F : Type*) [Semiring F] (n m ℓ L : ℕ) :
    (listRecoveryComplementProfiles F n m ℓ L).ncard ≤
      (n.choose m) ^ (L + 1) * ℓ ^ (n * (L + 1)) := by
  simpa [listRecoveryComplementProfiles_def] using
    InformationTheory.ncard_listRecoveryLocalProfileFamily_le F (Fin n) m ℓ L

/-- **Equation (2)** (`\label{eq:up-bound-fam}`, `main.tex` lines 219–221, complementary binomial
form `binom n (n - m)` when `m ≤ n`, corresponding to `binom n (ρ n)` when `m = (1 - ρ) n`):
`|(listRecoveryComplementProfiles F n m ℓ L)| ≤ (n.choose (n - m)) ^ (L + 1) * ℓ ^ ((L + 1) * n)`.
-/
theorem ncard_listRecoveryComplementProfiles_le_choose_sub
    (F : Type*) [Semiring F] {n m : ℕ} (hm : m ≤ n) (ℓ L : ℕ) :
    (listRecoveryComplementProfiles F n m ℓ L).ncard ≤
      (n.choose (n - m)) ^ (L + 1) * ℓ ^ ((L + 1) * n) := by
  rw [Nat.choose_symm hm, mul_comm (L + 1) n]
  exact ncard_listRecoveryComplementProfiles_le F n m ℓ L

/-- **Theorem 2.1 threshold specification** (`\label{thm:LMS-RLC-thresh}`, `main.tex`
lines 225–232; citing Levi, Mosheiff, and Shagrithaya, `arXiv:2406.02238`, Theorem 3.1), bridged
to `InformationTheory.LmsRlcThresholdSpec`. -/
abbrev LmsRlcThresholdSpec (F : Type*) [Field F] [Fintype F] (n b : ℕ)
    (ℱ : Set (InformationTheory.LocalProfile F (Fin n) b)) (R_P : ℝ) : Prop :=
  InformationTheory.LmsRlcThresholdSpec F n b ℱ R_P

/-- Explicit conjunction formula for `LmsRlcThresholdSpec`. -/
theorem lmsRlcThresholdSpec_def (F : Type*) [Field F] [Fintype F] (n b : ℕ)
    (ℱ : Set (InformationTheory.LocalProfile F (Fin n) b)) (R_P : ℝ) :
    LmsRlcThresholdSpec F n b ℱ R_P =
      ((∀ (k : ℕ) (R ε : ℝ), k ≤ n → R = (k : ℝ) / (n : ℝ) → 0 < ε → R_P + ε ≤ R →
        1 - (Fintype.card F : ℝ) ^ (-ε * (n : ℝ) + (b : ℝ) ^ 2) ≤
          rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ InformationTheory.lclCodeProperty ℱ)) ∧
      (∀ (k : ℕ) (R ε : ℝ), k ≤ n → R = (k : ℝ) / (n : ℝ) → 0 < ε → R ≤ R_P - ε →
        rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ InformationTheory.lclCodeProperty ℱ) ≤
          (ℱ.ncard : ℝ) * (Fintype.card F : ℝ) ^ (-ε * (n : ℝ) + (b : ℝ) ^ 2)) ∧
      (∀ (k : ℕ) (R ε : ℝ), k ≤ n → R = (k : ℝ) / (n : ℝ) → 0 < ε → R ≤ R_P - ε →
        (2 : ℝ) ^ ((2 * Real.logb 2 (ℱ.ncard : ℝ)) / (ε * (n : ℝ))) ≤ (Fintype.card F : ℝ) →
        rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ InformationTheory.lclCodeProperty ℱ) ≤
          (Fintype.card F : ℝ) ^ (-(ε * (n : ℝ)) / 2 + (b : ℝ) ^ 2))) :=
  InformationTheory.lmsRlcThresholdSpec_def F n b ℱ R_P

/-- **Theorem 2.1 existential hypothesis** (`\label{thm:LMS-RLC-thresh}`, `main.tex`
lines 225–232; Levi–Mosheiff–Shagrithaya `arXiv:2406.02238`, Theorem 3.1), bridged to
`InformationTheory.LmsRlcThresholdHypothesis`. -/
abbrev LmsRlcThresholdHypothesis (F : Type*) [Field F] [Fintype F] (n b : ℕ)
    (ℱ : Set (InformationTheory.LocalProfile F (Fin n) b)) : Prop :=
  InformationTheory.LmsRlcThresholdHypothesis F n b ℱ

/-- Explicit existential formula for `LmsRlcThresholdHypothesis`. -/
theorem lmsRlcThresholdHypothesis_def (F : Type*) [Field F] [Fintype F] (n b : ℕ)
    (ℱ : Set (InformationTheory.LocalProfile F (Fin n) b)) :
    LmsRlcThresholdHypothesis F n b ℱ = (∃ R_P : ℝ, LmsRlcThresholdSpec F n b ℱ R_P) :=
  InformationTheory.lmsRlcThresholdHypothesis_def F n b ℱ

/-- **Unconditional deduction of Theorem 2.1(3) from Theorem 2.1(2)** (`\label{thm:LMS-RLC-thresh}`,
`main.tex` lines 229–230). -/
theorem lms_rlc_threshold_part3_of_part2
    {F : Type*} [Field F] [Fintype F] {n k b : ℕ}
    {ℱ : Set (InformationTheory.LocalProfile F (Fin n) b)} {ε : ℝ}
    (hn : 0 < n) (hε : 0 < ε)
    (hq : (2 : ℝ) ^ ((2 * Real.logb 2 (ℱ.ncard : ℝ)) / (ε * (n : ℝ))) ≤ (Fintype.card F : ℝ))
    (hpart2 :
      rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ InformationTheory.lclCodeProperty ℱ) ≤
        (ℱ.ncard : ℝ) * (Fintype.card F : ℝ) ^ (-ε * (n : ℝ) + (b : ℝ) ^ 2)) :
    rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ InformationTheory.lclCodeProperty ℱ) ≤
      (Fintype.card F : ℝ) ^ (-(ε * (n : ℝ)) / 2 + (b : ℝ) ^ 2) :=
  InformationTheory.lms_rlc_threshold_part3_of_part2 hn hε hq hpart2

/-- Contrapositive of Theorem 2.1(1) (`main.tex` line 331): if `LmsRlcThresholdSpec F n b ℱ R_P`
holds and `Pr[C ∈ 𝒫(ℱ)] < 1 - q ^ (-ε n + b ^ 2)` for `k ≤ n`, `R = k / n`, and `ε > 0`, then
`R < R_P + ε`. -/
theorem rate_lt_add_of_lmsRlcThresholdSpec
    {F : Type*} [Field F] [Fintype F] {n k b : ℕ}
    {ℱ : Set (InformationTheory.LocalProfile F (Fin n) b)} {R_P R ε : ℝ}
    (hspec : LmsRlcThresholdSpec F n b ℱ R_P)
    (hk : k ≤ n) (hR : R = (k : ℝ) / (n : ℝ)) (hε : 0 < ε)
    (hprob :
      rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ InformationTheory.lclCodeProperty ℱ) <
        1 - (Fintype.card F : ℝ) ^ (-ε * (n : ℝ) + (b : ℝ) ^ 2)) :
    R < R_P + ε :=
  InformationTheory.rate_lt_add_of_lmsRlcThresholdSpec hspec hk hR hε hprob

/-- **Theorem 2.2 hypothesis** (`\label{thm:lms-red}`, Equation (3)
`\label{eq:MainReductionRLCtoRS}`, `main.tex` lines 235–244; citing Levi, Mosheiff, and
Shagrithaya, `arXiv:2406.02238`, Theorem 3.10 part 1), bridged to
`InformationTheory.LmsRsReductionHypothesis`. -/
abbrev LmsRsReductionHypothesis (F : Type*) [Field F] [Fintype F] (n b : ℕ)
    (ℱ : Set (InformationTheory.LocalProfile F (Fin n) b)) (R_P : ℝ) : Prop :=
  InformationTheory.LmsRsReductionHypothesis F n b ℱ R_P

/-- Explicit quantifier formula for `LmsRsReductionHypothesis`. -/
theorem lmsRsReductionHypothesis_def (F : Type*) [Field F] [Fintype F] (n b : ℕ)
    (ℱ : Set (InformationTheory.LocalProfile F (Fin n) b)) (R_P : ℝ) :
    LmsRsReductionHypothesis F n b ℱ R_P =
      (∀ (k' : ℕ) (R' ε' : ℝ),
        0 < R' → R' < 1 → 0 < ε' →
        R' * (n : ℝ) * (b : ℝ) < (Fintype.card F : ℝ) →
        2 * (b : ℝ) * ((b : ℝ) + 1) ≤ ε' * (n : ℝ) →
        R' ≤ R_P - ε' →
        (k' : ℝ) ≤ R' * (n : ℝ) →
        randomRSProb F n k'
          (fun C ↦ (C : Set (Fin n → F)) ∈ InformationTheory.lclCodeProperty ℱ) ≤
          ((2 : ℝ) ^ b - 1) *
            (((4 * (b : ℝ)) ^ (4 * b) * R' * (n : ℝ)) / (ε' * (Fintype.card F : ℝ))) ^
              ((ε' * (n : ℝ)) / (2 * (b : ℝ))) *
            (ℱ.ncard : ℝ)) :=
  InformationTheory.lmsRsReductionHypothesis_def F n b ℱ R_P

end LclAndThresholds

end Papers.arxiv_2502_13877
