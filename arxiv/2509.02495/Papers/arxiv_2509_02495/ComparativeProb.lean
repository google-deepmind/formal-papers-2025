module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Mierzewski, "Probabilistically
   stable revision and comparative probability: a representation theorem and applications",
   arXiv:2509.02495 (v1), https://arxiv.org/abs/2509.02495. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Papers.arxiv_2509_02495.Defs

/-!
# Balanced Event Sequences and Joint Weak Comparative Probability Representation

This module formalizes Section 3.6 balanced event sequences and Section 4.1 joint weak and regular
comparative probability representations from Krzysztof Mierzewski, *Probabilistically stable
revision and comparative probability: a representation theorem and applications*
(`arXiv:2509.02495v1`).

## Main declarations

- `occCount`, `SeqDomLe`, `SeqDomLt`, `SeqDomStrict`, `IsBalancedSeq`,
  `sum_eventProb_eq_sum_occCount_mul`: occurrence counts, sequence dominance, balanced sequences,
  and double-sum interchange for `eventProb`.
- `PartiallyRepresents`, `AlmostRepresents`, `JointlyWeaklyRepresents`, `PartiallyRepresentable`,
  `AlmostRepresentable`, `JointlyWeaklyRepresentable`, `JointlyRegularlyRepresentable`:
  comparative probability representations and representability predicates.
- `motzkin_transposition_rat`, `motzkin_transposition`, `xor_motzkin_transposition`: Motzkin's
  transposition theorem over `ℚ` and `ℝ`.
- `SatisfiesGS`, `SatisfiesSPlusDom`, `SatisfiesSPlus`,
  `jointlyWeaklyRepresentable_iff_satisfiesGS`, `jointlyWeaklyRepresentable_iff_satisfiesSPlusDom`,
  `jointlyWeaklyRepresentable_iff_satisfiesSPlus`: `(GS)` and `(S+)` representation theorems.
- `AtomPos`, `NotLtOfGe`, `CompA1`, `SatisfiesJointScott`,
  `satisfiesSPlusDom_of_satisfiesJointScott`,
  `jointlyRegularlyRepresentable_of_satisfiesJointScott`: sufficient conditions for joint regular
  representability.

## Source correspondence

Source file: `main.tex` (`arXiv:2509.02495v1`):

- Section 3.6 (`main.tex:709-726`): `occCount`, `SeqDomLe`, `SeqDomLt`, `SeqDomStrict`,
  `IsBalancedSeq`, `sum_eventProb_eq_sum_occCount_mul`, `sum_eventProb_le_of_seqDomLe`,
  `sum_eventProb_lt_of_seqDomStrict`, `sum_eventProb_eq_of_isBalancedSeq`.
- Section 4.1 (`main.tex:756-790`): `PartiallyRepresents`, `AlmostRepresents`,
  `JointlyWeaklyRepresents`, `PartiallyRepresentable`, `AlmostRepresentable`,
  `JointlyWeaklyRepresentable`, `JointlyRegularlyRepresentable`, `motzkin_transposition_rat`,
  `motzkin_transposition`, `xor_motzkin_transposition`.
- Section 4.1 (`main.tex:794-947`), Theorem 4.2 and Propositions 20--21:
  `SatisfiesGS`, `jointlyWeaklyRepresentable_iff_satisfiesGS`, `SatisfiesSPlusDom`,
  `SatisfiesSPlus`, `jointlyWeaklyRepresentable_iff_satisfiesSPlusDom`,
  `jointlyWeaklyRepresentable_iff_satisfiesSPlus`, `AtomPos`, `NotLtOfGe`, `CompA1`,
  `SatisfiesJointScott`, `satisfiesSPlusDom_of_satisfiesJointScott`,
  `jointlyRegularlyRepresentable_of_atomPos_satisfiesSPlusDom`,
  `jointlyRegularlyRepresentable_of_atomPos_satisfiesSPlus`,
  `jointlyRegularlyRepresentable_of_satisfiesJointScott`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02495

open ProbabilityTheory
open scoped BigOperators Matrix

variable {Ω : Type*}

/-! ### Occurrence Counts, Sequence Dominance, and Balanced Sequences -/

/-- The occurrence count $\eta_A(\omega) = |\{i < n \mid \omega \in A_i\}|$ of a state
$\omega \in \Omega$ in an event sequence $A : \mathrm{Fin}\,n \to \mathrm{Set}\,\Omega$. -/
noncomputable def occCount {n : ℕ} (A : Fin n → Set Ω) (ω : Ω) : ℕ := by
  classical exact ∑ i : Fin n, if ω ∈ A i then 1 else 0

lemma occCount_def {n : ℕ} (A : Fin n → Set Ω) (ω : Ω) [∀ i, Decidable (ω ∈ A i)] :
    occCount A ω = ∑ i : Fin n, if ω ∈ A i then 1 else 0 := by
  unfold occCount
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl

lemma occCount_lastCases {m : ℕ} (X : Set Ω) (A : Fin m → Set Ω) (ω : Ω) [Decidable (ω ∈ X)] :
    occCount (Fin.lastCases X A) ω = occCount A ω + (if ω ∈ X then 1 else 0) := by
  classical
  rw [occCount_def, Fin.sum_univ_castSucc, occCount_def]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last]

/-- Sequence dominance $A \le_0 B$: every state $\omega \in \Omega$ occurs at least as many times
in $B$ as in $A$. -/
@[expose]
def SeqDomLe {n : ℕ} (A B : Fin n → Set Ω) : Prop := ∀ ω : Ω, occCount A ω ≤ occCount B ω
lemma seqDomLe_iff {n : ℕ} {A B : Fin n → Set Ω} :
    SeqDomLe A B ↔ ∀ ω : Ω, occCount A ω ≤ occCount B ω := Iff.rfl
lemma SeqDomLe.refl {n : ℕ} (A : Fin n → Set Ω) : SeqDomLe A A := fun _ ↦ le_rfl
lemma SeqDomLe.trans {n : ℕ} {A B C : Fin n → Set Ω} (hAB : SeqDomLe A B) (hBC : SeqDomLe B C) :
    SeqDomLe A C := fun ω ↦ (hAB ω).trans (hBC ω)

/-- Strict vector sequence dominance: $A \le_0 B$ and at least one state $\omega \in \Omega$
occurs strictly more times in $B$ than in $A$. -/
@[expose]
def SeqDomLt {n : ℕ} (A B : Fin n → Set Ω) : Prop :=
  SeqDomLe A B ∧ ∃ ω : Ω, occCount A ω < occCount B ω
lemma seqDomLt_iff {n : ℕ} {A B : Fin n → Set Ω} :
    SeqDomLt A B ↔ SeqDomLe A B ∧ ∃ ω : Ω, occCount A ω < occCount B ω := Iff.rfl

/-- Strict vector sequence dominance `SeqDomLt A B` holds if and only if `SeqDomLe A B` and
`¬ SeqDomLe B A`. -/
lemma seqDomLt_iff_seqDomLe_and_not_seqDomLe {n : ℕ} {A B : Fin n → Set Ω} :
    SeqDomLt A B ↔ SeqDomLe A B ∧ ¬ SeqDomLe B A := by
  simp only [seqDomLt_iff, seqDomLe_iff, not_forall, not_le]

/-- Pointwise strict sequence dominance $A <_0 B$: every state $\omega \in \Omega$ occurs strictly
more times in $B$ than in $A$. -/
@[expose]
def SeqDomStrict {n : ℕ} (A B : Fin n → Set Ω) : Prop := ∀ ω : Ω, occCount A ω < occCount B ω
lemma seqDomStrict_iff {n : ℕ} {A B : Fin n → Set Ω} :
    SeqDomStrict A B ↔ ∀ ω : Ω, occCount A ω < occCount B ω := Iff.rfl
lemma SeqDomStrict.seqDomLe {n : ℕ} {A B : Fin n → Set Ω} (h : SeqDomStrict A B) :
    SeqDomLe A B := fun ω ↦ (h ω).le

/-- Balanced event sequences $A \equiv_0 B$: every state $\omega \in \Omega$ occurs the same
number of times in $A$ and in $B$. -/
@[expose]
def IsBalancedSeq {n : ℕ} (A B : Fin n → Set Ω) : Prop := ∀ ω : Ω, occCount A ω = occCount B ω
lemma isBalancedSeq_iff {n : ℕ} {A B : Fin n → Set Ω} :
    IsBalancedSeq A B ↔ ∀ ω : Ω, occCount A ω = occCount B ω := Iff.rfl

/-- Two sequences are balanced if and only if each dominates the other under `SeqDomLe`. -/
lemma isBalancedSeq_iff_seqDomLe_and_seqDomLe {n : ℕ} {A B : Fin n → Set Ω} :
    IsBalancedSeq A B ↔ SeqDomLe A B ∧ SeqDomLe B A :=
  ⟨fun h ↦ ⟨fun ω ↦ (h ω).le, fun ω ↦ (h ω).symm.le⟩,
    fun ⟨hAB, hBA⟩ ω ↦ le_antisymm (hAB ω) (hBA ω)⟩

lemma IsBalancedSeq.refl {n : ℕ} (A : Fin n → Set Ω) : IsBalancedSeq A A := fun _ ↦ rfl
lemma IsBalancedSeq.symm {n : ℕ} {A B : Fin n → Set Ω} (h : IsBalancedSeq A B) :
    IsBalancedSeq B A := fun ω ↦ (h ω).symm
lemma IsBalancedSeq.trans {n : ℕ} {A B C : Fin n → Set Ω}
    (hAB : IsBalancedSeq A B) (hBC : IsBalancedSeq B C) : IsBalancedSeq A C :=
  fun ω ↦ (hAB ω).trans (hBC ω)
lemma IsBalancedSeq.seqDomLe {n : ℕ} {A B : Fin n → Set Ω} (h : IsBalancedSeq A B) :
    SeqDomLe A B := fun ω ↦ (h ω).le

/-- Double-sum interchange: the sum of event probabilities over a finite sequence of events equals
the statewise sum of occurrence counts weighted by $\mu(\omega)$. -/
lemma sum_eventProb_eq_sum_occCount_mul [Fintype Ω] {n : ℕ} (μ : Ω → ℝ) (A : Fin n → Set Ω) :
    (∑ i : Fin n, eventProb μ (A i)) = ∑ ω : Ω, (occCount A ω : ℝ) * μ ω := by
  classical
  simp only [eventProb_def, occCount_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Under pointwise nonnegativity of $\mu$, `SeqDomLe A B` implies that the sum of event
probabilities along $A$ is at most the sum along $B$. -/
lemma sum_eventProb_le_of_seqDomLe [Fintype Ω] {n : ℕ} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {A B : Fin n → Set Ω} (hAB : SeqDomLe A B) :
    (∑ i : Fin n, eventProb μ (A i)) ≤ ∑ i : Fin n, eventProb μ (B i) := by
  rw [sum_eventProb_eq_sum_occCount_mul, sum_eventProb_eq_sum_occCount_mul]
  exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hAB ω)) (hμ ω)

/-- Under any probability distribution $\mu$, pointwise strict sequence dominance `SeqDomStrict A B`
implies strict inequality between the sums of event probabilities. -/
lemma sum_eventProb_lt_of_seqDomStrict [Fintype Ω] {n : ℕ} {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {A B : Fin n → Set Ω} (hAB : SeqDomStrict A B) :
    (∑ i : Fin n, eventProb μ (A i)) < ∑ i : Fin n, eventProb μ (B i) := by
  rw [sum_eventProb_eq_sum_occCount_mul, sum_eventProb_eq_sum_occCount_mul]
  obtain ⟨ω₀, hω₀⟩ := hμ.exists_pos
  refine Finset.sum_lt_sum (fun ω _ ↦ ?_) ⟨ω₀, Finset.mem_univ ω₀, ?_⟩
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hAB ω).le) (hμ.nonneg ω)
  · exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (hAB ω₀)) hω₀

/-- For balanced sequences $A \equiv_0 B$, the sum of event probabilities along $A$ equals the sum
along $B$ for any weight function $\mu$. -/
lemma sum_eventProb_eq_of_isBalancedSeq [Fintype Ω] {n : ℕ} (μ : Ω → ℝ)
    {A B : Fin n → Set Ω} (hAB : IsBalancedSeq A B) :
    (∑ i : Fin n, eventProb μ (A i)) = ∑ i : Fin n, eventProb μ (B i) := by
  rw [sum_eventProb_eq_sum_occCount_mul, sum_eventProb_eq_sum_occCount_mul]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [hAB ω]

/-! ### Comparative Probability Representations and Motzkin's Transposition Theorem -/

/-- A weight function $\mu : \Omega \to \mathbb{R}$ partially represents $<$ if $A < B$ implies
$\mu(A) < \mu(B)$. -/
@[expose]
def PartiallyRepresents [Fintype Ω] (μ : Ω → ℝ) (ltRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ A B : Set Ω, ltRel A B → eventProb μ A < eventProb μ B
lemma partiallyRepresents_iff [Fintype Ω] {μ : Ω → ℝ} {ltRel : Set Ω → Set Ω → Prop} :
    PartiallyRepresents μ ltRel ↔ ∀ A B : Set Ω, ltRel A B → eventProb μ A < eventProb μ B :=
  Iff.rfl

/-- A weight function $\mu : \Omega \to \mathbb{R}$ almost represents $\leqslant$ if $A \leqslant B$
implies $\mu(A) \le \mu(B)$. -/
@[expose]
def AlmostRepresents [Fintype Ω] (μ : Ω → ℝ) (leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ A B : Set Ω, leRel A B → eventProb μ A ≤ eventProb μ B
lemma almostRepresents_iff [Fintype Ω] {μ : Ω → ℝ} {leRel : Set Ω → Set Ω → Prop} :
    AlmostRepresents μ leRel ↔ ∀ A B : Set Ω, leRel A B → eventProb μ A ≤ eventProb μ B :=
  Iff.rfl

/-- A weight function $\mu : \Omega \to \mathbb{R}$ jointly weakly represents $(<, \leqslant)$ if
it partially represents $<$ and almost represents $\leqslant$. -/
@[expose]
def JointlyWeaklyRepresents [Fintype Ω] (μ : Ω → ℝ) (ltRel leRel : Set Ω → Set Ω → Prop) : Prop :=
  PartiallyRepresents μ ltRel ∧ AlmostRepresents μ leRel
lemma jointlyWeaklyRepresents_iff [Fintype Ω] {μ : Ω → ℝ} {ltRel leRel : Set Ω → Set Ω → Prop} :
    JointlyWeaklyRepresents μ ltRel leRel ↔
      PartiallyRepresents μ ltRel ∧ AlmostRepresents μ leRel := Iff.rfl

/-- A binary relation $<$ on $\mathcal{P}(\Omega)$ is partially representable if some probability
distribution $\mu$ on $\Omega$ partially represents $<$. -/
@[expose]
def PartiallyRepresentable [Fintype Ω] (ltRel : Set Ω → Set Ω → Prop) : Prop :=
  ∃ μ : Ω → ℝ, IsProbDist μ ∧ PartiallyRepresents μ ltRel
lemma partiallyRepresentable_iff [Fintype Ω] {ltRel : Set Ω → Set Ω → Prop} :
    PartiallyRepresentable ltRel ↔ ∃ μ : Ω → ℝ, IsProbDist μ ∧ PartiallyRepresents μ ltRel :=
  Iff.rfl

/-- A binary relation $\leqslant$ on $\mathcal{P}(\Omega)$ is almost representable if some
probability distribution $\mu$ on $\Omega$ almost represents $\leqslant$. -/
@[expose]
def AlmostRepresentable [Fintype Ω] (leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∃ μ : Ω → ℝ, IsProbDist μ ∧ AlmostRepresents μ leRel
lemma almostRepresentable_iff [Fintype Ω] {leRel : Set Ω → Set Ω → Prop} :
    AlmostRepresentable leRel ↔ ∃ μ : Ω → ℝ, IsProbDist μ ∧ AlmostRepresents μ leRel := Iff.rfl

/-- A pair $(<, \leqslant)$ on $\mathcal{P}(\Omega)$ is jointly weakly representable if some
probability distribution $\mu$ on $\Omega$ jointly weakly represents $(<, \leqslant)$. -/
@[expose]
def JointlyWeaklyRepresentable [Fintype Ω] (ltRel leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∃ μ : Ω → ℝ, IsProbDist μ ∧ JointlyWeaklyRepresents μ ltRel leRel
lemma jointlyWeaklyRepresentable_iff [Fintype Ω] {ltRel leRel : Set Ω → Set Ω → Prop} :
    JointlyWeaklyRepresentable ltRel leRel ↔
      ∃ μ : Ω → ℝ, IsProbDist μ ∧ JointlyWeaklyRepresents μ ltRel leRel := Iff.rfl

/-- A pair $(<, \leqslant)$ on $\mathcal{P}(\Omega)$ is jointly regularly representable if some
regular probability distribution $\mu$ on $\Omega$ jointly weakly represents $(<, \leqslant)$. -/
@[expose]
def JointlyRegularlyRepresentable [Fintype Ω] (ltRel leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∃ μ : Ω → ℝ, IsRegularProbDist μ ∧ JointlyWeaklyRepresents μ ltRel leRel
lemma jointlyRegularlyRepresentable_iff [Fintype Ω] {ltRel leRel : Set Ω → Set Ω → Prop} :
    JointlyRegularlyRepresentable ltRel leRel ↔
      ∃ μ : Ω → ℝ, IsRegularProbDist μ ∧ JointlyWeaklyRepresents μ ltRel leRel := Iff.rfl
lemma JointlyRegularlyRepresentable.jointlyWeaklyRepresentable [Fintype Ω]
    {ltRel leRel : Set Ω → Set Ω → Prop} (h : JointlyRegularlyRepresentable ltRel leRel) :
    JointlyWeaklyRepresentable ltRel leRel :=
  let ⟨μ, hμ, hrep⟩ := h; ⟨μ, hμ.isProbDist, hrep⟩

/-- **Motzkin's Transposition Theorem (rational primal form).** For rational matrices
$M_1 \in \mathbb{Q}^{k \times n}$ and $M_2 \in \mathbb{Q}^{p \times n}$, there exists
$\mu \in \mathbb{Q}^n$ satisfying $M_1 \mu \ge 0$ and $M_2 \mu > 0$ if and only if there do not
exist nonnegative $\alpha \in \mathbb{Q}^k$ and $\beta \in \mathbb{Q}^p$ with some $\beta_i > 0$
such that $M_1^T \alpha + M_2^T \beta = 0$. -/
theorem motzkin_transposition_rat {k p n : Type*} [Fintype k] [Fintype p] [Fintype n]
    (M₁ : Matrix k n ℚ) (M₂ : Matrix p n ℚ) :
    (∃ μ : n → ℚ, 0 ≤ M₁ *ᵥ μ ∧ ∀ i : p, 0 < (M₂ *ᵥ μ) i) ↔
      ¬ ∃ (α : k → ℚ) (β : p → ℚ),
        0 ≤ α ∧ 0 ≤ β ∧ (∃ i : p, 0 < β i) ∧ M₁ᵀ *ᵥ α + M₂ᵀ *ᵥ β = 0 := by
  let D : Matrix (k ⊕ p) n ℚ :=
    Matrix.of fun r j ↦ Sum.elim (fun i ↦ -M₁ i j) (fun i ↦ -M₂ i j) r
  let d : k ⊕ p → ℚ := Sum.elim 0 (fun _ ↦ -1)
  have hprimal : (∃ μ : n → ℚ, 0 ≤ M₁ *ᵥ μ ∧ ∀ i : p, 0 < (M₂ *ᵥ μ) i) ↔
      (∃ x : n → ℚ, D *ᵥ x ≤ d) := by
    constructor
    · rintro ⟨μ, hM₁, hM₂⟩
      have ⟨m, hm_pos, hm_le⟩ : ∃ m : ℚ, 0 < m ∧ ∀ i : p, m ≤ (M₂ *ᵥ μ) i := by
        by_cases hp : Nonempty p
        · classical
          let S : Finset ℚ := Finset.univ.image fun i : p ↦ (M₂ *ᵥ μ) i
          have hS : S.Nonempty := Finset.univ_nonempty.image _
          refine ⟨S.min' hS, ?_, fun i ↦
            S.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (S.min'_mem hS)
          rw [← hi]; exact hM₂ i
        · exact ⟨1, zero_lt_one, fun i ↦ (not_nonempty_iff.mp hp).elim i⟩
      refine ⟨m⁻¹ • μ, Sum.forall.mpr ⟨fun j ↦ ?_, fun i ↦ ?_⟩⟩
      · have hj : (D *ᵥ (m⁻¹ • μ)) (Sum.inl j) = -(m⁻¹ * (M₁ *ᵥ μ) j) := by
          simp [D, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
        rw [hj]; simp [d, mul_nonneg (inv_nonneg.mpr hm_pos.le) (hM₁ j)]
      · have hi : (D *ᵥ (m⁻¹ • μ)) (Sum.inr i) = -(m⁻¹ * (M₂ *ᵥ μ) i) := by
          simp [D, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
        rw [hi]; simp only [d, Sum.elim_inr, neg_le_neg_iff]
        calc (1 : ℚ) = m⁻¹ * m := (inv_mul_cancel₀ hm_pos.ne').symm
          _ ≤ m⁻¹ * (M₂ *ᵥ μ) i := mul_le_mul_of_nonneg_left (hm_le i) (inv_nonneg.mpr hm_pos.le)
    · rintro ⟨x, hx⟩
      refine ⟨x, fun j ↦ ?_, fun i ↦ ?_⟩
      · have hj := hx (Sum.inl j)
        have heq : (D *ᵥ x) (Sum.inl j) = -((M₁ *ᵥ x) j) := by simp [D, Matrix.mulVec, dotProduct]
        rw [heq] at hj; simp only [d, Sum.elim_inl, Pi.zero_apply] at hj ⊢; linarith
      · have hi := hx (Sum.inr i)
        have heq : (D *ᵥ x) (Sum.inr i) = -((M₂ *ᵥ x) i) := by simp [D, Matrix.mulVec, dotProduct]
        rw [heq] at hi; simp only [d, Sum.elim_inr] at hi; linarith
  have hdual : (∃ w : k ⊕ p → ℚ, 0 ≤ w ∧ Dᵀ *ᵥ w = 0 ∧ w ⬝ᵥ d < 0) ↔
      ∃ (α : k → ℚ) (β : p → ℚ),
        0 ≤ α ∧ 0 ≤ β ∧ (∃ i : p, 0 < β i) ∧ M₁ᵀ *ᵥ α + M₂ᵀ *ᵥ β = 0 := by
    have hD_eq (α : k → ℚ) (β : p → ℚ) (j : n) :
        (Dᵀ *ᵥ Sum.elim α β) j = -((M₁ᵀ *ᵥ α + M₂ᵀ *ᵥ β) j) := by
      simp [D, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_comm]
    constructor
    · rintro ⟨w, hw, hDw, hwd⟩
      let α : k → ℚ := fun j ↦ w (Sum.inl j)
      let β : p → ℚ := fun i ↦ w (Sum.inr i)
      have hw_eq : w = Sum.elim α β := by ext (j | i) <;> rfl
      have hdot : w ⬝ᵥ d = -(∑ i : p, β i) := by simp [d, β, dotProduct, Fintype.sum_sum_type]
      have hex_β : ∃ i : p, 0 < β i := by
        by_contra! hle
        linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦
          le_antisymm (hle i) (hw (Sum.inr i))]
      refine ⟨α, β, fun j ↦ hw (Sum.inl j), fun i ↦ hw (Sum.inr i), hex_β, ?_⟩
      ext j; have hj := congrFun hDw j
      rw [hw_eq, hD_eq] at hj; simp only [Pi.zero_apply] at hj ⊢; linarith
    · rintro ⟨α, β, hα, hβ, ⟨i₀, hi₀⟩, hM⟩
      refine ⟨Sum.elim α β, Sum.forall.mpr ⟨hα, hβ⟩, by ext j; rw [hD_eq, hM]; simp, ?_⟩
      have hdot : Sum.elim α β ⬝ᵥ d = -(∑ i : p, β i) := by
        simp [d, dotProduct, Fintype.sum_sum_type]
      linarith [Finset.single_le_sum (fun i _ ↦ hβ i) (Finset.mem_univ i₀)]
  rw [hprimal, D.exists_mulVec_le_iff_not_exists_dual d, hdual]

/-- **Motzkin's Transposition Theorem.** For rational matrices $M_1 \in \mathbb{Q}^{k \times n}$
and $M_2 \in \mathbb{Q}^{p \times n}$, there exists $\mu \in \mathbb{R}^n$ satisfying
$M_1 \mu \ge 0$ and $M_2 \mu > 0$ if and only if there do not exist nonnegative rational vectors
$\alpha \in \mathbb{Q}^k$ and $\beta \in \mathbb{Q}^p$ with some $\beta_i > 0$ such that
$M_1^T \alpha + M_2^T \beta = 0$. -/
theorem motzkin_transposition {k p n : Type*} [Fintype k] [Fintype p] [Fintype n]
    (M₁ : Matrix k n ℚ) (M₂ : Matrix p n ℚ) :
    (∃ μ : n → ℝ, 0 ≤ M₁.map (Rat.cast : ℚ → ℝ) *ᵥ μ ∧
      ∀ i : p, 0 < (M₂.map (Rat.cast : ℚ → ℝ) *ᵥ μ) i) ↔
      ¬ ∃ (α : k → ℚ) (β : p → ℚ),
        0 ≤ α ∧ 0 ≤ β ∧ (∃ i : p, 0 < β i) ∧ M₁ᵀ *ᵥ α + M₂ᵀ *ᵥ β = 0 := by
  rw [← motzkin_transposition_rat M₁ M₂]
  constructor
  · rintro ⟨μ, hM₁, hM₂⟩
    by_contra hno
    obtain ⟨α, β, hα, hβ, ⟨i₀, hi₀⟩, hM⟩ :=
      not_not.mp ((motzkin_transposition_rat M₁ M₂).not.mp hno)
    let M₁R := M₁.map (Rat.cast : ℚ → ℝ); let M₂R := M₂.map (Rat.cast : ℚ → ℝ)
    let αR : k → ℝ := fun r ↦ (α r : ℝ); let βR : p → ℝ := fun i ↦ (β i : ℝ)
    have h1 : 0 ≤ αR ⬝ᵥ (M₁R *ᵥ μ) :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (Rat.cast_nonneg.mpr (hα r)) (hM₁ r)
    have h2 : 0 < βR ⬝ᵥ (M₂R *ᵥ μ) :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (Rat.cast_nonneg.mpr (hβ i)) (hM₂ i).le)
        ⟨i₀, Finset.mem_univ i₀, mul_pos (Rat.cast_pos.mpr hi₀) (hM₂ i₀)⟩
    have h3 : αR ⬝ᵥ (M₁R *ᵥ μ) + βR ⬝ᵥ (M₂R *ᵥ μ) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← Matrix.mulVec_transpose, ← add_dotProduct]
      have hzero : M₁Rᵀ *ᵥ αR + M₂Rᵀ *ᵥ βR = 0 := by
        ext j; simpa [M₁R, M₂R, αR, βR, Matrix.mulVec, dotProduct] using
          congrArg (Rat.cast : ℚ → ℝ) (congrFun hM j)
      rw [hzero, zero_dotProduct]
    linarith
  · rintro ⟨μ, hM₁, hM₂⟩
    refine ⟨fun j ↦ (μ j : ℝ), fun r ↦ ?_, fun i ↦ ?_⟩
    · have hr : (M₁.map (Rat.cast : ℚ → ℝ) *ᵥ fun j ↦ (μ j : ℝ)) r = ((M₁ *ᵥ μ) r : ℝ) := by
        simp [Matrix.mulVec, dotProduct]
      exact hr ▸ Rat.cast_nonneg.mpr (hM₁ r)
    · have hi : (M₂.map (Rat.cast : ℚ → ℝ) *ᵥ fun j ↦ (μ j : ℝ)) i = ((M₂ *ᵥ μ) i : ℝ) := by
        simp [Matrix.mulVec, dotProduct]
      exact hi ▸ Rat.cast_pos.mpr (hM₂ i)

/-- **Motzkin's Transposition Theorem (exclusive-or form).** For rational matrices
$M_1 \in \mathbb{Q}^{k \times n}$ and $M_2 \in \mathbb{Q}^{p \times n}$, either there exists
$\mu \in \mathbb{R}^n$ with $M_1 \mu \ge 0$ and $M_2 \mu > 0$, or there exist nonnegative
$\alpha \in \mathbb{Q}^k$ and $\beta \in \mathbb{Q}^p$ with some $\beta_i > 0$ and
$M_1^T \alpha + M_2^T \beta = 0$, and never both. -/
theorem xor_motzkin_transposition {k p n : Type*} [Fintype k] [Fintype p] [Fintype n]
    (M₁ : Matrix k n ℚ) (M₂ : Matrix p n ℚ) :
    Xor (∃ μ : n → ℝ, 0 ≤ M₁.map (Rat.cast : ℚ → ℝ) *ᵥ μ ∧
          ∀ i : p, 0 < (M₂.map (Rat.cast : ℚ → ℝ) *ᵥ μ) i)
        (∃ (α : k → ℚ) (β : p → ℚ),
          0 ≤ α ∧ 0 ≤ β ∧ (∃ i : p, 0 < β i) ∧ M₁ᵀ *ᵥ α + M₂ᵀ *ᵥ β = 0) :=
  xor_iff_iff_not.mpr (motzkin_transposition M₁ M₂)

/-! ### General Cancellation `(GS)` and Joint Weak Representability -/

private lemma exists_nat_mul_eq_of_nonneg {I : Type*} [Finite I] (u : I → ℚ) (hu : 0 ≤ u) :
    ∃ (d : ℕ) (c : I → ℕ), 0 < d ∧ ∀ i : I, (d : ℚ) * u i = (c i : ℚ) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let d : ℕ := ∏ i : I, (u i).den
  refine ⟨d, fun i ↦ (u i).num.toNat * (d / (u i).den), Finset.prod_pos fun i _ ↦ (u i).den_pos,
    fun i ↦ ?_⟩
  have hmul : (u i).den * (d / (u i).den) = d :=
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have htoNat : ((u i).num.toNat : ℚ) = ((u i).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hu i))
  have hrat : ((u i).num : ℚ) = u i * ((u i).den : ℚ) := by rw [Rat.mul_den_eq_num]
  calc (d : ℚ) * u i = (((u i).den * (d / (u i).den) : ℕ) : ℚ) * u i := by rw [hmul]
    _ = (u i * ((u i).den : ℚ)) * ((d / (u i).den : ℕ) : ℚ) := by push_cast; ring
    _ = (((u i).num.toNat * (d / (u i).den) : ℕ) : ℚ) := by simp [← hrat, htoNat]

private lemma occCount_lastCases_sum_flatMap {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X : Set Ω) (w₁ : ι₁ → ℕ) (w₂ : ι₂ → ℕ)
    (f₁ : ι₁ → Set Ω × Set Ω) (f₂ : ι₂ → Set Ω × Set Ω)
    (proj : Set Ω × Set Ω → Set Ω) (ω : Ω) [Decidable (ω ∈ X)]
    [∀ x, Decidable (ω ∈ proj (f₁ x))] [∀ y, Decidable (ω ∈ proj (f₂ y))] :
    let L := (Finset.univ : Finset (ι₁ ⊕ ι₂)).toList.flatMap fun z ↦
      List.replicate (Sum.elim w₁ w₂ z) (Sum.elim f₁ f₂ z)
    occCount (Fin.lastCases X fun i : Fin L.length ↦ proj (L.get i)) ω =
      (∑ x : ι₁, w₁ x * if ω ∈ proj (f₁ x) then 1 else 0) +
        (∑ y : ι₂, w₂ y * if ω ∈ proj (f₂ y) then 1 else 0) +
        if ω ∈ X then 1 else 0 := by
  classical
  intro L
  let g (p : Set Ω × Set Ω) : ℕ := if ω ∈ proj p then 1 else 0
  have hget : (List.ofFn fun i : Fin L.length ↦ if ω ∈ proj (L.get i) then 1 else 0) =
      L.map g := List.ext_getElem (by simp [g]) (by simp [g])
  have hflat : ∀ l : List (ι₁ ⊕ ι₂),
      ((l.flatMap fun z ↦ List.replicate (Sum.elim w₁ w₂ z) (Sum.elim f₁ f₂ z)).map g).sum =
        (l.map fun z ↦ Sum.elim w₁ w₂ z * g (Sum.elim f₁ f₂ z)).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons z zs ih =>
      simp [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
        List.sum_replicate, ih]
  rw [occCount_lastCases, occCount_def, ← List.sum_ofFn, hget, hflat,
    Finset.sum_map_toList Finset.univ _, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (by split_ifs <;> rfl)
  · exact Finset.sum_congr rfl fun x _ ↦ by simp only [Sum.elim_inl, g]; split_ifs <;> rfl
  · exact Finset.sum_congr rfl fun y _ ↦ by simp only [Sum.elim_inr, g]; split_ifs <;> rfl

/-- The general cancellation condition `(GS)`: for any sequences $A, B : \mathrm{Fin}\,(m + 1) \to
\mathrm{Set}\,\Omega$ with $A \le_0 B$ such that $B_i \leqslant A_i$ or $B_i < A_i$ for all
$i < m$, we have $\neg (B_m < A_m)$. -/
def SatisfiesGS (ltRel leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω), SeqDomLe A B →
    (∀ i : Fin (m + 1), i < Fin.last m → leRel (B i) (A i) ∨ ltRel (B i) (A i)) →
      ¬ ltRel (B (Fin.last m)) (A (Fin.last m))
lemma satisfiesGS_iff {ltRel leRel : Set Ω → Set Ω → Prop} :
    SatisfiesGS ltRel leRel ↔
      ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω), SeqDomLe A B →
        (∀ i : Fin (m + 1), i < Fin.last m → leRel (B i) (A i) ∨ ltRel (B i) (A i)) →
        ¬ ltRel (B (Fin.last m)) (A (Fin.last m)) := Iff.rfl

/-- **Joint weak representation theorem.** On a finite state space $\Omega$, a pair of binary
relations $(<, \leqslant)$ on $\mathcal{P}(\Omega)$ with $<$ nonempty is jointly weakly
representable by a probability distribution if and only if it satisfies `SatisfiesGS`. -/
theorem jointlyWeaklyRepresentable_iff_satisfiesGS [Fintype Ω]
    {ltRel leRel : Set Ω → Set Ω → Prop} (hNonempty : ∃ A B : Set Ω, ltRel A B) :
    JointlyWeaklyRepresentable ltRel leRel ↔ SatisfiesGS ltRel leRel := by
  constructor
  · rintro ⟨μ, hμ, hlt, hle⟩ m A B hdom hrel hlast
    have hsum_le := sum_eventProb_le_of_seqDomLe hμ.nonneg hdom
    have hinit_le : (∑ i : Fin m, eventProb μ (B i.castSucc)) ≤
        ∑ i : Fin m, eventProb μ (A i.castSucc) :=
      Finset.sum_le_sum fun i _ ↦ (hrel i.castSucc (Fin.castSucc_lt_last i)).elim
        (hle _ _) fun h ↦ (hlt _ _ h).le
    have hlast_lt := hlt _ _ hlast
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum_le
    linarith
  · intro hGS
    classical
    let SWeak : Type _ := {q : Set Ω × Set Ω // leRel q.1 q.2}
    let SStrict : Type _ := {q : Set Ω × Set Ω // ltRel q.1 q.2}
    let indSub (C D : Set Ω) (ω : Ω) : ℚ := (if ω ∈ D then 1 else 0) - (if ω ∈ C then 1 else 0)
    let M₁ : Matrix (Ω ⊕ SWeak) Ω ℚ := Matrix.of fun r ω ↦
      Sum.elim (fun ω₀ ↦ if ω = ω₀ then 1 else 0) (fun q ↦ indSub q.1.1 q.1.2 ω) r
    let M₂ : Matrix SStrict Ω ℚ := Matrix.of fun r ω ↦ indSub r.1.1 r.1.2 ω
    have hfeas : ∃ μ : Ω → ℝ, 0 ≤ M₁.map (Rat.cast : ℚ → ℝ) *ᵥ μ ∧
        ∀ r : SStrict, 0 < (M₂.map (Rat.cast : ℚ → ℝ) *ᵥ μ) r := by
      rw [motzkin_transposition]
      rintro ⟨α, β, hα, hβ, ⟨r₀, hr₀⟩, hM⟩
      obtain ⟨d, c, hd_pos, hc⟩ :=
        exists_nat_mul_eq_of_nonneg (Sum.elim α β) (Sum.forall.mpr ⟨hα, hβ⟩)
      let aω (ω : Ω) : ℕ := c (Sum.inl (Sum.inl ω))
      let aWeak (q : SWeak) : ℕ := c (Sum.inl (Sum.inr q))
      let bStrict (r : SStrict) : ℕ := c (Sum.inr r)
      have hb₀_pos : 0 < bStrict r₀ := by
        have h1 : (0 : ℚ) < (d : ℚ) * β r₀ := mul_pos (Nat.cast_pos.mpr hd_pos) hr₀
        have hc₀ : (d : ℚ) * β r₀ = (bStrict r₀ : ℚ) := by simpa [bStrict] using hc (Sum.inr r₀)
        exact Nat.cast_pos.mp (hc₀ ▸ h1)
      let bStrict' (r : SStrict) : ℕ := if r = r₀ then bStrict r - 1 else bStrict r
      have hb_split (r : SStrict) : bStrict r = bStrict' r + if r = r₀ then 1 else 0 := by
        by_cases hr : r = r₀
        · subst hr; simp [bStrict', Nat.sub_add_cancel hb₀_pos]
        · simp [bStrict', hr]
      let L := (Finset.univ : Finset (SWeak ⊕ SStrict)).toList.flatMap fun x ↦
        List.replicate (Sum.elim aWeak bStrict' x)
          (Sum.elim (fun q : SWeak ↦ (q.1.2, q.1.1)) (fun r : SStrict ↦ (r.1.2, r.1.1)) x)
      let A : Fin (L.length + 1) → Set Ω := Fin.lastCases r₀.1.2 fun i ↦ (L.get i).1
      let B : Fin (L.length + 1) → Set Ω := Fin.lastCases r₀.1.1 fun i ↦ (L.get i).2
      have hocc (proj : Set Ω × Set Ω → Set Ω) (ω : Ω) :
          occCount (Fin.lastCases (proj (r₀.1.2, r₀.1.1)) fun i : Fin L.length ↦ proj (L.get i))
            ω = (∑ q : SWeak, aWeak q * if ω ∈ proj (q.1.2, q.1.1) then 1 else 0) +
              (∑ r : SStrict, bStrict r * if ω ∈ proj (r.1.2, r.1.1) then 1 else 0) := by
        rw [occCount_lastCases_sum_flatMap (proj (r₀.1.2, r₀.1.1)) aWeak bStrict'
          (fun q ↦ (q.1.2, q.1.1)) (fun r ↦ (r.1.2, r.1.1)) proj ω, add_assoc]
        congr 1
        have hlast : (if ω ∈ proj (r₀.1.2, r₀.1.1) then 1 else 0) =
            ∑ r : SStrict,
              (if r = r₀ then 1 else 0) * if ω ∈ proj (r.1.2, r.1.1) then 1 else 0 := by
          rw [Finset.sum_eq_single r₀]
          · simp
          · intro r _ hr; simp [hr]
          · intro h; exact False.elim (h (Finset.mem_univ r₀))
        rw [hlast, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [← add_mul, ← hb_split r]
      have hdom : SeqDomLe A B := fun ω ↦ by
        have hexpand : (aω ω : ℚ) + (occCount A ω : ℚ) - (occCount B ω : ℚ) = 0 := by
          have hω : (d : ℚ) * ((M₁ᵀ *ᵥ α + M₂ᵀ *ᵥ β) ω) = 0 := by
            rw [show (M₁ᵀ *ᵥ α + M₂ᵀ *ᵥ β) ω = 0 by simpa using congrFun hM ω, mul_zero]
          rw [← hω, show occCount A ω = _ from hocc Prod.fst ω,
            show occCount B ω = _ from hocc Prod.snd ω]
          simp only [M₁, M₂, indSub, Pi.add_apply, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
            Sum.elim_inr, mul_add, Finset.mul_sum]
          have h1 : (∑ x : Ω, (d : ℚ) * ((if ω = x then 1 else 0) * α (Sum.inl x))) = aω ω := by
            have hcω : (d : ℚ) * α (Sum.inl ω) = aω ω := by
              simpa [aω] using hc (Sum.inl (Sum.inl ω))
            simp [ite_mul, mul_ite, hcω]
          have h2 : (∑ q : SWeak, (d : ℚ) * (indSub q.1.1 q.1.2 ω * α (Sum.inr q))) =
              (∑ q : SWeak, (aWeak q : ℚ) * if ω ∈ q.1.2 then 1 else 0) -
                ∑ q : SWeak, (aWeak q : ℚ) * if ω ∈ q.1.1 then 1 else 0 := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            have hcq : (d : ℚ) * α (Sum.inr q) = aWeak q := by
              simpa [aWeak] using hc (Sum.inl (Sum.inr q))
            simp only [indSub]; linear_combination indSub q.1.1 q.1.2 ω * hcq
          have h3 : (∑ r : SStrict, (d : ℚ) * (indSub r.1.1 r.1.2 ω * β r)) =
              (∑ r : SStrict, (bStrict r : ℚ) * if ω ∈ r.1.2 then 1 else 0) -
                ∑ r : SStrict, (bStrict r : ℚ) * if ω ∈ r.1.1 then 1 else 0 := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hcr : (d : ℚ) * β r = bStrict r := by simpa [bStrict] using hc (Sum.inr r)
            simp only [indSub]; linear_combination indSub r.1.1 r.1.2 ω * hcr
          simp only [indSub] at h2 h3
          rw [h1, h2, h3]; push_cast; ring
        have ha_nn : (0 : ℚ) ≤ (aω ω : ℚ) := Nat.cast_nonneg _
        exact Nat.cast_le.mp (show (occCount A ω : ℚ) ≤ occCount B ω by linarith)
      have hrel : ∀ i : Fin (L.length + 1), i < Fin.last L.length →
          leRel (B i) (A i) ∨ ltRel (B i) (A i) := by
        intro i hi
        obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi.ne
        simp only [A, B, Fin.lastCases_castSucc]
        obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp (List.get_mem L j)
        have heq := Prod.ext_iff.mp (List.eq_of_mem_replicate hx)
        cases x with
        | inl q => exact heq.1 ▸ heq.2 ▸ Or.inl q.2
        | inr r => exact heq.1 ▸ heq.2 ▸ Or.inr r.2
      exact hGS L.length A B hdom hrel (by simp [A, B, r₀.2])
    obtain ⟨μ, hM₁, hM₂⟩ := hfeas
    have hμ_nonneg (ω : Ω) : 0 ≤ μ ω := by
      have hω := hM₁ (Sum.inl ω)
      simp only [Pi.zero_apply, M₁, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Sum.elim_inl, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hω
      exact hω
    have hprob_sub (C D : Set Ω) :
        (∑ ω : Ω, (indSub C D ω : ℝ) * μ ω) = eventProb μ D - eventProb μ C := by
      simp only [indSub, eventProb_def, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp
    have hμ_lt (C D : Set Ω) (hCD : ltRel C D) : eventProb μ C < eventProb μ D := by
      have hr := hM₂ ⟨(C, D), hCD⟩
      simp only [M₂, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply] at hr
      linarith [hprob_sub C D]
    have hμ_le (C D : Set Ω) (hCD : leRel C D) : eventProb μ C ≤ eventProb μ D := by
      have hq := hM₁ (Sum.inr ⟨(C, D), hCD⟩)
      simp only [Pi.zero_apply, M₁, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Sum.elim_inr] at hq
      linarith [hprob_sub C D]
    obtain ⟨A₀, B₀, hA₀B₀⟩ := hNonempty
    let S : ℝ := ∑ ω : Ω, μ ω
    have hsum_pos : 0 < S := by
      linarith [eventProb_nonneg hμ_nonneg A₀, hμ_lt A₀ B₀ hA₀B₀,
        eventProb_mono hμ_nonneg (Set.subset_univ B₀), eventProb_univ_eq_sum μ]
    refine ⟨fun ω ↦ μ ω / S, isProbDist_iff.mpr ⟨fun ω ↦ div_nonneg (hμ_nonneg ω) hsum_pos.le, ?_⟩,
      fun C D hCD ↦ ?_, fun C D hCD ↦ ?_⟩
    · rw [← Finset.sum_div]; exact div_self hsum_pos.ne'
    · rw [eventProb_div_const, eventProb_div_const]
      exact div_lt_div_of_pos_right (hμ_lt C D hCD) hsum_pos
    · rw [eventProb_div_const, eventProb_div_const]
      exact div_le_div_of_nonneg_right (hμ_le C D hCD) hsum_pos.le

/-! ### `(S+)` Cancellation and Joint Regular Representability -/

/-- The dominance formulation of `(S+)` using `SeqDomLe A B`: if $A \le_0 B$ and
$B_i \leqslant A_i$ for all $i < m$, then $\neg (B_m < A_m)$. -/
def SatisfiesSPlusDom (ltRel leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
    SeqDomLe A B → (∀ i : Fin (m + 1), i < Fin.last m → leRel (B i) (A i)) →
      ¬ ltRel (B (Fin.last m)) (A (Fin.last m))
lemma satisfiesSPlusDom_iff {ltRel leRel : Set Ω → Set Ω → Prop} :
    SatisfiesSPlusDom ltRel leRel ↔
      ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω), SeqDomLe A B →
        (∀ i : Fin (m + 1), i < Fin.last m → leRel (B i) (A i)) →
        ¬ ltRel (B (Fin.last m)) (A (Fin.last m)) := Iff.rfl

/-- The balanced formulation of `(S+)` using `IsBalancedSeq A B`: if $A \equiv_0 B$ and
$B_i \leqslant A_i$ for all $i < m$, then $\neg (B_m < A_m)$. -/
def SatisfiesSPlus (ltRel leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
    IsBalancedSeq A B → (∀ i : Fin (m + 1), i < Fin.last m → leRel (B i) (A i)) →
      ¬ ltRel (B (Fin.last m)) (A (Fin.last m))
lemma satisfiesSPlus_iff {ltRel leRel : Set Ω → Set Ω → Prop} :
    SatisfiesSPlus ltRel leRel ↔
      ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω), IsBalancedSeq A B →
        (∀ i : Fin (m + 1), i < Fin.last m → leRel (B i) (A i)) →
        ¬ ltRel (B (Fin.last m)) (A (Fin.last m)) := Iff.rfl

/-- Under $< \subseteq \leqslant$, `SatisfiesGS` is equivalent to `SatisfiesSPlusDom`. -/
lemma satisfiesGS_iff_satisfiesSPlusDom {ltRel leRel : Set Ω → Set Ω → Prop}
    (hSub : ∀ A B : Set Ω, ltRel A B → leRel A B) :
    SatisfiesGS ltRel leRel ↔ SatisfiesSPlusDom ltRel leRel :=
  ⟨fun h m A B hdom hrel ↦ h m A B hdom (fun i hi ↦ Or.inl (hrel i hi)),
    fun h m A B hdom hrel ↦ h m A B hdom fun i hi ↦ (hrel i hi).elim id (hSub _ _)⟩

/-- When every singleton dominates the empty set under `leRel` (`∀ ω, leRel ∅ {ω}`),
`SatisfiesSPlusDom` is equivalent to `SatisfiesSPlus` by padding unbalanced sequences with
$(\{\omega\}, \emptyset)$ pairs. -/
lemma satisfiesSPlusDom_iff_satisfiesSPlus [Finite Ω] {ltRel leRel : Set Ω → Set Ω → Prop}
    (hSing : ∀ ω : Ω, leRel ∅ {ω}) :
    SatisfiesSPlusDom ltRel leRel ↔ SatisfiesSPlus ltRel leRel := by
  refine ⟨fun h m A B hbal hrel ↦ h m A B hbal.seqDomLe hrel, fun hSPlus m A B hdom hrel ↦ ?_⟩
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let L := (Finset.univ : Finset (Fin m ⊕ Ω)).toList.flatMap fun z ↦
    List.replicate (Sum.elim (fun _ : Fin m ↦ 1) (fun x : Ω ↦ occCount B x - occCount A x) z)
      (Sum.elim (fun k : Fin m ↦ (A k.castSucc, B k.castSucc)) (fun x : Ω ↦ ({x}, ∅)) z)
  let A' : Fin (L.length + 1) → Set Ω := Fin.lastCases (A (Fin.last m)) fun i ↦ (L.get i).1
  let B' : Fin (L.length + 1) → Set Ω := Fin.lastCases (B (Fin.last m)) fun i ↦ (L.get i).2
  have hbal : IsBalancedSeq A' B' := fun ω ↦ by
    have hA' : occCount A' ω = occCount B ω := by
      rw [show occCount A' ω = _ from occCount_lastCases_sum_flatMap (A (Fin.last m))
        (fun _ : Fin m ↦ 1) (fun x : Ω ↦ occCount B x - occCount A x)
        (fun k : Fin m ↦ (A k.castSucc, B k.castSucc)) (fun x : Ω ↦ ({x}, ∅)) Prod.fst ω]
      simp only [Set.mem_singleton_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      have hA_eq : occCount A ω = (∑ k : Fin m, if ω ∈ A k.castSucc then 1 else 0) +
          if ω ∈ A (Fin.last m) then 1 else 0 := by rw [occCount_def, Fin.sum_univ_castSucc]
      have hle := hdom ω; omega
    have hB' : occCount B' ω = occCount B ω := by
      rw [show occCount B' ω = _ from occCount_lastCases_sum_flatMap (B (Fin.last m))
        (fun _ : Fin m ↦ 1) (fun x : Ω ↦ occCount B x - occCount A x)
        (fun k : Fin m ↦ (A k.castSucc, B k.castSucc)) (fun x : Ω ↦ ({x}, ∅)) Prod.snd ω]
      simp only [one_mul, Set.mem_empty_iff_false, ↓reduceIte, mul_zero, Finset.sum_const_zero,
        add_zero]
      rw [occCount_def, Fin.sum_univ_castSucc]
    rw [hA', hB']
  have hrel' : ∀ i : Fin (L.length + 1), i < Fin.last L.length → leRel (B' i) (A' i) := by
    intro i hi
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi.ne
    simp only [A', B', Fin.lastCases_castSucc]
    obtain ⟨z, _, hz⟩ := List.mem_flatMap.mp (List.get_mem L j)
    have heq := Prod.ext_iff.mp (List.eq_of_mem_replicate hz)
    cases z with
    | inl k => exact heq.1 ▸ heq.2 ▸ hrel k.castSucc (Fin.castSucc_lt_last k)
    | inr x => exact heq.1 ▸ heq.2 ▸ hSing x
  simpa [A', B'] using hSPlus L.length A' B' hbal hrel'

/-- **Joint weak representation theorem (second formulation, dominance form).** When $<$ is
nonempty and $< \subseteq \leqslant$, joint weak representability is equivalent to
`SatisfiesSPlusDom`. -/
theorem jointlyWeaklyRepresentable_iff_satisfiesSPlusDom [Fintype Ω]
    {ltRel leRel : Set Ω → Set Ω → Prop} (hNonempty : ∃ A B : Set Ω, ltRel A B)
    (hSub : ∀ A B : Set Ω, ltRel A B → leRel A B) :
    JointlyWeaklyRepresentable ltRel leRel ↔ SatisfiesSPlusDom ltRel leRel := by
  rw [jointlyWeaklyRepresentable_iff_satisfiesGS hNonempty, satisfiesGS_iff_satisfiesSPlusDom hSub]

/-- **Joint weak representation theorem (second formulation, balanced form).** When $<$ is
nonempty, $< \subseteq \leqslant$, and $\emptyset \leqslant \{\omega\}$ for all
$\omega \in \Omega$, joint weak representability is equivalent to `SatisfiesSPlus`. -/
theorem jointlyWeaklyRepresentable_iff_satisfiesSPlus [Fintype Ω]
    {ltRel leRel : Set Ω → Set Ω → Prop} (hNonempty : ∃ A B : Set Ω, ltRel A B)
    (hSub : ∀ A B : Set Ω, ltRel A B → leRel A B) (hSing : ∀ ω : Ω, leRel ∅ {ω}) :
    JointlyWeaklyRepresentable ltRel leRel ↔ SatisfiesSPlus ltRel leRel := by
  rw [jointlyWeaklyRepresentable_iff_satisfiesSPlusDom hNonempty hSub,
    satisfiesSPlusDom_iff_satisfiesSPlus hSing]

/-- Atomic positivity `(A0)`: every singleton strictly dominates the empty event
($\emptyset < \{\omega\}$). -/
@[expose]
def AtomPos (ltRel : Set Ω → Set Ω → Prop) : Prop := ∀ ω : Ω, ltRel ∅ {ω}
lemma atomPos_iff {ltRel : Set Ω → Set Ω → Prop} : AtomPos ltRel ↔ ∀ ω : Ω, ltRel ∅ {ω} := Iff.rfl

/-- Asymmetry between weak and reverse strict preference `(A1)`:
$B \leqslant A \Rightarrow \neg (A < B)$. -/
@[expose]
def NotLtOfGe (ltRel leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ A B : Set Ω, leRel B A → ¬ ltRel A B
lemma notLtOfGe_iff {ltRel leRel : Set Ω → Set Ω → Prop} :
    NotLtOfGe ltRel leRel ↔ ∀ A B : Set Ω, leRel B A → ¬ ltRel A B := Iff.rfl

/-- Inclusion of strict preference in weak preference `(A2)`:
$A < B \Rightarrow A \leqslant B$. -/
@[expose]
def CompA1 (ltRel leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ A B : Set Ω, ltRel A B → leRel A B
lemma compA1_iff {ltRel leRel : Set Ω → Set Ω → Prop} :
    CompA1 ltRel leRel ↔ ∀ A B : Set Ω, ltRel A B → leRel A B := Iff.rfl

/-- Scott's balanced cancellation condition `(Scott)` for a weak relation: if $A \equiv_0 B$ and
$B_i \leqslant A_i$ for all $i \le m$, then $A_i \leqslant B_i$ for all $i \le m$. -/
@[expose]
def SatisfiesJointScott (leRel : Set Ω → Set Ω → Prop) : Prop :=
  ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω),
    IsBalancedSeq A B → (∀ i : Fin (m + 1), leRel (B i) (A i)) →
      ∀ i : Fin (m + 1), leRel (A i) (B i)
lemma satisfiesJointScott_iff {leRel : Set Ω → Set Ω → Prop} :
    SatisfiesJointScott leRel ↔
      ∀ (m : ℕ) (A B : Fin (m + 1) → Set Ω), IsBalancedSeq A B →
        (∀ i : Fin (m + 1), leRel (B i) (A i)) → ∀ i : Fin (m + 1), leRel (A i) (B i) := Iff.rfl

/-- Under `NotLtOfGe` and `CompA1`, `SatisfiesJointScott` implies `SatisfiesSPlus`. -/
lemma satisfiesSPlus_of_satisfiesJointScott {ltRel leRel : Set Ω → Set Ω → Prop}
    (hA1 : NotLtOfGe ltRel leRel) (hA2 : CompA1 ltRel leRel)
    (hScott : SatisfiesJointScott leRel) :
    SatisfiesSPlus ltRel leRel := by
  intro m A B hbal hrel hlast
  have hall : ∀ i : Fin (m + 1), leRel (B i) (A i) := fun i ↦ by
    rcases eq_or_ne i (Fin.last m) with rfl | hne
    · exact hA2 _ _ hlast
    · exact hrel i (Fin.lt_last_iff_ne_last.mpr hne)
  exact hA1 _ _ (hScott m A B hbal hall (Fin.last m)) hlast

/-- On a finite state space, `AtomPos`, `NotLtOfGe`, `CompA1`, and `SatisfiesJointScott` together
imply `SatisfiesSPlusDom`. -/
lemma satisfiesSPlusDom_of_satisfiesJointScott [Finite Ω] {ltRel leRel : Set Ω → Set Ω → Prop}
    (hA0 : AtomPos ltRel) (hA1 : NotLtOfGe ltRel leRel) (hA2 : CompA1 ltRel leRel)
    (hScott : SatisfiesJointScott leRel) :
    SatisfiesSPlusDom ltRel leRel :=
  (satisfiesSPlusDom_iff_satisfiesSPlus fun ω ↦ hA2 _ _ (hA0 ω)).mpr
    (satisfiesSPlus_of_satisfiesJointScott hA1 hA2 hScott)

/-- **Sufficient conditions for joint regular representation (dominance `(S+)` form).** On a
finite nonempty state space $\Omega$, if `AtomPos ltRel`, `CompA1 ltRel leRel`, and
`SatisfiesSPlusDom ltRel leRel` hold, then $(<, \leqslant)$ is jointly regularly representable. -/
theorem jointlyRegularlyRepresentable_of_atomPos_satisfiesSPlusDom [Fintype Ω] [Nonempty Ω]
    {ltRel leRel : Set Ω → Set Ω → Prop} (hA0 : AtomPos ltRel) (hA2 : CompA1 ltRel leRel)
    (hSPlusDom : SatisfiesSPlusDom ltRel leRel) :
    JointlyRegularlyRepresentable ltRel leRel := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  obtain ⟨μ, hμ, hlt, hle⟩ :=
    (jointlyWeaklyRepresentable_iff_satisfiesSPlusDom ⟨∅, {ω₀}, hA0 ω₀⟩ hA2).mpr hSPlusDom
  refine ⟨μ, isRegularProbDist_iff.mpr ⟨hμ, fun ω ↦ ?_⟩, hlt, hle⟩
  simpa using hlt ∅ {ω} (hA0 ω)

/-- **Sufficient conditions for joint regular representation (balanced `(S+)` form).** On a finite
nonempty state space $\Omega$, if `AtomPos ltRel`, `CompA1 ltRel leRel`, and
`SatisfiesSPlus ltRel leRel` hold, then $(<, \leqslant)$ is jointly regularly representable. -/
theorem jointlyRegularlyRepresentable_of_atomPos_satisfiesSPlus [Fintype Ω] [Nonempty Ω]
    {ltRel leRel : Set Ω → Set Ω → Prop} (hA0 : AtomPos ltRel) (hA2 : CompA1 ltRel leRel)
    (hSPlus : SatisfiesSPlus ltRel leRel) :
    JointlyRegularlyRepresentable ltRel leRel :=
  jointlyRegularlyRepresentable_of_atomPos_satisfiesSPlusDom hA0 hA2
    ((satisfiesSPlusDom_iff_satisfiesSPlus fun ω ↦ hA2 _ _ (hA0 ω)).mpr hSPlus)

/-- **Sufficient conditions for joint regular representation (`SatisfiesJointScott` form).** On a
finite nonempty state space $\Omega$, if `AtomPos ltRel`, `NotLtOfGe ltRel leRel`,
`CompA1 ltRel leRel`, and `SatisfiesJointScott leRel` hold, then $(<, \leqslant)$ is jointly
regularly representable. -/
theorem jointlyRegularlyRepresentable_of_satisfiesJointScott [Fintype Ω] [Nonempty Ω]
    {ltRel leRel : Set Ω → Set Ω → Prop} (hA0 : AtomPos ltRel) (hA1 : NotLtOfGe ltRel leRel)
    (hA2 : CompA1 ltRel leRel) (hScott : SatisfiesJointScott leRel) :
    JointlyRegularlyRepresentable ltRel leRel :=
  jointlyRegularlyRepresentable_of_atomPos_satisfiesSPlusDom hA0 hA2
    (satisfiesSPlusDom_of_satisfiesJointScott hA0 hA1 hA2 hScott)

end Papers.arxiv_2509_02495
