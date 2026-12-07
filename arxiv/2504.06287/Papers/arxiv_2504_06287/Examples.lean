module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gaigall, Stefan Weber, "Jointly
   Exchangeable Collective Risk Models: Interaction, Structure, and Limit Theorems",
   arXiv:2504.06287 (v2), https://arxiv.org/abs/2504.06287. Original paper copyright (c) 2026
   Daniel Gaigall, Stefan Weber (retained under CC BY 4.0:
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2504_06287.Graphon
public import Papers.arxiv_2504_06287.Moments
public import TauCeti.Probability.Renewal.Count

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Basic
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Examples and Graphon Representation

Formalizes Remark 3 (Section 2.2, re-exported from `Papers.arxiv_2504_06287.Graphon`),
Example 4 (Section 2.4, a–e), Example 5 (Section 2.4, a–c), and Example 6 (Section 2.5,
a–c) for `arXiv:2504.06287v2`.

## Axioms

All definitions and theorems in this module use only the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_06287

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ## Shared Helpers -/
section Helpers

private lemma indepFun_restrict_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {Y : ∀ i, Ω → β i} (hY : iIndepFun Y P)
    (hYm : ∀ i, Measurable (Y i)) {S T : Set ι} (hST : Disjoint S T) :
    IndepFun (fun ω (i : S) ↦ Y i ω) (fun ω (i : T) ↦ Y i ω) P := by
  rw [IndepFun_iff_Indep, ← TauCeti.Probability.blockSigma_eq_comap_restrict,
    ← TauCeti.Probability.blockSigma_eq_comap_restrict]
  exact TauCeti.Probability.indep_blockSigma_of_disjoint hY hYm hST

private lemma jointlyExchangeable_of_iIndepFun_post {Ω ι β α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace α] {P : Measure Ω} {Y : ι → Ω → β}
    (hY : iIndepFun Y P) (hYm : ∀ q, Measurable (Y q)) {X : ℕ × ℕ → Ω → α}
    (Φ : (ι → β) → ℕ × ℕ → α) (hΦ : Measurable Φ) (hX : ∀ p ω, X p ω = Φ (fun q ↦ Y q ω) p)
    (hperm : ∀ σ : Equiv.Perm ℕ, ∃ (τ : ι ≃ ι) (g : ι → β → β), (∀ q, Measurable (g q)) ∧
      (∀ q, IdentDistrib (fun ω ↦ g q (Y (τ q) ω)) (Y q) P P) ∧
      (∀ p ω, X (σ p.1, σ p.2) ω = Φ (fun q ↦ g q (Y (τ q) ω)) p)) :
    TauCeti.Probability.JointlyExchangeable P X := by
  rw [TauCeti.Probability.jointlyExchangeable_iff]; intro σ
  obtain ⟨τ, g, hg, hid, hσ⟩ := hperm σ
  have hY' : iIndepFun (fun q ω ↦ g q (Y (τ q) ω)) P := (hY.precomp τ.injective).comp g hg
  have hmap : P.map (fun ω q ↦ g q (Y (τ q) ω)) = P.map (fun ω q ↦ Y q ω) := by
    refine (hY'.map_fun_eq_infinitePi_map (fun q ↦ (hg q).comp (hYm (τ q)))).trans ?_
    rw [hY.map_fun_eq_infinitePi_map hYm]; congr 1; funext q; exact (hid q).map_eq
  have hm1 : Measurable (fun ω q ↦ g q (Y (τ q) ω)) :=
    Measurable.of_eval fun q ↦ (hg q).comp (hYm (τ q))
  have hm2 : Measurable (fun ω q ↦ Y q ω) := Measurable.of_eval hYm
  rw [show (fun ω p ↦ X (σ p.1, σ p.2) ω) = Φ ∘ fun ω q ↦ g q (Y (τ q) ω) from
      funext fun ω ↦ funext fun p ↦ hσ p ω,
    show (fun ω p ↦ X p ω) = Φ ∘ fun ω q ↦ Y q ω from funext fun ω ↦ funext fun p ↦ hX p ω,
    ← Measure.map_map hΦ hm1, ← Measure.map_map hΦ hm2, hmap]

private lemma jointlyDissociated_of_iIndepFun_factor {Ω ι β α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace α] {P : Measure Ω} {Y : ι → Ω → β}
    (hY : iIndepFun Y P) (hYm : ∀ q, Measurable (Y q)) {X : ℕ × ℕ → Ω → α}
    (S : Set ℕ → Set ι) (hS_disj : ∀ A B : Set ℕ, Disjoint A B → Disjoint (S A) (S B))
    (ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → β) → ℕ × ℕ → α) (hψ : ∀ f, Measurable (ψ f))
    (hfac : ∀ f p ω, X (f p.1, f p.2) ω = ψ f (fun q : S (Set.range f) ↦ Y q ω) p) :
    TauCeti.Probability.JointlyDissociated P X := by
  rw [TauCeti.Probability.jointlyDissociated_iff]; intro e e' hdisj
  have hind := (indepFun_restrict_of_iIndepFun hY hYm (hS_disj _ _ hdisj)).comp (hψ e) (hψ e')
  rwa [show ψ e ∘ (fun ω (q : S (Set.range e)) ↦ Y q ω) =
        fun ω (p : ℕ × ℕ) ↦ X (e p.1, e p.2) ω from funext fun ω ↦ funext fun p ↦ (hfac e p ω).symm,
      show ψ e' ∘ (fun ω (q : S (Set.range e')) ↦ Y q ω) =
        fun ω (p : ℕ × ℕ) ↦ X (e' p.1, e' p.2) ω from
        funext fun ω ↦ funext fun p ↦ (hfac e' p ω).symm] at hind

private lemma identDistrib_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} (hXm : Measurable X) (hYm : Measurable Y)
    (hX01 : ∀ ω, X ω = 0 ∨ X ω = 1) (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1)
    (h1 : P.real {ω | X ω = 1} = P.real {ω | Y ω = 1}) : IdentDistrib X Y P P := by
  refine ⟨hXm.aemeasurable, hYm.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [Measure.map_apply hXm (measurableSet_singleton k),
    Measure.map_apply hYm (measurableSet_singleton k)]
  have heq1 : P {ω | X ω = 1} = P {ω | Y ω = 1} := by
    simpa [measureReal_def, measure_ne_top] using congrArg ENNReal.ofReal h1
  rcases eq_or_ne k 1 with rfl | hk1; · exact heq1
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show X ⁻¹' {0} = (X ⁻¹' {1})ᶜ by ext ω; rcases hX01 ω with h | h <;> simp [h],
      show Y ⁻¹' {0} = (Y ⁻¹' {1})ᶜ by ext ω; rcases hY01 ω with h | h <;> simp [h],
      measure_compl (hXm (measurableSet_singleton 1)) (measure_ne_top P _),
      measure_compl (hYm (measurableSet_singleton 1)) (measure_ne_top P _)]
    exact congrArg (P Set.univ - ·) heq1
  · rw [show X ⁻¹' {k} = ∅ by ext ω; rcases hX01 ω with h | h <;> simp [h, hk0.symm, hk1.symm],
      show Y ⁻¹' {k} = ∅ by ext ω; rcases hY01 ω with h | h <;> simp [h, hk0.symm, hk1.symm]]

private lemma sym2_subset_disjoint {A B : Set ℕ} (hdisj : Disjoint A B) :
    Disjoint {q : Sym2 ℕ | ∀ z ∈ q, z ∈ A} {q : Sym2 ℕ | ∀ z ∈ q, z ∈ B} :=
  Set.disjoint_left.mpr fun q hq1 hq2 ↦ by
    induction q using Sym2.ind with | _ a b =>
    exact Set.disjoint_left.mp hdisj (hq1 a (Sym2.mem_mk_left a b)) (hq2 a (Sym2.mem_mk_left a b))

private lemma disjoint_sum_image {α β : Type*} {A₁ A₂ : Set α} {B₁ B₂ : Set β}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) :
    Disjoint (Sum.inl '' A₁ ∪ Sum.inr '' B₁ : Set (α ⊕ β)) (Sum.inl '' A₂ ∪ Sum.inr '' B₂) :=
  Disjoint.union_left (Disjoint.union_right (Set.disjoint_image_of_injective Sum.inl_injective hA)
    (Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)))
    (Disjoint.union_right
      (Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inr_ne_inl (h1.trans h2.symm))
      (Set.disjoint_image_of_injective Sum.inr_injective hB))

private noncomputable def bernoulliNat (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure ℕ :=
  ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp0, hp1⟩

private lemma bernoulliNat_singleton_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliNat p hp0 hp1 {1} = ENNReal.ofReal p := by
  rw [bernoulliNat, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl
    (by simp)]
  have hnn : unitInterval.toNNReal ⟨p, hp0, hp1⟩ = Real.toNNReal p := by ext; simp [hp0]
  rw [hnn, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal p hp0]

end Helpers

/-! ## Example 4 (Section 2.4): Contagious Infection and Transmission Specifications -/
section Example1

variable {Ω : Type*}

/-- **Example 4(a)** (Section 2.4, Standard case): diagonal infections `J_i`, zero
transmissions. -/
def standardLossIndicators (J : ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) : ℕ :=
  if p.1 = p.2 then J p.1 ω else 0

/-- Evaluation identity for `standardLossIndicators`. -/
@[simp] theorem standardLossIndicators_apply (J : ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) :
    standardLossIndicators J p ω = if p.1 = p.2 then J p.1 ω else 0 := by rfl

/-- **Example 4(b)** (Section 2.4, Erdős–Rényi model): zero diagonal, symmetric off-diagonal
`K_{i,j}`. -/
def erdosRenyiLossIndicators (K : Sym2 ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) : ℕ :=
  if p.1 = p.2 then 0 else K s(p.1, p.2) ω

/-- Evaluation identity for `erdosRenyiLossIndicators`. -/
@[simp] theorem erdosRenyiLossIndicators_apply (K : Sym2 ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) :
    erdosRenyiLossIndicators K p ω = if p.1 = p.2 then 0 else K s(p.1, p.2) ω := by rfl

/-- **Example 4(c)** (Section 2.4, Countermonotonic Erdős–Rényi model): directed edges
oriented by fair coins
`J_{i,j}` (`J_{i,j} K_{i,j}` for `i < j` and `(1 - J_{i,j}) K_{i,j}` for `i > j`). -/
def countermonotonicErdosRenyiLossIndicators (J K : Sym2 ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) : ℕ :=
  if p.1 < p.2 then J s(p.1, p.2) ω * K s(p.1, p.2) ω
  else if p.2 < p.1 then (1 - J s(p.1, p.2) ω) * K s(p.1, p.2) ω else 0

/-- Evaluation identity for `countermonotonicErdosRenyiLossIndicators`. -/
@[simp] theorem countermonotonicErdosRenyiLossIndicators_apply
    (J K : Sym2 ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) :
    countermonotonicErdosRenyiLossIndicators J K p ω =
      if p.1 < p.2 then J s(p.1, p.2) ω * K s(p.1, p.2) ω
      else if p.2 < p.1 then (1 - J s(p.1, p.2) ω) * K s(p.1, p.2) ω else 0 := by rfl

/-- **Example 4(d)** (Section 2.4, Erdős–Rényi model with infections): `J_i` on diagonal,
`K_{i,j}` off. -/
def erdosRenyiWithInfectionsLossIndicators
    (J : ℕ → Ω → ℕ) (K : Sym2 ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) : ℕ :=
  if p.1 = p.2 then J p.1 ω else K s(p.1, p.2) ω

/-- Evaluation identity for `erdosRenyiWithInfectionsLossIndicators`. -/
@[simp] theorem erdosRenyiWithInfectionsLossIndicators_apply
    (J : ℕ → Ω → ℕ) (K : Sym2 ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) :
    erdosRenyiWithInfectionsLossIndicators J K p ω =
      if p.1 = p.2 then J p.1 ω else K s(p.1, p.2) ω := by rfl

/-- **Example 4(e)** (Section 2.4, Contagion model): `I_{i,i} = J_i`, `I_{i,j} = J_j K_{i,j}`
(`i ≠ j`). -/
def contagionLossIndicators (J : ℕ → Ω → ℕ) (K : ℕ × ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) : ℕ :=
  if p.1 = p.2 then J p.1 ω else J p.2 ω * K p ω

/-- Evaluation identity for `contagionLossIndicators`. -/
@[simp] theorem contagionLossIndicators_apply (J : ℕ → Ω → ℕ) (K : ℕ × ℕ → Ω → ℕ)
    (p : ℕ × ℕ) (ω : Ω) :
    contagionLossIndicators J K p ω = if p.1 = p.2 then J p.1 ω else J p.2 ω * K p ω := by rfl

private lemma mul_zero_or_one {a b : ℕ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a * b = 0 ∨ a * b = 1 := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private lemma one_sub_zero_or_one {a : ℕ} (ha : a = 0 ∨ a = 1) : 1 - a = 0 ∨ 1 - a = 1 := by
  rcases ha with rfl | rfl <;> simp

private lemma one_sub_measureReal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hXm : Measurable X) (hX01 : ∀ ω, X ω = 0 ∨ X ω = 1) :
    P.real {ω | 1 - X ω = 1} = 1 - P.real {ω | X ω = 1} := by
  have hpre : {ω | 1 - X ω = 1} = (X ⁻¹' {1})ᶜ := by ext ω; rcases hX01 ω with h | h <;> simp [h]
  rw [hpre, measureReal_compl (hXm (measurableSet_singleton 1)), probReal_univ]; rfl

private def flipsOrder (σ : Equiv.Perm ℕ) : Sym2 ℕ → Bool :=
  Sym2.lift ⟨fun a b ↦ decide ((a < b ∧ σ b < σ a) ∨ (b < a ∧ σ a < σ b)),
    fun a b ↦ by simp [or_comm]⟩

private lemma countermonotonic_perm_eq (σ : Equiv.Perm ℕ) (j k : ℕ) (hj : j = 0 ∨ j = 1)
    (p : ℕ × ℕ) :
    (if σ p.1 < σ p.2 then j * k else if σ p.2 < σ p.1 then (1 - j) * k else 0) =
      let j' := if flipsOrder σ s(p.1, p.2) then 1 - j else j
      if p.1 < p.2 then j' * k else if p.2 < p.1 then (1 - j') * k else 0 := by
  rcases p with ⟨a, b⟩
  rcases hj with rfl | rfl <;> rcases lt_trichotomy a b with h | hab | h
  · rcases lt_trichotomy (σ a) (σ b) with hσ | hσ | hσ
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]
    · exact absurd (σ.injective hσ) h.ne
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]
  · subst hab; simp
  · rcases lt_trichotomy (σ a) (σ b) with hσ | hσ | hσ
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]
    · exact absurd (σ.injective hσ) h.ne'
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]
  · rcases lt_trichotomy (σ a) (σ b) with hσ | hσ | hσ
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]
    · exact absurd (σ.injective hσ) h.ne
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]
  · subst hab; simp
  · rcases lt_trichotomy (σ a) (σ b) with hσ | hσ | hσ
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]
    · exact absurd (σ.injective hσ) h.ne'
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- **Example 4(a)** (Section 2.4): standard diagonal-only infection array. -/
theorem exa1_a [IsProbabilityMeasure P] {J : ℕ → Ω → ℕ}
    (hJm : ∀ i, Measurable (J i)) (hJ01 : ∀ i ω, J i ω = 0 ∨ J i ω = 1)
    (hJ_indep : iIndepFun J P) {pJ : ℝ} (hJp : ∀ i, P.real {ω | J i ω = 1} = pJ) :
    IsLossIndicators (standardLossIndicators J) ∧
      TauCeti.Probability.JointlyExchangeable P (standardLossIndicators J) ∧
      TauCeti.Probability.JointlyDissociated P (standardLossIndicators J) := by
  refine ⟨(isLossIndicators_def _).mpr ⟨fun p ↦ by
      change Measurable fun ω ↦ standardLossIndicators J p ω
      simp_rw [standardLossIndicators_apply]; split_ifs; exacts [hJm p.1, measurable_const],
    fun p ω ↦ by
      by_cases hp : p.1 = p.2
      · simpa [hp] using hJ01 p.1 ω
      · simp [hp]⟩, ?_, ?_⟩
  · let Φ : (ℕ → ℕ) → ℕ × ℕ → ℕ := fun y p ↦ if p.1 = p.2 then y p.1 else 0
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ by
      by_cases hp : p.1 = p.2 <;> simp [Φ, hp, measurable_pi_apply]
    refine jointlyExchangeable_of_iIndepFun_post hJ_indep hJm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦
      ⟨σ, fun _ ↦ id, fun _ ↦ measurable_id, fun i ↦ identDistrib_zero_one (hJm (σ i)) (hJm i)
        (hJ01 (σ i)) (hJ01 i) ((hJp (σ i)).trans (hJp i).symm),
        fun p ω ↦ by simp [Φ, σ.injective.eq_iff]⟩
  · let ψ : ∀ f : ℕ → ℕ, (Set.range f → ℕ) → ℕ × ℕ → ℕ := fun f v p ↦
      if f p.1 = f p.2 then v ⟨f p.1, p.1, rfl⟩ else 0
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦ Measurable.of_eval fun p ↦ by
      by_cases hp : f p.1 = f p.2 <;> simp [ψ, hp, measurable_pi_apply]
    exact jointlyDissociated_of_iIndepFun_factor hJ_indep hJm (fun A ↦ A)
      (fun _ _ h ↦ h) ψ hψ fun _ _ _ ↦ rfl

/-- **Example 4(b)** (Section 2.4): Erdős–Rényi transmission array. -/
theorem exa1_b [IsProbabilityMeasure P] {K : Sym2 ℕ → Ω → ℕ}
    (hKm : ∀ q, Measurable (K q)) (hK01 : ∀ q ω, K q ω = 0 ∨ K q ω = 1)
    (hK_indep : iIndepFun K P) {pK : ℝ} (hKp : ∀ q, P.real {ω | K q ω = 1} = pK) :
    IsLossIndicators (erdosRenyiLossIndicators K) ∧
      TauCeti.Probability.JointlyExchangeable P (erdosRenyiLossIndicators K) ∧
      TauCeti.Probability.JointlyDissociated P (erdosRenyiLossIndicators K) := by
  refine ⟨(isLossIndicators_def _).mpr ⟨fun p ↦ by
      change Measurable fun ω ↦ erdosRenyiLossIndicators K p ω
      simp_rw [erdosRenyiLossIndicators_apply]; split_ifs
      exacts [measurable_const, hKm s(p.1, p.2)],
    fun p ω ↦ by
      by_cases hp : p.1 = p.2
      · simp [hp]
      · simpa [hp] using hK01 s(p.1, p.2) ω⟩,
    ?_, ?_⟩
  · let Φ : (Sym2 ℕ → ℕ) → ℕ × ℕ → ℕ := fun y p ↦ if p.1 = p.2 then 0 else y s(p.1, p.2)
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ by
      by_cases hp : p.1 = p.2 <;> simp [Φ, hp, measurable_pi_apply]
    refine jointlyExchangeable_of_iIndepFun_post hK_indep hKm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦
      ⟨Sym2.equivCongr σ, fun _ ↦ id, fun _ ↦ measurable_id,
        fun q ↦ identDistrib_zero_one (hKm _) (hKm q) (hK01 _) (hK01 q)
          ((hKp _).trans (hKp q).symm),
        fun p ω ↦ by simp [Φ, σ.injective.eq_iff]⟩
  · let S : Set ℕ → Set (Sym2 ℕ) := fun A ↦ {q : Sym2 ℕ | ∀ z ∈ q, z ∈ A}
    let ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → ℕ) → ℕ × ℕ → ℕ := fun f v p ↦
      if f p.1 = f p.2 then 0 else v ⟨s(f p.1, f p.2), fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨_, rfl⟩⟩
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦ Measurable.of_eval fun p ↦ by
      by_cases hp : f p.1 = f p.2 <;> simp [ψ, hp, measurable_pi_apply]
    exact jointlyDissociated_of_iIndepFun_factor hK_indep hKm S
      (fun _ _ h ↦ sym2_subset_disjoint h) ψ hψ fun _ _ _ ↦ rfl

/-- **Example 4(c)** (Section 2.4): countermonotonic Erdős–Rényi model with fair orientation
coins. -/
theorem exa1_c [IsProbabilityMeasure P] {J K : Sym2 ℕ → Ω → ℕ}
    (hJm : ∀ q, Measurable (J q)) (hKm : ∀ q, Measurable (K q))
    (hJ01 : ∀ q ω, J q ω = 0 ∨ J q ω = 1) (hK01 : ∀ q ω, K q ω = 0 ∨ K q ω = 1)
    (hindep : iIndepFun (Sum.elim J K) P) (hJp : ∀ q, P.real {ω | J q ω = 1} = 1 / 2)
    {pK : ℝ} (hKp : ∀ q, P.real {ω | K q ω = 1} = pK) :
    IsLossIndicators (countermonotonicErdosRenyiLossIndicators J K) ∧
      TauCeti.Probability.JointlyExchangeable P (countermonotonicErdosRenyiLossIndicators J K) ∧
      TauCeti.Probability.JointlyDissociated P (countermonotonicErdosRenyiLossIndicators J K) := by
  let ι := Sym2 ℕ ⊕ Sym2 ℕ
  let Y : ι → Ω → ℕ := Sum.elim J K
  have hYm : ∀ x : ι, Measurable (Y x) := by rintro (q | q); exacts [hJm q, hKm q]
  have hI : IsLossIndicators (countermonotonicErdosRenyiLossIndicators J K) :=
    (isLossIndicators_def _).mpr ⟨fun p ↦ by
      change Measurable fun ω ↦ countermonotonicErdosRenyiLossIndicators J K p ω
      simp_rw [countermonotonicErdosRenyiLossIndicators_apply]; split_ifs
      · exact (hJm _).mul (hKm _)
      · exact (measurable_const.sub (hJm _)).mul (hKm _)
      · exact measurable_const,
      fun p ω ↦ by
        by_cases h1 : p.1 < p.2
        · simpa [h1] using mul_zero_or_one (hJ01 _ ω) (hK01 _ ω)
        · by_cases h2 : p.2 < p.1
          · simpa [h1, h2] using mul_zero_or_one (one_sub_zero_or_one (hJ01 _ ω)) (hK01 _ ω)
          · simp [h1, h2]⟩
  refine ⟨hI, ?_, ?_⟩
  · let Φ : (ι → ℕ) → ℕ × ℕ → ℕ := fun y p ↦
      if p.1 < p.2 then y (Sum.inl s(p.1, p.2)) * y (Sum.inr s(p.1, p.2))
      else if p.2 < p.1 then (1 - y (Sum.inl s(p.1, p.2))) * y (Sum.inr s(p.1, p.2)) else 0
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ by
      dsimp only [Φ]; split_ifs
      · exact (measurable_pi_apply _).mul (measurable_pi_apply _)
      · exact (measurable_const.sub (measurable_pi_apply _)).mul (measurable_pi_apply _)
      · exact measurable_const
    refine jointlyExchangeable_of_iIndepFun_post hindep hYm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦ ?_
    let τ : ι ≃ ι := Equiv.sumCongr (Sym2.equivCongr σ) (Sym2.equivCongr σ)
    let g : ι → ℕ → ℕ
      | Sum.inl q => fun x ↦ if flipsOrder σ q then 1 - x else x
      | Sum.inr _ => fun x ↦ x
    have hg : ∀ x : ι, Measurable (g x) := fun _ ↦ measurable_of_countable _
    have hid : ∀ x : ι, IdentDistrib (fun ω ↦ g x (Y (τ x) ω)) (Y x) P P := by
      rintro (q | q)
      · refine identDistrib_zero_one ((hg (Sum.inl q)).comp (hYm (τ (Sum.inl q)))) (hYm (Sum.inl q))
          (fun ω ↦ ?_) (hJ01 q) ?_
        · dsimp [g, τ, Y]; split_ifs
          · exact one_sub_zero_or_one (hJ01 _ ω)
          · exact hJ01 _ ω
        · dsimp only [g, τ, Y]
          rw [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, Sum.elim_inl]
          split_ifs
          · rw [one_sub_measureReal_eq (hJm _) (hJ01 _), hJp _, hJp q]; norm_num
          · exact (hJp _).trans (hJp q).symm
      · exact identDistrib_zero_one (hKm _) (hKm q) (hK01 _) (hK01 q) ((hKp _).trans (hKp q).symm)
    refine ⟨τ, g, hg, hid, fun p ω ↦ ?_⟩
    simpa [Φ, g, τ, Y] using countermonotonic_perm_eq σ
      (J (Sym2.equivCongr σ s(p.1, p.2)) ω) (K (Sym2.equivCongr σ s(p.1, p.2)) ω) (hJ01 _ ω) p
  · let S : Set ℕ → Set ι := fun A ↦
      Sum.inl '' {q : Sym2 ℕ | ∀ z ∈ q, z ∈ A} ∪ Sum.inr '' {q : Sym2 ℕ | ∀ z ∈ q, z ∈ A}
    let memS (f : ℕ → ℕ) (p : ℕ × ℕ) : ∀ z ∈ s(f p.1, f p.2), z ∈ Set.range f :=
      fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨_, rfl⟩
    let ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → ℕ) → ℕ × ℕ → ℕ := fun f v p ↦
      if f p.1 < f p.2 then
        v ⟨Sum.inl s(f p.1, f p.2), Or.inl ⟨_, memS f p, rfl⟩⟩ *
          v ⟨Sum.inr s(f p.1, f p.2), Or.inr ⟨_, memS f p, rfl⟩⟩
      else if f p.2 < f p.1 then
        (1 - v ⟨Sum.inl s(f p.1, f p.2), Or.inl ⟨_, memS f p, rfl⟩⟩) *
          v ⟨Sum.inr s(f p.1, f p.2), Or.inr ⟨_, memS f p, rfl⟩⟩
      else 0
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦ Measurable.of_eval fun p ↦ by
      dsimp only [ψ]; split_ifs
      · exact (measurable_pi_apply _).mul (measurable_pi_apply _)
      · exact (measurable_const.sub (measurable_pi_apply _)).mul (measurable_pi_apply _)
      · exact measurable_const
    exact jointlyDissociated_of_iIndepFun_factor hindep hYm S
      (fun _ _ h ↦ disjoint_sum_image (sym2_subset_disjoint h) (sym2_subset_disjoint h))
      ψ hψ fun _ _ _ ↦ rfl

/-- **Example 4(d)** (Section 2.4): Erdős–Rényi model with diagonal infections. -/
theorem exa1_d [IsProbabilityMeasure P] {J : ℕ → Ω → ℕ} {K : Sym2 ℕ → Ω → ℕ}
    (hJm : ∀ i, Measurable (J i)) (hKm : ∀ q, Measurable (K q))
    (hJ01 : ∀ i ω, J i ω = 0 ∨ J i ω = 1) (hK01 : ∀ q ω, K q ω = 0 ∨ K q ω = 1)
    (hindep : iIndepFun (Sum.elim J K) P) {pJ pK : ℝ}
    (hJp : ∀ i, P.real {ω | J i ω = 1} = pJ) (hKp : ∀ q, P.real {ω | K q ω = 1} = pK) :
    IsLossIndicators (erdosRenyiWithInfectionsLossIndicators J K) ∧
      TauCeti.Probability.JointlyExchangeable P (erdosRenyiWithInfectionsLossIndicators J K) ∧
      TauCeti.Probability.JointlyDissociated P (erdosRenyiWithInfectionsLossIndicators J K) := by
  let ι := ℕ ⊕ Sym2 ℕ
  let Y : ι → Ω → ℕ := Sum.elim J K
  have hYm : ∀ x : ι, Measurable (Y x) := by rintro (i | q); exacts [hJm i, hKm q]
  refine ⟨(isLossIndicators_def _).mpr ⟨fun p ↦ by
      change Measurable fun ω ↦ erdosRenyiWithInfectionsLossIndicators J K p ω
      simp_rw [erdosRenyiWithInfectionsLossIndicators_apply]
      split_ifs; exacts [hJm p.1, hKm s(p.1, p.2)],
    fun p ω ↦ by
      by_cases hp : p.1 = p.2
      · simpa [hp] using hJ01 p.1 ω
      · simpa [hp] using hK01 s(p.1, p.2) ω⟩, ?_, ?_⟩
  · let Φ : (ι → ℕ) → ℕ × ℕ → ℕ := fun y p ↦
      if p.1 = p.2 then y (Sum.inl p.1) else y (Sum.inr s(p.1, p.2))
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ by
      by_cases hp : p.1 = p.2 <;> simp [Φ, hp, measurable_pi_apply]
    refine jointlyExchangeable_of_iIndepFun_post hindep hYm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦ ?_
    let τ : ι ≃ ι := Equiv.sumCongr σ (Sym2.equivCongr σ)
    have hid : ∀ x : ι, IdentDistrib (fun ω ↦ Y (τ x) ω) (Y x) P P := by
      rintro (i | q)
      · exact identDistrib_zero_one (hJm _) (hJm i) (hJ01 _) (hJ01 i) ((hJp _).trans (hJp i).symm)
      · exact identDistrib_zero_one (hKm _) (hKm q) (hK01 _) (hK01 q) ((hKp _).trans (hKp q).symm)
    exact ⟨τ, fun _ ↦ id, fun _ ↦ measurable_id, hid,
      fun p ω ↦ by simp [Φ, τ, σ.injective.eq_iff]⟩
  · let S : Set ℕ → Set ι := fun A ↦ Sum.inl '' A ∪ Sum.inr '' {q : Sym2 ℕ | ∀ z ∈ q, z ∈ A}
    let ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → ℕ) → ℕ × ℕ → ℕ := fun f v p ↦
      if f p.1 = f p.2 then v ⟨Sum.inl (f p.1), Or.inl ⟨_, ⟨p.1, rfl⟩, rfl⟩⟩
      else v ⟨Sum.inr s(f p.1, f p.2), Or.inr ⟨s(f p.1, f p.2), fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨_, rfl⟩, rfl⟩⟩
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦ Measurable.of_eval fun p ↦ by
      by_cases hp : f p.1 = f p.2 <;> simp [ψ, hp, measurable_pi_apply]
    exact jointlyDissociated_of_iIndepFun_factor hindep hYm S
      (fun _ _ h ↦ disjoint_sum_image h (sym2_subset_disjoint h)) ψ hψ fun _ _ _ ↦ rfl

/-- **Example 4(e)** (Section 2.4): contagion model `I_{i,i} = J_i`, `I_{i,j} = J_j K_{i,j}`
(`i ≠ j`). -/
theorem exa1_e [IsProbabilityMeasure P] {J : ℕ → Ω → ℕ} {K : ℕ × ℕ → Ω → ℕ}
    (hJm : ∀ i, Measurable (J i)) (hKm : ∀ p : ℕ × ℕ, p.1 ≠ p.2 → Measurable (K p))
    (hJ01 : ∀ i ω, J i ω = 0 ∨ J i ω = 1)
    (hK01 : ∀ (p : ℕ × ℕ) (ω : Ω), p.1 ≠ p.2 → K p ω = 0 ∨ K p ω = 1)
    (hindep : iIndepFun (Sum.elim J (fun q : {p : ℕ × ℕ // p.1 ≠ p.2} ↦ K q.1)) P)
    {pJ pK : ℝ} (hJp : ∀ i, P.real {ω | J i ω = 1} = pJ)
    (hKp : ∀ (p : ℕ × ℕ), p.1 ≠ p.2 → P.real {ω | K p ω = 1} = pK) :
    IsLossIndicators (contagionLossIndicators J K) ∧
      TauCeti.Probability.JointlyExchangeable P (contagionLossIndicators J K) ∧
      TauCeti.Probability.JointlyDissociated P (contagionLossIndicators J K) := by
  let Off := {p : ℕ × ℕ // p.1 ≠ p.2}
  let ι := ℕ ⊕ Off
  let Y : ι → Ω → ℕ := Sum.elim J (fun q : Off ↦ K q.1)
  have hYm : ∀ x : ι, Measurable (Y x) := by rintro (i | ⟨p, hp⟩); exacts [hJm i, hKm p hp]
  refine ⟨(isLossIndicators_def _).mpr ⟨fun p ↦ by
      change Measurable fun ω ↦ contagionLossIndicators J K p ω
      simp_rw [contagionLossIndicators_apply]; split_ifs with hp
      exacts [hJm p.1, (hJm p.2).mul (hKm p hp)],
    fun p ω ↦ by
      by_cases hp : p.1 = p.2
      · simpa [hp] using hJ01 p.1 ω
      · simpa [hp] using mul_zero_or_one (hJ01 p.2 ω) (hK01 p ω hp)⟩, ?_, ?_⟩
  · let Φ : (ι → ℕ) → ℕ × ℕ → ℕ := fun y p ↦
      if hp : p.1 = p.2 then y (Sum.inl p.1) else y (Sum.inl p.2) * y (Sum.inr ⟨p, hp⟩)
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ by
      dsimp only [Φ]; split_ifs
      exacts [measurable_pi_apply _, (measurable_pi_apply _).mul (measurable_pi_apply _)]
    refine jointlyExchangeable_of_iIndepFun_post hindep hYm Φ hΦ
      (fun p ω ↦ by by_cases hp : p.1 = p.2 <;> simp [Φ, hp]) fun σ ↦ ?_
    let eOff : Off ≃ Off :=
      { toFun := fun q ↦ ⟨(σ q.1.1, σ q.1.2), σ.injective.ne q.2⟩
        invFun := fun q ↦ ⟨(σ.symm q.1.1, σ.symm q.1.2), σ.symm.injective.ne q.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
    let τ : ι ≃ ι := Equiv.sumCongr σ eOff
    have hid : ∀ x : ι, IdentDistrib (fun ω ↦ Y (τ x) ω) (Y x) P P := by
      rintro (i | ⟨p, hp⟩)
      · exact identDistrib_zero_one (hJm _) (hJm i) (hJ01 _) (hJ01 i) ((hJp _).trans (hJp i).symm)
      · exact identDistrib_zero_one (hKm _ (eOff ⟨p, hp⟩).2) (hKm p hp)
          (fun ω ↦ hK01 _ ω (eOff ⟨p, hp⟩).2) (fun ω ↦ hK01 p ω hp)
          ((hKp _ (eOff ⟨p, hp⟩).2).trans (hKp p hp).symm)
    refine ⟨τ, fun _ ↦ id, fun _ ↦ measurable_id, hid, fun p ω ↦ ?_⟩
    by_cases hp : p.1 = p.2
    · simp [Φ, τ, hp]
    · simp [Φ, τ, eOff, hp, σ.injective.ne hp]
  · let S : Set ℕ → Set ι := fun A ↦ Sum.inl '' A ∪ Sum.inr '' {q : Off | q.1.1 ∈ A ∧ q.1.2 ∈ A}
    let ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → ℕ) → ℕ × ℕ → ℕ := fun f v p ↦
      if hp : f p.1 = f p.2 then v ⟨Sum.inl (f p.1), Or.inl ⟨_, ⟨p.1, rfl⟩, rfl⟩⟩
      else v ⟨Sum.inl (f p.2), Or.inl ⟨_, ⟨p.2, rfl⟩, rfl⟩⟩ *
        v ⟨Sum.inr ⟨(f p.1, f p.2), hp⟩, Or.inr ⟨_, ⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩, rfl⟩⟩
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦ Measurable.of_eval fun p ↦ by
      dsimp only [ψ]; split_ifs
      exacts [measurable_pi_apply _, (measurable_pi_apply _).mul (measurable_pi_apply _)]
    exact jointlyDissociated_of_iIndepFun_factor hindep hYm S (fun A B hAB ↦
      disjoint_sum_image hAB
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hAB h1.1 h2.1))
      ψ hψ fun f p ω ↦ by by_cases hp : f p.1 = f p.2 <;> simp [ψ, hp]

/-- Concrete inhabited realizations of all five specifications in Example 4 (Section 2.4 a–e). -/
theorem exists_exa1_realizations {pJ pK : ℝ} (hpJ0 : 0 ≤ pJ) (hpJ1 : pJ ≤ 1)
    (hpK0 : 0 ≤ pK) (hpK1 : pK ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ia Ib Ic Id Ie : ℕ × ℕ → Ω → ℕ),
      (IsLossIndicators Ia ∧ TauCeti.Probability.JointlyExchangeable P Ia ∧
        TauCeti.Probability.JointlyDissociated P Ia ∧
        (∀ i, P.real {ω | Ia (i, i) ω = 1} = pJ) ∧
        (∀ i j ω, i ≠ j → Ia (i, j) ω = 0)) ∧
      (IsLossIndicators Ib ∧ TauCeti.Probability.JointlyExchangeable P Ib ∧
        TauCeti.Probability.JointlyDissociated P Ib ∧
        (∀ i ω, Ib (i, i) ω = 0) ∧
        (∀ i j, i ≠ j → P.real {ω | Ib (i, j) ω = 1} = pK)) ∧
      (IsLossIndicators Ic ∧ TauCeti.Probability.JointlyExchangeable P Ic ∧
        TauCeti.Probability.JointlyDissociated P Ic ∧
        (∀ i ω, Ic (i, i) ω = 0) ∧
        (∀ i j, i ≠ j → P.real {ω | Ic (i, j) ω = 1} = pK / 2) ∧
        (∀ i j ω, i ≠ j → Ic (i, j) ω + Ic (j, i) ω = Ib (i, j) ω)) ∧
      (IsLossIndicators Id ∧ TauCeti.Probability.JointlyExchangeable P Id ∧
        TauCeti.Probability.JointlyDissociated P Id ∧
        (∀ i ω, Id (i, i) ω = Ia (i, i) ω) ∧
        (∀ i j ω, i ≠ j → Id (i, j) ω = Ib (i, j) ω)) ∧
      (IsLossIndicators Ie ∧ TauCeti.Probability.JointlyExchangeable P Ie ∧
        TauCeti.Probability.JointlyDissociated P Ie ∧
        (∀ i ω, Ie (i, i) ω = Ia (i, i) ω) ∧
        (∀ i j, i ≠ j → P.real {ω | Ie (i, j) ω = 1} = pJ * pK)) := by
  let ι := ℕ ⊕ Sym2 ℕ ⊕ Sym2 ℕ ⊕ ℕ × ℕ
  let μ : ι → Measure ℕ
    | Sum.inl _ => bernoulliNat pJ hpJ0 hpJ1
    | Sum.inr (Sum.inl _) => bernoulliNat pK hpK0 hpK1
    | Sum.inr (Sum.inr (Sum.inl _)) => bernoulliNat (1 / 2) (by norm_num) (by norm_num)
    | Sum.inr (Sum.inr (Sum.inr _)) => bernoulliNat pK hpK0 hpK1
  have hμ : ∀ q, IsProbabilityMeasure (μ q) := fun q ↦ by
    rcases q with _ | _ | _ | _ <;> dsimp [μ, bernoulliNat] <;> infer_instance
  let Ω := ι → ℕ
  let P : Measure Ω := Measure.infinitePi μ
  let bit (q : ι) (ω : Ω) : ℕ := if ω q = 1 then 1 else 0
  have hbm : ∀ q, Measurable (bit q) := fun q ↦
    (measurable_of_countable (fun m : ℕ ↦ if m = 1 then 1 else 0)).comp (measurable_pi_apply q)
  have hb01 : ∀ q ω, bit q ω = 0 ∨ bit q ω = 1 := fun q ω ↦ by
    by_cases h : ω q = 1 <;> simp [bit, h]
  have hbind : iIndepFun bit P := (TauCeti.Probability.iIndepFun_eval_infinitePi μ).comp
    (fun _ (m : ℕ) ↦ if m = 1 then 1 else 0) (fun _ ↦ measurable_of_countable _)
  have hbprob : ∀ q : ι, P.real {ω | bit q ω = 1} = match q with
      | Sum.inl _ => pJ | Sum.inr (Sum.inl _) => pK
      | Sum.inr (Sum.inr (Sum.inl _)) => 1 / 2 | Sum.inr (Sum.inr (Sum.inr _)) => pK := fun q ↦ by
    rw [show {ω : Ω | bit q ω = 1} = Function.eval q ⁻¹' {1} by ext ω; simp [bit],
      measureReal_def, ← Measure.map_apply (measurable_pi_apply q) (measurableSet_singleton 1),
      Measure.infinitePi_map_eval μ q]
    rcases q with _ | _ | _ | _ <;> simp [μ, bernoulliNat_singleton_one, hpJ0, hpK0]
  let J : ℕ → Ω → ℕ := fun i ↦ bit (Sum.inl i)
  let Ksym : Sym2 ℕ → Ω → ℕ := fun q ↦ bit (Sum.inr (Sum.inl q))
  let Jcoin : Sym2 ℕ → Ω → ℕ := fun q ↦ bit (Sum.inr (Sum.inr (Sum.inl q)))
  let Kpair : ℕ × ℕ → Ω → ℕ := fun p ↦ bit (Sum.inr (Sum.inr (Sum.inr p)))
  have hind_c : iIndepFun (Sum.elim Jcoin Ksym) P := by
    let f : Sym2 ℕ ⊕ Sym2 ℕ → ι
      | Sum.inl q => Sum.inr (Sum.inr (Sum.inl q)) | Sum.inr q => Sum.inr (Sum.inl q)
    convert hbind.precomp (fun a b h ↦ by
      rcases a with a | a <;> rcases b with b | b <;> cases h <;> rfl :
      Function.Injective f) using 1
    ext (q | q) ω <;> rfl
  have hind_d : iIndepFun (Sum.elim J Ksym) P := by
    let f : ℕ ⊕ Sym2 ℕ → ι | Sum.inl i => Sum.inl i | Sum.inr q => Sum.inr (Sum.inl q)
    convert hbind.precomp (fun a b h ↦ by
      rcases a with a | a <;> rcases b with b | b <;> cases h <;> rfl :
      Function.Injective f) using 1
    ext (i | q) ω <;> rfl
  have hind_e : iIndepFun (Sum.elim J (fun q : {p : ℕ × ℕ // p.1 ≠ p.2} ↦ Kpair q.1)) P := by
    let f : ℕ ⊕ {p : ℕ × ℕ // p.1 ≠ p.2} → ι
      | Sum.inl i => Sum.inl i | Sum.inr q => Sum.inr (Sum.inr (Sum.inr q.1))
    have hfinj : Function.Injective f := by
      rintro (i | ⟨p, hp⟩) (j | ⟨q, hq⟩) h
      · exact congrArg Sum.inl (Sum.inl.inj h)
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
    convert hbind.precomp hfinj using 1
    ext (i | q) ω <;> rfl
  have hmul_prob : ∀ {q₁ q₂ : ι} (hq : q₁ ≠ q₂) {r₁ r₂ : ℝ},
      P.real {ω | bit q₁ ω = 1} = r₁ → P.real {ω | bit q₂ ω = 1} = r₂ →
      P.real {ω | bit q₁ ω * bit q₂ ω = 1} = r₁ * r₂ := by
    intro q₁ q₂ hq r₁ r₂ hr₁ hr₂
    have hset : {ω : Ω | bit q₁ ω * bit q₂ ω = 1} =
        {ω : Ω | bit q₁ ω = 1} ∩ {ω : Ω | bit q₂ ω = 1} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      rcases hb01 q₁ ω with h1 | h1 <;> rcases hb01 q₂ ω with h2 | h2 <;> simp [h1, h2]
    have hm1 : MeasurableSet ({1} : Set ℕ) := measurableSet_singleton 1
    have hind12 := (hbind.indepFun hq).measure_inter_preimage_eq_mul {1} {1} hm1 hm1
    rw [hset, ← hr₁, ← hr₂, measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal hind12
  have h1sub_mul_prob : ∀ {q₁ q₂ : ι} (hq : q₁ ≠ q₂) {r₁ r₂ : ℝ},
      P.real {ω | bit q₁ ω = 1} = r₁ → P.real {ω | bit q₂ ω = 1} = r₂ →
      P.real {ω | (1 - bit q₁ ω) * bit q₂ ω = 1} = (1 - r₁) * r₂ := by
    intro q₁ q₂ hq r₁ r₂ hr₁ hr₂
    have hset : {ω : Ω | (1 - bit q₁ ω) * bit q₂ ω = 1} =
        {ω : Ω | bit q₁ ω = 0} ∩ {ω : Ω | bit q₂ ω = 1} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      rcases hb01 q₁ ω with h1 | h1 <;> rcases hb01 q₂ ω with h2 | h2 <;> simp [h1, h2]
    have hr10 : P.real {ω : Ω | bit q₁ ω = 0} = 1 - r₁ := by
      have hc : {ω : Ω | bit q₁ ω = 0} = (bit q₁ ⁻¹' {1})ᶜ := by
        ext ω; rcases hb01 q₁ ω with h | h <;> simp [h]
      rw [hc, measureReal_compl ((hbm q₁) (measurableSet_singleton 1)), probReal_univ]
      exact congrArg (1 - ·) hr₁
    have hind12 := (hbind.indepFun hq).measure_inter_preimage_eq_mul {0} {1}
      (measurableSet_singleton 0) (measurableSet_singleton 1)
    rw [hset, ← hr10, ← hr₂, measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal hind12
  have ha := exa1_a (fun i ↦ hbm _) (fun i ↦ hb01 _) (hbind.precomp Sum.inl_injective)
    (fun i ↦ hbprob _)
  have hb := exa1_b (fun q ↦ hbm _) (fun q ↦ hb01 _)
    (hbind.precomp (Sum.inr_injective.comp Sum.inl_injective)) (fun q ↦ hbprob _)
  have hc := exa1_c (fun q ↦ hbm _) (fun q ↦ hbm _) (fun q ↦ hb01 _) (fun q ↦ hb01 _) hind_c
    (fun q ↦ hbprob _) (fun q ↦ hbprob _)
  have hd := exa1_d (fun i ↦ hbm _) (fun q ↦ hbm _) (fun i ↦ hb01 _) (fun q ↦ hb01 _) hind_d
    (fun i ↦ hbprob _) (fun q ↦ hbprob _)
  have he := exa1_e (J := J) (K := Kpair) (fun i ↦ hbm _) (fun p _ ↦ hbm _) (fun i ↦ hb01 _)
    (fun p ω _ ↦ hb01 _ ω) hind_e (fun i ↦ hbprob _) (fun p _ ↦ hbprob _)
  refine ⟨Ω, inferInstance, P, inferInstance, standardLossIndicators J,
    erdosRenyiLossIndicators Ksym, countermonotonicErdosRenyiLossIndicators Jcoin Ksym,
    erdosRenyiWithInfectionsLossIndicators J Ksym, contagionLossIndicators J Kpair,
    ⟨ha.1, ha.2.1, ha.2.2, fun i ↦ by simpa [standardLossIndicators_apply, J] using hbprob _,
      fun i j ω hij ↦ by simp [standardLossIndicators_apply, hij]⟩,
    ⟨hb.1, hb.2.1, hb.2.2, fun i ω ↦ by simp [erdosRenyiLossIndicators_apply],
      fun i j hij ↦ by simpa [erdosRenyiLossIndicators_apply, hij, Ksym] using hbprob _⟩,
    ⟨hc.1, hc.2.1, hc.2.2, fun i ω ↦ by simp [countermonotonicErdosRenyiLossIndicators_apply],
      fun i j hij ↦ ?_, fun i j ω hij ↦ ?_⟩,
    ⟨hd.1, hd.2.1, hd.2.2, fun i ω ↦ by simp [erdosRenyiWithInfectionsLossIndicators_apply,
      standardLossIndicators_apply], fun i j ω hij ↦ by
      simp [erdosRenyiWithInfectionsLossIndicators_apply, erdosRenyiLossIndicators_apply, hij]⟩,
    ⟨he.1, he.2.1, he.2.2, fun i ω ↦ by simp [contagionLossIndicators_apply,
      standardLossIndicators_apply], fun i j hij ↦ ?_⟩⟩
  · rcases hij.lt_or_gt with hlt | hgt
    · simp only [countermonotonicErdosRenyiLossIndicators_apply, hlt, ite_true]
      simpa [Jcoin, Ksym, one_div, mul_comm, div_eq_mul_inv] using
        hmul_prob (q₁ := Sum.inr (Sum.inr (Sum.inl s(i, j))))
          (q₂ := Sum.inr (Sum.inl s(i, j))) (fun h ↦ Sum.inr_ne_inl (Sum.inr.inj h))
          (hbprob _) (hbprob _)
    · simp only [countermonotonicErdosRenyiLossIndicators_apply, hgt, not_lt.mpr hgt.le, ite_false,
        ite_true]
      have hprob := h1sub_mul_prob (q₁ := Sum.inr (Sum.inr (Sum.inl s(i, j))))
        (q₂ := Sum.inr (Sum.inl s(i, j))) (fun h ↦ Sum.inr_ne_inl (Sum.inr.inj h))
        (hbprob _) (hbprob _)
      convert hprob using 1; norm_num; ring
  · rcases hij.lt_or_gt with hlt | hgt
    · simp only [countermonotonicErdosRenyiLossIndicators_apply, erdosRenyiLossIndicators_apply,
        hij, hlt, not_lt.mpr hlt.le, ite_true, ite_false, Sym2.eq_swap]
      rcases hb01 (Sum.inr (Sum.inr (Sum.inl s(i, j)))) ω with h | h <;>
        simp [Jcoin, Ksym, h]
    · simp only [countermonotonicErdosRenyiLossIndicators_apply, erdosRenyiLossIndicators_apply,
        hij, hgt, not_lt.mpr hgt.le, ite_true, ite_false, Sym2.eq_swap]
      rcases hb01 (Sum.inr (Sum.inr (Sum.inl s(i, j)))) ω with h | h <;>
        simp [Jcoin, Ksym, h]
  · simp only [contagionLossIndicators_apply, hij, ite_false]
    have hprob := hmul_prob (q₁ := Sum.inl j) (q₂ := Sum.inr (Sum.inr (Sum.inr (i, j))))
      (by simp) (hbprob _) (hbprob _)
    simpa [J, Kpair] using hprob

end Example1

/-! ## Example 5 (Section 2.4): Conditional Loss Expenditure Specifications -/
section Example2

variable {Ω : Type*}

/-- **Example 5(b)** (Section 2.4): comonotonic conditional loss expenditures `Z_{i,j} =
h(Ztilde_j)`. -/
def comonotonicLossExpenditures (h : ℝ → ℝ) (Ztilde : ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) : ℝ :=
  h (Ztilde p.2 ω)

/-- Evaluation identity for `comonotonicLossExpenditures`. -/
@[simp] theorem comonotonicLossExpenditures_apply (h : ℝ → ℝ) (Ztilde : ℕ → Ω → ℝ)
    (p : ℕ × ℕ) (ω : Ω) : comonotonicLossExpenditures h Ztilde p ω = h (Ztilde p.2 ω) := by rfl

/-- **Example 5(c)** (Section 2.4): bivariate conditional loss expenditures `Z_{i,j} =
h(Ztilde_j, ε_{i,j})`. -/
def bivariateLossExpenditures (h : ℝ → ℝ → ℝ) (Ztilde : ℕ → Ω → ℝ)
    (ε : ℕ × ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) : ℝ :=
  h (Ztilde p.2 ω) (ε p ω)

/-- Evaluation identity for `bivariateLossExpenditures`. -/
@[simp] theorem bivariateLossExpenditures_apply (h : ℝ → ℝ → ℝ) (Ztilde : ℕ → Ω → ℝ)
    (ε : ℕ × ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) :
    bivariateLossExpenditures h Ztilde ε p ω = h (Ztilde p.2 ω) (ε p ω) := by rfl

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- **Example 5(a)** (Section 2.4): i.i.d. nonnegative measurable conditional loss
expenditures. -/
theorem exa2_a [IsProbabilityMeasure P] {Z : ℕ × ℕ → Ω → ℝ}
    (hZm : ∀ p, Measurable (Z p)) (hZ0 : ∀ p ω, 0 ≤ Z p ω)
    (hZ_indep : iIndepFun Z P) (hZ_ident : ∀ p, IdentDistrib (Z p) (Z (0, 0)) P P) :
    IsLossExpenditures Z ∧ TauCeti.Probability.JointlyExchangeable P Z ∧
      TauCeti.Probability.JointlyDissociated P Z :=
  have := (inferInstance : IsProbabilityMeasure P)
  ⟨(isLossExpenditures_def Z).mpr ⟨hZm, hZ0⟩,
    TauCeti.Probability.jointlyExchangeable_of_iIndepFun_identDistrib hZ_indep hZ_ident,
    (TauCeti.Probability.separatelyDissociated_of_iIndepFun hZ_indep hZm).jointlyDissociated⟩

/-- **Example 5(b)** (Section 2.4): comonotonic conditional loss expenditures `Z_{i,j} =
h(Ztilde_j)`. -/
theorem exa2_b [IsProbabilityMeasure P] {h : ℝ → ℝ} (hm : Measurable h)
    (h0 : ∀ x, 0 ≤ x → 0 ≤ h x) {Ztilde : ℕ → Ω → ℝ}
    (hZm : ∀ j, Measurable (Ztilde j)) (hZ0 : ∀ j ω, 0 ≤ Ztilde j ω)
    (hZ_indep : iIndepFun Ztilde P) (hZ_ident : ∀ j, IdentDistrib (Ztilde j) (Ztilde 0) P P) :
    IsLossExpenditures (comonotonicLossExpenditures h Ztilde) ∧
      TauCeti.Probability.JointlyExchangeable P (comonotonicLossExpenditures h Ztilde) ∧
      TauCeti.Probability.JointlyDissociated P (comonotonicLossExpenditures h Ztilde) := by
  have := (inferInstance : IsProbabilityMeasure P)
  refine ⟨(isLossExpenditures_def (comonotonicLossExpenditures h Ztilde)).mpr
      ⟨fun p ↦ hm.comp (hZm p.2), fun p ω ↦ h0 _ (hZ0 p.2 ω)⟩, ?_, ?_⟩
  · let Φ : (ℕ → ℝ) → ℕ × ℕ → ℝ := fun y p ↦ h (y p.2)
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ hm.comp (measurable_pi_apply p.2)
    refine jointlyExchangeable_of_iIndepFun_post hZ_indep hZm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦
      ⟨σ, fun _ ↦ id, fun _ ↦ measurable_id,
        fun j ↦ (hZ_ident (σ j)).trans (hZ_ident j).symm, fun _ _ ↦ rfl⟩
  · let ψ : ∀ f : ℕ → ℕ, (Set.range f → ℝ) → ℕ × ℕ → ℝ := fun f v p ↦ h (v ⟨f p.2, p.2, rfl⟩)
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦
      Measurable.of_eval fun p ↦ hm.comp (measurable_pi_apply (⟨f p.2, p.2, rfl⟩ : Set.range f))
    exact jointlyDissociated_of_iIndepFun_factor hZ_indep hZm (fun A ↦ A)
      (fun _ _ hdisj ↦ hdisj) ψ hψ fun _ _ _ ↦ rfl

/-- **Example 5(c)** (Section 2.4): bivariate conditional loss expenditures `Z_{i,j} =
h(Ztilde_j, ε_{i,j})`. -/
theorem exa2_c [IsProbabilityMeasure P] {h : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry h))
    (h0 : ∀ x, 0 ≤ x → ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x y)
    {Ztilde : ℕ → Ω → ℝ} (hZm : ∀ j, Measurable (Ztilde j)) (hZ0 : ∀ j ω, 0 ≤ Ztilde j ω)
    {ε : ℕ × ℕ → Ω → ℝ} (hεm : ∀ p, Measurable (ε p))
    (hε01 : ∀ p ω, ε p ω ∈ Set.Icc (0 : ℝ) 1) (hindep : iIndepFun (Sum.elim Ztilde ε) P)
    (hZ_ident : ∀ j, IdentDistrib (Ztilde j) (Ztilde 0) P P)
    (hε_ident : ∀ p, IdentDistrib (ε p) (ε (0, 0)) P P) :
    IsLossExpenditures (bivariateLossExpenditures h Ztilde ε) ∧
      TauCeti.Probability.JointlyExchangeable P (bivariateLossExpenditures h Ztilde ε) ∧
      TauCeti.Probability.JointlyDissociated P (bivariateLossExpenditures h Ztilde ε) := by
  have := (inferInstance : IsProbabilityMeasure P)
  let ι := ℕ ⊕ ℕ × ℕ
  let Y : ι → Ω → ℝ := Sum.elim Ztilde ε
  have hYm : ∀ x : ι, Measurable (Y x) := by rintro (j | p); exacts [hZm j, hεm p]
  refine ⟨(isLossExpenditures_def (bivariateLossExpenditures h Ztilde ε)).mpr
      ⟨fun p ↦ hm.comp ((hZm p.2).prodMk (hεm p)),
        fun p ω ↦ h0 _ (hZ0 p.2 ω) _ (hε01 p ω)⟩, ?_, ?_⟩
  · let Φ : (ι → ℝ) → ℕ × ℕ → ℝ := fun y p ↦ Function.uncurry h (y (Sum.inl p.2), y (Sum.inr p))
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦
      hm.comp ((measurable_pi_apply (Sum.inl p.2)).prodMk (measurable_pi_apply (Sum.inr p)))
    refine jointlyExchangeable_of_iIndepFun_post hindep hYm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦ ?_
    let τ : ι ≃ ι := Equiv.sumCongr σ (Equiv.prodCongr σ σ)
    have hid : ∀ x : ι, IdentDistrib (fun ω ↦ Y (τ x) ω) (Y x) P P := by
      rintro (j | p)
      · exact (hZ_ident (σ j)).trans (hZ_ident j).symm
      · exact (hε_ident (σ p.1, σ p.2)).trans (hε_ident p).symm
    exact ⟨τ, fun _ ↦ id, fun _ ↦ measurable_id, hid, fun _ _ ↦ rfl⟩
  · let S : Set ℕ → Set ι := fun A ↦ Sum.inl '' A ∪ Sum.inr '' (A ×ˢ A)
    let ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → ℝ) → ℕ × ℕ → ℝ := fun f v p ↦
      Function.uncurry h (v ⟨Sum.inl (f p.2), Or.inl ⟨_, ⟨p.2, rfl⟩, rfl⟩⟩,
        v ⟨Sum.inr (f p.1, f p.2), Or.inr ⟨_, ⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩, rfl⟩⟩)
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦ Measurable.of_eval fun p ↦
      hm.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    exact jointlyDissociated_of_iIndepFun_factor hindep hYm S
      (fun _ _ h ↦ disjoint_sum_image h (Set.disjoint_prod.mpr (Or.inl h))) ψ hψ fun _ _ _ ↦ rfl

end Example2

/-! ## Example 6 (Section 2.5): Counting Process Specifications -/
section Example3

variable {Ω : Type*}

/-- **Example 6(a)** (Section 2.5, Step counting process): `N t ω = if 1 ≤ t then m
else 0` satisfies `IsCountingProcess` (including `N 0 = 0` and right-continuity) and
`Assumption3`. -/
theorem exa3_a [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (m : ℕ) :
    let N : ℝ≥0 → Ω → ℕ := fun t _ ↦ if (1 : ℝ≥0) ≤ t then m else 0
    IsCountingProcess N ∧ Assumption3 P N := by
  intro N
  refine ⟨(isCountingProcess_def N).mpr ⟨fun _ ↦ measurable_const, fun _ ↦ by simp [N],
    fun _ s t hst ↦ ?_, fun _ t ↦ ?_⟩, (assumption3_def P N).mpr fun t ↦ ?_⟩
  · dsimp only [N]
    split_ifs with hs ht
    exacts [le_rfl, absurd (hs.trans hst) ht, Nat.zero_le _, le_rfl]
  · rcases lt_or_ge t (1 : ℝ≥0) with ht | ht
    · exact tendsto_const_nhds.congr' (Filter.Eventually.mono
        (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht)) fun s hs ↦ by
          simp [N, not_le.mpr hs, not_le.mpr ht])
    · exact tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun s hs ↦ by
        simp [N, ht, ht.trans hs])
  · simpa [N] using (memLp_const (if (1 : ℝ≥0) ≤ t then (m : ℝ) else 0) :
      MemLp (fun _ : Ω ↦ if (1 : ℝ≥0) ≤ t then (m : ℝ) else 0) 2 P)

/-- **Example 6(a)** (Section 2.5, Zero counting process): `N ≡ 0` satisfies
`IsCountingProcess` and `Assumption3`. -/
theorem exa3_a_zero [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] :
    let N : ℝ≥0 → Ω → ℕ := fun _ _ ↦ 0
    IsCountingProcess N ∧ Assumption3 P N := by
  simpa using exa3_a P 0

/-- **Example 6(a)** (Section 2.5, Constant process): `N ≡ m` satisfies
`Assumption3`. -/
theorem exa3_a_const [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (m : ℕ) :
    let N : ℝ≥0 → Ω → ℕ := fun _ _ ↦ m
    Assumption3 P N :=
  (assumption3_def _ _).mpr fun _ ↦ memLp_const (m : ℝ)

/-- Renewal counting process normalized at `t = 0` (`N 0 ω = 0` everywhere, right-constant paths).
-/
@[expose] noncomputable def poissonRenewalCount (E : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℕ :=
  TauCeti.Probability.renewalCountNat E t ω - TauCeti.Probability.renewalCountNat E 0 ω

/-- Evaluation identity for `poissonRenewalCount`. -/
@[simp] theorem poissonRenewalCount_apply (E : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    poissonRenewalCount E t ω =
      TauCeti.Probability.renewalCountNat E t ω - TauCeti.Probability.renewalCountNat E 0 ω := rfl

private lemma iIndepFun_snoc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {D : Fin (n + 1) → Ω → ℕ} (hinit : iIndepFun (fun i : Fin n ↦ D i.castSucc) P)
    (hlast : IndepFun (D (Fin.last n)) (fun ω (i : Fin n) ↦ D i.castSucc ω) P) :
    iIndepFun D P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  let S' : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ S
  by_cases hmem : Fin.last n ∈ S
  · have hS_eq : (⋂ i ∈ S, D i ⁻¹' sets i) = (D (Fin.last n) ⁻¹' sets (Fin.last n)) ∩
        ((fun ω (j : Fin n) ↦ D j.castSucc ω) ⁻¹' {x | ∀ j ∈ S', x j ∈ sets j.castSucc}) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, S',
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h (Fin.last n) hmem, fun j hj ↦ h j.castSucc hj⟩,
        fun ⟨hl, hi⟩ i hiS ↦ Fin.lastCases (fun _ ↦ hl) (fun j hj ↦ hi j hj) i hiS⟩
    rw [hS_eq, hlast.measure_inter_preimage_eq_mul (sets (Fin.last n)) _
      MeasurableSet.of_discrete MeasurableSet.of_discrete,
      show (fun ω (j : Fin n) ↦ D j.castSucc ω) ⁻¹' {x | ∀ j ∈ S', x j ∈ sets j.castSucc} =
        ⋂ j ∈ S', D j.castSucc ⁻¹' sets j.castSucc by ext ω; simp,
      hinit.measure_inter_preimage_eq_mul S' fun _ _ ↦ MeasurableSet.of_discrete,
      ← Finset.mul_prod_erase S (fun i ↦ P (D i ⁻¹' sets i)) hmem]
    congr 1; refine Finset.prod_bij (fun j _ ↦ j.castSucc)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, by simpa [S'] using hj⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective n h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hi).1
    exact ⟨j, by simpa [S'] using (Finset.mem_erase.mp hi).2, rfl⟩
  · rw [show (⋂ i ∈ S, D i ⁻¹' sets i) = ⋂ j ∈ S', D j.castSucc ⁻¹' sets j.castSucc by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, S', Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun h j hj ↦ h j.castSucc hj, fun h i hi ↦ by
          obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun heq ↦ hmem (heq ▸ hi)); exact h j hi⟩,
      hinit.measure_inter_preimage_eq_mul S' fun _ _ ↦ MeasurableSet.of_discrete]
    refine Finset.prod_bij (fun j _ ↦ j.castSucc) (fun j hj ↦ by simpa [S'] using hj)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective n h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun heq ↦ hmem (heq ▸ hi))
    exact ⟨j, by simpa [S'] using hi, rfl⟩

private lemma hasIndepIncrements_renewalCountNat [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hEm : ∀ n, Measurable (E n)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure r) P) :
    HasIndepIncrements (TauCeti.Probability.renewalCountNat E) P := by
  have := hE_indep.isProbabilityMeasure
  intro n; induction n with
  | zero => intro _ _; exact iIndepFun.of_subsingleton
  | succ n ih =>
    intro t ht; let s : ℝ≥0 := t (Fin.last n).castSucc
    have hfuture := TauCeti.Probability.indepFun_renewalCountNat_future_history_of_expMeasure
      hEm hE_indep hE_law s
    let f : (ℝ≥0 → ℕ) → ℕ := fun u ↦ u (t (Fin.last (n + 1)) - s)
    let g : (Set.Iic s → ℕ) → Fin n → ℕ := fun v i ↦
      v ⟨t i.castSucc.succ, ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ))⟩ -
      v ⟨t i.castSucc.castSucc, ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.castSucc))⟩
    have hg : Measurable g := measurable_pi_iff.mpr fun i : Fin n ↦
      (measurable_pi_apply (⟨t i.castSucc.succ,
        ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ))⟩ : Set.Iic s)).sub
        (measurable_pi_apply (⟨t i.castSucc.castSucc,
          ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.castSucc))⟩ : Set.Iic s))
    have hcomp := hfuture.comp (measurable_pi_apply (t (Fin.last (n + 1)) - s) : Measurable f) hg
    rw [show f ∘ (fun ω u ↦ TauCeti.Probability.renewalCountNat E (s + u) ω -
          TauCeti.Probability.renewalCountNat E s ω) =
        fun ω ↦ TauCeti.Probability.renewalCountNat E (t (Fin.last (n + 1))) ω -
          TauCeti.Probability.renewalCountNat E s ω by
      ext ω; dsimp only [Function.comp_apply, f,
        s]; rw [add_tsub_cancel_of_le (ht (Fin.le_last _))]]
      at hcomp
    exact iIndepFun_snoc (ih (fun i ↦ t i.castSucc) fun _ _ hij ↦
      ht (Fin.castSucc_le_castSucc_iff.mpr hij)) hcomp

private lemma ae_renewalCountNat_zero_of_expMeasure [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hE_indep : iIndepFun E P)
    (hE_law : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure r) P) :
    ∀ᵐ ω ∂P, TauCeti.Probability.renewalCountNat E 0 ω = 0 := by
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hE_indep hE_law,
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hE_law 0)] with ω htop hpos
  exact (TauCeti.Probability.renewalCountNat_eq_iff htop).mpr
    ⟨by simp [TauCeti.Probability.arrival_zero],
      by simpa [TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_zero] using hpos⟩

/-- **Example 6(b)** (Section 2.5, Poisson process from exponential interarrivals):
`poissonRenewalCount E`
is a counting process and a rate-`r` homogeneous Poisson process, satisfies `Assumption3`, and
obeys `N(t) / t → r` a.s. and `N(t) → ∞` a.s. -/
theorem exa3_b_of_expMeasure [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (_hr : 0 < r) (hEm : ∀ n, Measurable (E n))
    (hE_indep : iIndepFun E P) (hE_law : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure r) P) :
    let N := poissonRenewalCount E
    IsCountingProcess N ∧ IsHomogeneousPoissonProcess P N r ∧ Assumption3 P N ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (N t ω : ℝ) / (t : ℝ)) atTop (𝓝 (r : ℝ))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ N t ω) atTop atTop) := by
  intro N; have := hE_indep.isProbabilityMeasure
  have hae0 := ae_renewalCountNat_zero_of_expMeasure hE_indep hE_law
  have hae_eq : ∀ t : ℝ≥0, N t =ᵐ[P] TauCeti.Probability.renewalCountNat E t := fun t ↦
    hae0.mono fun ω hω ↦ by simp [N, hω]
  have hcount : IsCountingProcess N := (isCountingProcess_def N).mpr
    ⟨fun t ↦ (TauCeti.Probability.measurable_renewalCountNat hEm t).sub
      (TauCeti.Probability.measurable_renewalCountNat hEm 0), fun ω ↦ tsub_self _,
      fun ω _ _ hst ↦ Nat.sub_le_sub_right (TauCeti.Probability.monotone_renewalCountNat E ω hst) _,
      fun ω t ↦ tendsto_const_nhds.congr'
        ((TauCeti.Probability.eventually_renewalCountNat_eq_nhdsGE E t ω).mono fun s hs ↦ by
          simp [N, hs])⟩
  have hindep_N : HasIndepIncrements N P := fun n t ht ↦
    (hasIndepIncrements_renewalCountNat hEm hE_indep hE_law n t ht).congr fun i ↦ by
      filter_upwards [hae_eq (t i.succ), hae_eq (t i.castSucc)] with ω h1 h2; simp [h1, h2]
  have hsub_law : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (r * (t - s))) P := fun s t hst ↦ by
    have hlaw0 := TauCeti.Probability.hasLaw_renewalCountNat_sub_poissonMeasure
      hEm hE_indep hE_law s (t - s)
    rw [add_tsub_cancel_of_le hst] at hlaw0
    exact hlaw0.congr (by filter_upwards [hae_eq t, hae_eq s] with ω h1 h2; simp [h1, h2])
  have hpois : IsHomogeneousPoissonProcess P N r :=
    (isHomogeneousPoissonProcess_def P N r).mpr ⟨hcount, hindep_N, hsub_law⟩
  refine ⟨hcount, hpois, hpois.assumption3, ?_, ?_⟩
  · filter_upwards [TauCeti.Probability.ae_tendsto_renewalCountNat_div_of_expMeasure
      (fun _ _ hij ↦ hE_indep.indepFun hij) hE_law, hae0] with ω hdiv h0
    exact hdiv.congr' (Eventually.of_forall fun t ↦ by simp [N, h0])
  · filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hE_indep hE_law,
      hae0] with ω htop h0
    exact (TauCeti.Probability.tendsto_renewalCountNat_atTop htop).congr'
      (Eventually.of_forall fun t ↦ by simp [N, h0])

/-- **Example 6(b)** (Section 2.5, General homogeneous Poisson process): any
homogeneous Poisson process `N` with rate `r > 0` satisfies `Assumption3`, has `Poisson(r * t)`
marginals, obeys `N(t) / t → r` almost surely, and diverges to `∞` almost surely. -/
theorem exa3_b [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hr : 0 < r) (hN : IsHomogeneousPoissonProcess P N r) :
    Assumption3 P N ∧ (∀ t : ℝ≥0, HasLaw (N t) (poissonMeasure (r * t)) P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (N t ω : ℝ) / (t : ℝ)) atTop (𝓝 (r : ℝ))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ N t ω) atTop atTop) := by
  have := (inferInstance : IsProbabilityMeasure P)
  refine ⟨hN.assumption3, hN.hasLaw_eval, ?_, ?_⟩
  · let Δ : ℕ → Ω → ℝ := fun k ω ↦ ((N ((k + 1 : ℕ) : ℝ≥0) ω - N (k : ℝ≥0) ω : ℕ) : ℝ)
    have hΔ_m : ∀ k, Measurable (Δ k) := fun k ↦ measurable_from_nat.comp
      ((hN.isCountingProcess.measurable _).sub (hN.isCountingProcess.measurable _))
    have hΔ_indep : iIndepFun Δ P := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      let n : ℕ := S.sup id + 1
      have hinc := (hN.hasIndepIncrements n (fun i : Fin (n + 1) ↦ (i : ℝ≥0))
        (fun _ _ hij ↦ Nat.cast_le.mpr hij)).comp (fun _ m ↦ (m : ℝ))
        (fun _ ↦ measurable_from_nat)
      let S' : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ∈ S
      have hfin0 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hinc) S'
        (fun i hi ↦ hsets (i : ℕ) (Finset.mem_filter.mp hi).2)
      have hfin : P (⋂ i ∈ S', Δ (i : ℕ) ⁻¹' sets (i : ℕ)) =
          ∏ i ∈ S', P (Δ (i : ℕ) ⁻¹' sets (i : ℕ)) := hfin0
      have hbij : ⋂ i ∈ S, Δ i ⁻¹' sets i = ⋂ i ∈ S', Δ (i : ℕ) ⁻¹' sets (i : ℕ) := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, S', Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨fun h i hi ↦ h (i : ℕ) hi, fun h j hj ↦ ?_⟩
        have hjlt : j < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
        exact h ⟨j, hjlt⟩ hj
      rw [hbij, hfin]
      refine Finset.prod_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_) (fun i _ ↦ rfl)
      exact ⟨⟨j, Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    have hΔ_law : ∀ k, HasLaw (Δ k) (Measure.map Nat.cast (poissonMeasure r)) P := fun k ↦ by
      have hsub := hN.hasLaw_sub (s := (k : ℝ≥0)) (t := ((k + 1 : ℕ) : ℝ≥0))
        (by exact_mod_cast Nat.le_succ k)
      rw [show ((k + 1 : ℕ) : ℝ≥0) - (k : ℝ≥0) = 1 by
        rw [Nat.cast_add, Nat.cast_one, add_tsub_cancel_left], mul_one] at hsub
      exact HasLaw.comp
        ⟨(measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable, rfl⟩ hsub
    have hΔ_int : Integrable (Δ 0) P := (hΔ_law 0).integrable_comp
      ((TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 1).integrable le_rfl)
    have hΔ_mean : ∫ ω, Δ 0 ω ∂P = (r : ℝ) :=
      TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure (hΔ_law 0)
    have hΔ_ident : ∀ k, IdentDistrib (Δ k) (Δ 0) P P := fun k ↦ (hΔ_law k).identDistrib (hΔ_law 0)
    have hslln := ProbabilityTheory.strong_law_ae_real Δ hΔ_int
      (fun _ _ hij ↦ hΔ_indep.indepFun hij) hΔ_ident
    rw [hΔ_mean] at hslln
    filter_upwards [hslln] with ω hω
    have hsum_eq : ∀ m : ℕ, ∑ k ∈ Finset.range m, Δ k ω = (N (m : ℝ≥0) ω : ℝ) := by
      intro m; induction m with
      | zero => simp [hN.isCountingProcess.zero ω]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hle : N (m : ℝ≥0) ω ≤ N ((m + 1 : ℕ) : ℝ≥0) ω :=
          hN.isCountingProcess.monotone ω (by exact_mod_cast Nat.le_succ m)
        simp only [Δ, Nat.cast_sub hle]; ring
    have hnat_lim : Tendsto (fun m : ℕ ↦ (N (m : ℝ≥0) ω : ℝ) / (m : ℝ)) atTop (𝓝 (r : ℝ)) := by
      simpa [hsum_eq] using hω
    have hfloor : Tendsto (fun t : ℝ≥0 ↦ ⌊(t : ℝ)⌋₊) atTop atTop :=
      tendsto_atTop.mpr fun m ↦ eventually_atTop.mpr ⟨(m : ℝ≥0), fun t ht ↦
        Nat.le_floor (by exact_mod_cast ht)⟩
    have hlo : Tendsto (fun t : ℝ≥0 ↦
        (N (⌊(t : ℝ)⌋₊ : ℝ≥0) ω : ℝ) / ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ)) atTop (𝓝 (r : ℝ)) := by
      have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have h' : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [sub_zero] at h'
        refine h'.congr' (eventually_atTop.mpr ⟨1, fun m _ ↦ ?_⟩)
        push_cast; field_simp; ring
      have hprod := (hnat_lim.mul hratio).congr' (eventually_atTop.mpr ⟨1, fun m (hm : 1 ≤ m) ↦ by
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact div_mul_div_cancel₀ hm0⟩)
      simpa only [mul_one, Function.comp_def] using hprod.comp hfloor
    have hhi : Tendsto (fun t : ℝ≥0 ↦
        (N ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0) ω : ℝ) / (⌊(t : ℝ)⌋₊ : ℝ)) atTop (𝓝 (r : ℝ)) := by
      have hratio : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
        have h' : Tendsto (fun m : ℕ ↦ 1 + 1 / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at h'
        refine h'.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp
      have hprod := ((hnat_lim.comp (tendsto_add_atTop_nat 1)).mul hratio).congr'
        (eventually_atTop.mpr ⟨1, fun m (hm : 1 ≤ m) ↦ by
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact div_mul_div_cancel₀ hm1⟩)
      simpa only [mul_one, Function.comp_def] using hprod.comp hfloor
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast (zero_lt_one.trans_le ht)
      have hk_le : (⌊(t : ℝ)⌋₊ : ℝ≥0) ≤ t := by
        rw [← NNReal.coe_le_coe]; exact Nat.floor_le t.coe_nonneg
      have ht_lt : (t : ℝ) < ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one (t : ℝ)
      exact div_le_div₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (hN.isCountingProcess.monotone ω hk_le)) ht_pos ht_lt.le
    · filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
      have hk1 : 1 ≤ ⌊(t : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast ht)
      have hk_pos : (0 : ℝ) < (⌊(t : ℝ)⌋₊ : ℝ) := Nat.cast_pos.mpr hk1
      have hk_le : (⌊(t : ℝ)⌋₊ : ℝ) ≤ (t : ℝ) := Nat.floor_le t.coe_nonneg
      have ht_le : t ≤ ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]; push_cast; exact (Nat.lt_floor_add_one (t : ℝ)).le
      exact div_le_div₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (hN.isCountingProcess.monotone ω ht_le)) hk_pos hk_le
  · have hchar : ∀ ω : Ω, Tendsto (fun t : ℝ≥0 ↦ N t ω) atTop atTop ↔
        ∀ m : ℕ, ∃ k : ℕ, m ≤ N (k : ℝ≥0) ω := fun ω ↦
      ⟨fun h m ↦ by
        obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (tendsto_atTop.mp h m)
        exact ⟨Nat.ceil (t₀ : ℝ), ht₀ _ (by exact_mod_cast Nat.le_ceil (t₀ : ℝ))⟩,
      fun h ↦ tendsto_atTop.mpr fun m ↦ by
        obtain ⟨k, hk⟩ := h m
        exact eventually_atTop.mpr ⟨(k : ℝ≥0),
          fun t ht ↦ hk.trans (hN.isCountingProcess.monotone ω ht)⟩⟩
    have hset : {ω : Ω | ¬ Tendsto (fun t : ℝ≥0 ↦ N t ω) atTop atTop} =
        ⋃ m : ℕ, ⋂ k : ℕ, {ω : Ω | N (k : ℝ≥0) ω < m} := by
      ext ω; simp only [Set.mem_ofPred_eq, hchar ω, Set.mem_iUnion, Set.mem_iInter]
      push Not; rfl
    rw [ae_iff, hset]
    refine measure_iUnion_null fun m ↦ le_antisymm ?_ bot_le
    have hterm : ∀ j : ℕ, Tendsto (fun k : ℕ ↦ ENNReal.ofReal
        (Real.exp (-((r : ℝ) * k)) * ((r : ℝ) * k) ^ j / (Nat.factorial j : ℝ)))
        atTop (𝓝 0) := fun j ↦ by
      have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
        (Tendsto.const_mul_atTop (NNReal.coe_pos.mpr hr) tendsto_natCast_atTop_atTop)
      have hdiv : Tendsto (fun k : ℕ ↦ Real.exp (-((r : ℝ) * k)) * ((r : ℝ) * k) ^ j /
          (Nat.factorial j : ℝ)) atTop (𝓝 0) := by
        simpa [mul_comm, zero_div] using hpow.div_const (Nat.factorial j : ℝ)
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
    have hsum_lim : ∀ n : ℕ, Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range n, ENNReal.ofReal
        (Real.exp (-((r : ℝ) * k)) * ((r : ℝ) * k) ^ j / (Nat.factorial j : ℝ))) atTop (𝓝 0) := by
      intro n; induction n with
      | zero => simp
      | succ n ih => simp_rw [Finset.sum_range_succ]; simpa using ih.add (hterm n)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds (hsum_lim m) fun k ↦ ?_
    calc P (⋂ n : ℕ, {ω | N (n : ℝ≥0) ω < m})
        ≤ P (N (k : ℝ≥0) ⁻¹' (Finset.range m : Set ℕ)) :=
          measure_mono fun ω hω ↦ by simpa using Set.mem_iInter.mp hω k
      _ = poissonMeasure (r * k) (Finset.range m : Set ℕ) := by
          rw [← Measure.map_apply (hN.isCountingProcess.measurable k) (Finset.measurableSet _),
            (hN.hasLaw_eval k).map_eq]
      _ = ∑ j ∈ Finset.range m, ENNReal.ofReal
            (Real.exp (-((r : ℝ) * k)) * ((r : ℝ) * k) ^ j / (Nat.factorial j : ℝ)) := by
          rw [show (Finset.range m : Set ℕ) = ⋃ j ∈ Finset.range m, ({j} : Set ℕ) by ext x; simp,
            measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
              (fun j _ ↦ measurableSet_singleton j)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simpa using ProbabilityTheory.poissonMeasure_singleton (r * k) j

/-- **Example 6(c)** (Section 2.5, Cox process): time-changing a homogeneous Poisson
process `Ntilde` (`r > 0`) by an increasing right-continuous time change `T` (`T 0 = 0`,
`T t → ∞` a.s., `T t ∈ L²(P)`). -/
noncomputable def coxProcess (Ntilde : ℝ≥0 → Ω → ℕ) (T : ℝ≥0 → Ω → ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℕ :=
  Ntilde (T t ω) ω

/-- Evaluation identity for `coxProcess`. -/
@[simp] theorem coxProcess_apply (Ntilde : ℝ≥0 → Ω → ℕ) (T : ℝ≥0 → Ω → ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : coxProcess Ntilde T t ω = Ntilde (T t ω) ω := by rfl

private lemma measurable_uncurry_of_rightConstant [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℕ}
    (hXm : ∀ s, Measurable (X s))
    (hXrc : ∀ ω s, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ u ∈ Set.Ico s (s + δ), X u ω = X s ω) :
    Measurable (Function.uncurry X) := by
  let q : ℕ → ℕ → ℝ≥0 := fun k m ↦ ((m + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k
  let approx : ℕ → ℝ≥0 → ℕ := fun k s ↦ ⌊(s : ℝ) * (2 : ℝ) ^ k⌋₊
  have happrox_m : ∀ k, Measurable (approx k) := fun k ↦
    Nat.floor_mono.measurable.comp (NNReal.continuous_coe.measurable.mul_const _)
  let F : ℕ → ℝ≥0 × Ω → ℕ := fun k p ↦ X (q k (approx k p.1)) p.2
  have hFm : ∀ k, Measurable (F k) := fun k B hB ↦ by
    rw [show F k ⁻¹' B = ⋃ m : ℕ, ((approx k ⁻¹' {m}) ×ˢ (X (q k m) ⁻¹' B)) by
      ext ⟨s, ω⟩; simp [F]]
    exact MeasurableSet.iUnion fun m ↦
      ((happrox_m k) (measurableSet_singleton m)).prod ((hXm (q k m)) hB)
  refine measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.mpr fun ⟨s, ω⟩ ↦ ?_)
  obtain ⟨δ, hδ, hconst⟩ := hXrc ω s
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : ((1 / 2 : ℝ≥0) < 1))
  refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ hconst _ ⟨?_, ?_⟩
  · rw [← NNReal.coe_le_coe]; push_cast [q, approx]
    rw [le_div_iff₀ (by positivity)]; exact (Nat.lt_floor_add_one _).le
  · have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hdiv_lt : (1 : ℝ≥0) / (2 : ℝ≥0) ^ k < δ := by
      simpa [one_div, inv_pow] using (pow_le_pow_of_le_one bot_le (by norm_num) hk).trans_lt hk₀
    have hq_le : q k (approx k s) ≤ s + (1 : ℝ≥0) / (2 : ℝ≥0) ^ k := by
      rw [← NNReal.coe_le_coe]; push_cast [q, approx]; rw [div_le_iff₀ h2pos]
      have h1 : (1 : ℝ) / (2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := div_mul_cancel₀ 1 h2pos.ne'
      nlinarith [Nat.floor_le (show 0 ≤ (s : ℝ) * (2 : ℝ) ^ k by positivity)]
    exact hq_le.trans_lt (add_lt_add_right hdiv_lt s)

/-- **Example 6(c)** (Section 2.5): a Cox process `N(t) = Ntilde(T(t))` driven by an
independent homogeneous Poisson process `Ntilde` and a right-continuous strictly increasing
square-integrable time change `T` (`T 0 = 0`, `T t → ∞` a.s.) is a counting process, satisfies
`Assumption3`, and obeys `N(t) → ∞` a.s. -/
theorem exa3_c [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ntilde : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hr : 0 < r)
    (hNtilde : IsHomogeneousPoissonProcess P Ntilde r)
    {T : ℝ≥0 → Ω → ℝ≥0} (hTm : ∀ t, Measurable (T t))
    (hT0 : ∀ ω, T 0 ω = 0) (hT_mono : ∀ ω, StrictMono (fun t ↦ T t ω))
    (hT_rc : ∀ ω t, ContinuousWithinAt (fun s ↦ T s ω) (Set.Ici t) t)
    (hT_top : ∀ᵐ ω ∂P, Tendsto (fun t ↦ T t ω) atTop atTop)
    (hT_memLp : ∀ t : ℝ≥0, MemLp (fun ω ↦ (T t ω : ℝ)) 2 P)
    (hindep : IndepFun (fun ω s ↦ Ntilde s ω) (fun ω t ↦ T t ω) P) :
    IsCountingProcess (coxProcess Ntilde T) ∧ Assumption3 P (coxProcess Ntilde T) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ coxProcess Ntilde T t ω) atTop atTop) := by
  have hjoint : Measurable (Function.uncurry Ntilde) :=
    measurable_uncurry_of_rightConstant hNtilde.isCountingProcess.measurable
      hNtilde.isCountingProcess.locally_rightConstant
  have hm_cox : ∀ t, Measurable (coxProcess Ntilde T t) := fun t ↦
    hjoint.comp ((hTm t).prodMk measurable_id)
  have hcount : IsCountingProcess (coxProcess Ntilde T) := (isCountingProcess_def _).mpr
    ⟨hm_cox, fun ω ↦ by simp [coxProcess, hT0 ω, hNtilde.isCountingProcess.zero ω],
      fun ω s t hst ↦ hNtilde.isCountingProcess.monotone ω ((hT_mono ω).monotone hst),
      fun ω t ↦ by
        obtain ⟨δ, hδ, hconst⟩ := hNtilde.isCountingProcess.locally_rightConstant ω (T t ω)
        have hlt : (fun s ↦ T s ω) ⁻¹' Set.Iio (T t ω + δ) ∈ nhdsWithin t (Set.Ici t) :=
          (hT_rc ω t).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds (lt_add_of_pos_right _ hδ))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlt, self_mem_nhdsWithin] with s hs_lt hs_ge
        exact (hconst _ ⟨(hT_mono ω).monotone hs_ge, hs_lt⟩).symm⟩
  refine ⟨hcount, (assumption3_def _ _).mpr fun t ↦ ?_, ?_⟩
  · -- Prove `MemLp (fun ω ↦ (coxProcess Ntilde T t ω : ℝ)) 2 P` via Tonelli on `(T t, Ntilde|_ℚ)`
    let qHi : ℝ≥0 → ℕ → ℚ := fun s k ↦
      ((Nat.floor ((s : ℝ) * (2 : ℝ) ^ k) + 1 : ℕ) : ℚ) / (2 : ℚ) ^ k
    have hqHi_ge : ∀ s : ℝ≥0, ∀ k : ℕ, s ≤ Real.toNNReal (qHi s k : ℝ) := fun s k ↦ by
      rw [Real.le_toNNReal_iff_coe_le (by positivity)]
      push_cast [qHi]
      rw [le_div_iff₀ (by positivity)]
      exact (Nat.lt_floor_add_one _).le
    have hqHi_le : ∀ s : ℝ≥0, ∀ k : ℕ,
        Real.toNNReal (qHi s k : ℝ) ≤ s + (1 : ℝ≥0) / (2 : ℝ≥0) ^ k := fun s k ↦ by
      rw [Real.toNNReal_le_iff_le_coe]; push_cast [qHi]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [div_le_iff₀ h2pos]
      have h1 : (1 : ℝ) / (2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := div_mul_cancel₀ 1 h2pos.ne'
      nlinarith [Nat.floor_le (show 0 ≤ (s : ℝ) * (2 : ℝ) ^ k by positivity)]
    have hqHi_m : ∀ k, Measurable (fun p : ℝ≥0 × (ℚ → ℕ) ↦ p.2 (qHi p.1 k)) := fun k ↦ by
      let approx : ℝ≥0 → ℕ := fun s ↦ Nat.floor ((s : ℝ) * (2 : ℝ) ^ k)
      have ha_m : Measurable approx :=
        Nat.floor_mono.measurable.comp (NNReal.continuous_coe.measurable.mul_const _)
      intro B hB
      rw [show (fun p : ℝ≥0 × (ℚ → ℕ) ↦ p.2 (qHi p.1 k)) ⁻¹' B =
          ⋃ m : ℕ, ((approx ⁻¹' {m}) ×ˢ
            ((fun f : ℚ → ℕ ↦ f (((m + 1 : ℕ) : ℚ) / (2 : ℚ) ^ k)) ⁻¹' B)) by
        ext ⟨s, f⟩; simp [approx, qHi]]
      exact MeasurableSet.iUnion fun m ↦
        (ha_m (measurableSet_singleton m)).prod ((measurable_pi_apply _ hB))
    let Φ : ℝ≥0 × (ℚ → ℕ) → ℝ≥0∞ := fun p ↦ ⨅ k : ℕ, (p.2 (qHi p.1 k) : ℝ≥0∞) ^ 2
    have hΦ_m : Measurable Φ := Measurable.iInf fun k ↦
      (measurable_from_nat.comp (hqHi_m k)).pow_const 2
    let f₀ : Ω → ℚ → ℕ := fun ω q ↦ Ntilde (Real.toNNReal q) ω
    have hf₀_m : Measurable f₀ :=
      Measurable.of_eval fun q ↦ hNtilde.isCountingProcess.measurable (Real.toNNReal q)
    have hind_T_f0 : IndepFun (T t) f₀ P := by
      let πT : (ℝ≥0 → ℝ≥0) → ℝ≥0 := fun g ↦ g t
      let πN : (ℝ≥0 → ℕ) → (ℚ → ℕ) := fun g q ↦ g (Real.toNNReal q)
      have hπT : Measurable πT := measurable_pi_apply t
      have hπN : Measurable πN := Measurable.of_eval fun q ↦ measurable_pi_apply (Real.toNNReal q)
      exact (hindep.symm).comp hπT hπN
    have hΦ_eq : ∀ (s : ℝ≥0) (ω : Ω), Φ (s, f₀ ω) = (Ntilde s ω : ℝ≥0∞) ^ 2 := fun s ω ↦ by
      dsimp only [Φ, f₀]
      obtain ⟨δ, hδ, hconst⟩ := hNtilde.isCountingProcess.locally_rightConstant ω s
      obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : ((1 / 2 : ℝ≥0) < 1))
      have hle_all : ∀ k, (Ntilde s ω : ℝ≥0∞) ^ 2 ≤
          (Ntilde (Real.toNNReal (qHi s k : ℝ)) ω : ℝ≥0∞) ^ 2 := fun k ↦ by
        gcongr
        exact hNtilde.isCountingProcess.monotone ω (hqHi_ge s k)
      have heq_k₀ : Ntilde (Real.toNNReal (qHi s k₀ : ℝ)) ω = Ntilde s ω := by
        apply hconst
        refine ⟨hqHi_ge s k₀, (hqHi_le s k₀).trans_lt (add_lt_add_right ?_ s)⟩
        simpa [one_div, inv_pow] using hk₀
      exact le_antisymm ((iInf_le _ k₀).trans_eq (by rw [heq_k₀])) (le_iInf hle_all)
    have hN_sq_lint : ∀ s : ℝ≥0,
        ∫⁻ ω, (Ntilde s ω : ℝ≥0∞) ^ 2 ∂P = ENNReal.ofReal (((r : ℝ) * s) ^ 2 + (r : ℝ) * s) := by
      intro s
      have hlaw := hNtilde.hasLaw_eval s
      have hcast_law :
          HasLaw (fun ω ↦ (Ntilde s ω : ℝ)) (Measure.map Nat.cast (poissonMeasure (r * s))) P :=
        HasLaw.comp ⟨(measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable, rfl⟩ hlaw
      have hint_sq : Integrable (fun ω ↦ (Ntilde s ω : ℝ) ^ 2) P :=
        (hNtilde.memLp_natCast s).integrable_sq
      have h_eq_int : ∫ ω, (Ntilde s ω : ℝ) ^ 2 ∂P = ((r : ℝ) * s) ^ 2 + (r : ℝ) * s := by
        have hmap := integral_map (μ := P)
          ((measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ)).comp
            (hNtilde.isCountingProcess.measurable s)).aemeasurable
          (((measurable_id : Measurable (id : ℝ → ℝ)).pow_const 2).aestronglyMeasurable)
        change ∫ y : ℝ, id y ^ 2 ∂(P.map fun ω ↦ (Ntilde s ω : ℝ)) =
          ∫ ω : Ω, (Ntilde s ω : ℝ) ^ 2 ∂P at hmap
        rw [hcast_law.map_eq] at hmap
        simpa [TauCeti.Probability.integral_sq_map_cast_poissonMeasure] using hmap.symm
      rw [← h_eq_int, ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hlint_cox : ∫⁻ ω, (coxProcess Ntilde T t ω : ℝ≥0∞) ^ 2 ∂P =
        ∫⁻ ω, ENNReal.ofReal (((r : ℝ) * T t ω) ^ 2 + (r : ℝ) * T t ω) ∂P := by
      calc ∫⁻ ω, (coxProcess Ntilde T t ω : ℝ≥0∞) ^ 2 ∂P
          = ∫⁻ ω, Φ (T t ω, f₀ ω) ∂P := lintegral_congr fun ω ↦ (hΦ_eq (T t ω) ω).symm
        _ = ∫⁻ p, Φ p ∂(P.map fun ω ↦ (T t ω, f₀ ω)) :=
            (lintegral_map hΦ_m ((hTm t).prodMk hf₀_m)).symm
        _ = ∫⁻ p, Φ p ∂((P.map (T t)).prod (P.map f₀)) := by
            rw [hind_T_f0.map_prod_eq_prod_map_map (hTm t).aemeasurable hf₀_m.aemeasurable]
        _ = ∫⁻ s, (∫⁻ f, Φ (s, f) ∂(P.map f₀)) ∂(P.map (T t)) :=
            lintegral_prod _ hΦ_m.aemeasurable
        _ = ∫⁻ s, (∫⁻ ω, (Ntilde s ω : ℝ≥0∞) ^ 2 ∂P) ∂(P.map (T t)) := by
            refine lintegral_congr fun s ↦ ?_
            rw [show (fun f ↦ Φ (s, f)) = Φ ∘ Prod.mk s from rfl,
              lintegral_map (hΦ_m.comp measurable_prodMk_left) hf₀_m]
            exact lintegral_congr fun ω ↦ hΦ_eq s ω
        _ = ∫⁻ s, ENNReal.ofReal (((r : ℝ) * s) ^ 2 + (r : ℝ) * s) ∂(P.map (T t)) :=
            lintegral_congr hN_sq_lint
        _ = ∫⁻ ω, ENNReal.ofReal (((r : ℝ) * T t ω) ^ 2 + (r : ℝ) * T t ω) ∂P :=
            lintegral_map (ENNReal.measurable_ofReal.comp
              (((measurable_const.mul NNReal.continuous_coe.measurable).pow_const 2).add
                (measurable_const.mul NNReal.continuous_coe.measurable))) (hTm t)
    have hT_int_sq : Integrable (fun ω ↦ ((r : ℝ) * T t ω) ^ 2 + (r : ℝ) * T t ω) P := by
      have h1 : Integrable (fun ω ↦ (T t ω : ℝ) ^ 2) P := (hT_memLp t).integrable_sq
      have h2 : Integrable (fun ω ↦ (T t ω : ℝ)) P := (hT_memLp t).integrable one_le_two
      exact ((h1.const_mul ((r : ℝ) ^ 2)).add (h2.const_mul (r : ℝ))).congr
        (Eventually.of_forall fun ω ↦ by simp [mul_pow])
    have hlt_top : ∫⁻ ω, (coxProcess Ntilde T t ω : ℝ≥0∞) ^ 2 ∂P < ⊤ := by
      rw [hlint_cox]; exact hT_int_sq.lintegral_lt_top
    change MemLp ((Nat.cast : ℕ → ℝ) ∘ coxProcess Ntilde T t) 2 P
    rw [memLp_two_iff_integrable_sq
      ((measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ)).comp (hm_cox t)).aestronglyMeasurable]
    refine ⟨(((measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ)).comp
      (hm_cox t)).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simpa [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast] using hlt_top
  · filter_upwards [(exa3_b hr hNtilde).2.2.2, hT_top] with ω hNtop hTtop
    exact hNtop.comp hTtop

end Example3

end Papers.arxiv_2504_06287
