module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carolyn Mayer, Anand Ganti, Uzoma Onunkwo,
   Tzvetan Metodi, Benjamin Anker, Jacek Skryzalin, "Rare Event Simulation of Quantum
   Error-Correcting Circuits", arXiv:2509.13678 (v4), https://arxiv.org/abs/2509.13678, DOI:
   https://doi.org/10.22331/q-2026-10-15-2237. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13678.Defs

/-!
# Physically Viable Circuit Fault Events, Noise Distribution, and Proposal Ratios

Formalizes Section 3 (`circuits.tex:7-37`) of Mayer et al.,
*Rare Event Simulation of Quantum Error-Correcting Circuits* (`arXiv:2509.13678v4`):

1. **Physically viable fault events and `Option` equivalence** (`circuits.tex:7-11`):
   `mem_activeGates`, `activeGates_card`, `circuitEventToOption`, `optionToCircuitEvent`,
   `circuitEventEquivPiOption`, `instFintypeCircuitEvent`, and `thresholdEvents`.
2. **Independent gate-fault distribution and pair-complement indexing** (`circuits.tex:14-15, 25`):
   `gateOptionWeight`, `circuitProb_eq_prod_option`, `sum_circuitProb_eq_one`,
   `isProbDist_circuitProb`, `literalPairProduct`, and `not_isProbDist_literalPairProduct`.
3. **Single-move `(gate, fault)` proposal and exact probability ratios** (`circuits.tex:7-36`):
   `circuitStep_case1`, `circuitStep_case2_1`, `card_circuitStep_case2_1`, `circuitStep_case2_2`,
   `not_viable_symmDiff`, `circuitEventToOption_circuitStep`, `circuitStep_ne_self`,
   `circuitStep_injective`, `circuitStep_reverse`, `circuitAccept_case*`,
   `circuitMetropolisAccept_case*`, `circuitMetropolisAccept_eq_circuitAccept_of_le_one`, and
   `circuitProb_circuitStep_ratio`.
4. **Circuit subset-sampling & low-`p` bridges** (`splitting.tex:12`, `result.tex:54-59`):
   `circuitFailureProb`, `circuitProb_uniform_eq_iidFaultProb_mul`, `sum_circuitProb_mul_card_eq`,
   `sum_circuitProb_activeGates_eq_iidFaultProb`, `circuitFailureProb_isTheta_pow`,
   `tendsto_condProb_minCard_circuit`.
-/

public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2509_13678

open scoped Papers.arxiv_2509_13678

/-! ### 1. Physically viable fault events and `Option` equivalence (`circuits.tex:7-11`) -/

section ViableEvents

variable {G : Type*} {F : G → Type*}

@[simp]
theorem mem_activeGates [DecidableEq G] {E : CircuitEvent G F} {g : G} :
    g ∈ E.activeGates ↔ ∃ f : F g, ⟨g, f⟩ ∈ E.pairs := by
  simp only [CircuitEvent.activeGates_def, Finset.mem_image, Sigma.exists]
  exact ⟨fun ⟨_, f, hf, h⟩ ↦ h ▸ ⟨f, hf⟩, fun ⟨f, hf⟩ ↦ ⟨g, f, hf, rfl⟩⟩

theorem activeGates_card [DecidableEq G] (E : CircuitEvent G F) :
    E.activeGates.card = E.pairs.card := by
  rw [CircuitEvent.activeGates_def]
  refine Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦ ?_
  cases e₁; cases e₂; dsimp at heq; subst heq
  exact congrArg (Sigma.mk _) (E.unique_fault _ _ _ h₁ h₂)

/-- Map `E : CircuitEvent G F` to a per-gate optional fault `(g : G) → Option (F g)`. -/
noncomputable def circuitEventToOption (E : CircuitEvent G F) (g : G) : Option (F g) := by
  classical
  exact if h : ∃ f : F g, ⟨g, f⟩ ∈ E.pairs then some (Classical.choose h) else none

theorem circuitEventToOption_eq_some_iff (E : CircuitEvent G F) (g : G) (f : F g) :
    circuitEventToOption E g = some f ↔ ⟨g, f⟩ ∈ E.pairs := by
  classical
  unfold circuitEventToOption
  split_ifs with hex
  · refine ⟨fun h ↦ Option.some.inj h ▸ Classical.choose_spec hex, fun hmem ↦ ?_⟩
    exact congrArg some (E.unique_fault g (Classical.choose hex) f (Classical.choose_spec hex) hmem)
  · exact ⟨fun h ↦ (nomatch h), fun hmem ↦ absurd ⟨f, hmem⟩ hex⟩

theorem circuitEventToOption_eq_none_iff [DecidableEq G] (E : CircuitEvent G F) (g : G) :
    circuitEventToOption E g = none ↔ g ∉ E.activeGates := by
  rw [mem_activeGates]
  cases h : circuitEventToOption E g with
  | none =>
    exact ⟨fun _ ⟨f, hf⟩ ↦ (nomatch h.symm.trans ((circuitEventToOption_eq_some_iff E g f).mpr hf)),
      fun _ ↦ rfl⟩
  | some f =>
    exact ⟨fun hnone ↦ (nomatch hnone),
      fun hnot ↦ absurd ⟨f, (circuitEventToOption_eq_some_iff E g f).mp h⟩ hnot⟩

theorem mem_activeGates_iff_isSome [DecidableEq G] (E : CircuitEvent G F) (g : G) :
    g ∈ E.activeGates ↔ (circuitEventToOption E g).isSome := by
  cases h : circuitEventToOption E g with
  | none => simp [(circuitEventToOption_eq_none_iff E g).mp h]
  | some f => simp [mem_activeGates.mpr ⟨f, (circuitEventToOption_eq_some_iff E g f).mp h⟩]

section FintypeEvent

variable [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)]

/-- Construct a `CircuitEvent G F` from a per-gate optional fault assignment. -/
@[expose] noncomputable def optionToCircuitEvent (φ : (g : G) → Option (F g)) :
    CircuitEvent G F where
  pairs := by classical exact Finset.univ.filter fun e : Σ g : G, F g ↦ φ e.1 = some e.2
  unique_fault := fun _ _ _ h₁ h₂ ↦ by
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact Option.some.inj (h₁.symm.trans h₂)

omit [DecidableEq G] in
@[simp]
theorem mem_optionToCircuitEvent (φ : (g : G) → Option (F g)) (e : Σ g : G, F g) :
    e ∈ (optionToCircuitEvent φ).pairs ↔ φ e.1 = some e.2 := by
  classical
  simp [optionToCircuitEvent]

/-- Canonical equivalence between physically viable `(gate, fault)` sets and
`(g : G) → Option (F g)`. -/
@[expose] noncomputable def circuitEventEquivPiOption :
    CircuitEvent G F ≃ ((g : G) → Option (F g)) where
  toFun := circuitEventToOption
  invFun := optionToCircuitEvent
  left_inv E := by ext e; rw [mem_optionToCircuitEvent, circuitEventToOption_eq_some_iff]
  right_inv φ := by
    funext g
    cases h : φ g with
    | none =>
      rw [circuitEventToOption_eq_none_iff, mem_activeGates]
      rintro ⟨f, hf⟩
      exact nomatch (by rwa [mem_optionToCircuitEvent, h] at hf : none = some f)
    | some f => rw [circuitEventToOption_eq_some_iff, mem_optionToCircuitEvent, h]

/-- Scoped `Fintype` instance for `CircuitEvent G F`. -/
noncomputable scoped instance instFintypeCircuitEvent : Fintype (CircuitEvent G F) :=
  Fintype.ofEquiv ((g : G) → Option (F g)) circuitEventEquivPiOption.symm

@[simp]
theorem circuitEventEquivPiOption_apply (E : CircuitEvent G F) (g : G) :
    circuitEventEquivPiOption E g = circuitEventToOption E g := rfl

end FintypeEvent

/-- Threshold failing events of gate-fault cardinality at least `t`. -/
@[irreducible] noncomputable def thresholdEvents (G : Type*) (F : G → Type*)
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] (t : ℕ) : Finset (CircuitEvent G F) :=
  Finset.univ.filter fun E : CircuitEvent G F ↦ t ≤ E.pairs.card

@[simp]
theorem mem_thresholdEvents_iff {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] (t : ℕ) (E : CircuitEvent G F) :
    E ∈ thresholdEvents G F t ↔ t ≤ E.pairs.card := by
  rw [thresholdEvents, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ E)

/-- Existence of a threshold-exact event `|E₀.pairs| = t` when `t ≤ |G|` and
`∀ g, Nonempty (F g)`. -/
theorem exists_circuitEvent_card_eq {G : Type*} {F : G → Type*}
    [Fintype G] [∀ g, Nonempty (F g)] {t : ℕ} (ht : t ≤ Fintype.card G) :
    ∃ E₀ : CircuitEvent G F, E₀.pairs.card = t := by
  classical
  obtain ⟨S, -, hScard⟩ :=
    Finset.exists_subset_card_eq (by simpa using ht : t ≤ (Finset.univ : Finset G).card)
  let f : G → Σ g : G, F g := fun g ↦ ⟨g, Classical.arbitrary (F g)⟩
  refine ⟨⟨S.image f, fun g f₁ f₂ h₁ h₂ ↦ ?_⟩, ?_⟩
  · obtain ⟨g₁, _, hg₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨g₂, _, hg₂⟩ := Finset.mem_image.mp h₂
    have heq : g₁ = g₂ := (congrArg Sigma.fst hg₁).trans (congrArg Sigma.fst hg₂).symm
    subst heq
    exact eq_of_heq (Sigma.mk.inj_iff.mp (hg₁.symm.trans hg₂)).2
  · rw [Finset.card_image_of_injective S (fun _ _ h ↦ congrArg Sigma.fst h), hScard]

end ViableEvents

/-! ### 2. Independent gate-fault distribution & pair-complement indexing (`circuits.tex:14-15,
  25`) -/

section CircuitProbSection

variable {G : Type*} {F : G → Type*}

/-- Single-gate weight matching `Option (F g)` (`none ↦ 1 - p g`, `some f ↦ p g * q g f`). -/
@[expose] def gateOptionWeight (p : G → ℝ) (q : (g : G) → F g → ℝ) (g : G) : Option (F g) → ℝ
  | none => 1 - p g
  | some f => p g * q g f

@[simp]
theorem gateOptionWeight_none (p : G → ℝ) (q : (g : G) → F g → ℝ) (g : G) :
    gateOptionWeight p q g none = 1 - p g := rfl

@[simp]
theorem gateOptionWeight_some (p : G → ℝ) (q : (g : G) → F g → ℝ) (g : G) (f : F g) :
    gateOptionWeight p q g (some f) = p g * q g f := rfl

section CircuitProbVars

variable [Fintype G] [DecidableEq G]

/-- Factorized product form of `circuitProb` over gates via `circuitEventToOption`. -/
theorem circuitProb_eq_prod_option (p : G → ℝ) (q : (g : G) → F g → ℝ)
    (E : CircuitEvent G F) :
    circuitProb p q E = ∏ g : G, gateOptionWeight p q g (circuitEventToOption E g) := by
  classical
  rw [circuitProb_apply, (Finset.prod_mul_prod_compl E.activeGates
    (fun g ↦ gateOptionWeight p q g (circuitEventToOption E g))).symm]
  congr 1
  · refine Finset.prod_bij (fun e _ ↦ e.1) (fun e he ↦ mem_activeGates.mpr ⟨e.2, he⟩)
      (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      (fun g hg ↦ let ⟨f, hf⟩ := mem_activeGates.mp hg; ⟨⟨g, f⟩, hf, rfl⟩)
      (fun e he ↦ by rw [(circuitEventToOption_eq_some_iff E e.1 e.2).mpr he,
        gateOptionWeight_some])
    cases e₁; cases e₂; dsimp at heq; subst heq
    exact congrArg (Sigma.mk _) (E.unique_fault _ _ _ he₁ he₂)
  · exact Finset.prod_congr rfl fun g hg ↦ by
      rw [(circuitEventToOption_eq_none_iff E g).mpr (Finset.mem_compl.mp hg),
        gateOptionWeight_none]

theorem circuitProb_nonneg {p : G → ℝ} {q : (g : G) → F g → ℝ}
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∀ g, p g ≤ 1) (hq0 : ∀ g f, 0 ≤ q g f)
    (E : CircuitEvent G F) : 0 ≤ circuitProb p q E :=
  mul_nonneg (Finset.prod_nonneg (s := E.pairs) fun e _ ↦ mul_nonneg (hp0 e.1) (hq0 e.1 e.2))
    (Finset.prod_nonneg (s := E.activeGatesᶜ) fun g _ ↦ sub_nonneg.mpr (hp1 g))

theorem circuitProb_pos {p : G → ℝ} {q : (g : G) → F g → ℝ}
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1) (hq0 : ∀ g f, 0 < q g f)
    (E : CircuitEvent G F) : 0 < circuitProb p q E :=
  mul_pos (Finset.prod_pos (s := E.pairs) fun e _ ↦ mul_pos (hp0 e.1) (hq0 e.1 e.2))
    (Finset.prod_pos (s := E.activeGatesᶜ) fun g _ ↦ sub_pos.mpr (hp1 g))

section SumProb

variable [∀ g, Fintype (F g)]

/-- Total mass of `circuitProb p q` over all physically viable configurations equals `1` whenever
each conditional distribution `q g` sums to `1`. -/
theorem sum_circuitProb_eq_one (p : G → ℝ) (q : (g : G) → F g → ℝ)
    (hq : ∀ g, ∑ f : F g, q g f = 1) :
    ∑ E : CircuitEvent G F, circuitProb p q E = 1 := by
  calc
    ∑ E : CircuitEvent G F, circuitProb p q E
      = ∑ E : CircuitEvent G F, ∏ g : G, gateOptionWeight p q g (circuitEventEquivPiOption E g) :=
        Finset.sum_congr rfl fun E _ ↦ circuitProb_eq_prod_option p q E
    _ = ∑ φ : (g : G) → Option (F g), ∏ g : G, gateOptionWeight p q g (φ g) :=
        Equiv.sum_comp circuitEventEquivPiOption
          (fun φ : (g : G) → Option (F g) ↦ ∏ g : G, gateOptionWeight p q g (φ g))
    _ = ∏ g : G, ∑ opt : Option (F g), gateOptionWeight p q g opt :=
        (Fintype.prod_sum (fun g opt ↦ gateOptionWeight p q g opt)).symm
    _ = ∏ g : G, ((1 - p g) + p g * ∑ f : F g, q g f) :=
        Finset.prod_congr rfl fun g _ ↦ by
          rw [Fintype.sum_option, gateOptionWeight_none]
          simp_rw [gateOptionWeight_some, ← Finset.mul_sum]
    _ = ∏ _g : G, (1 : ℝ) :=
        Finset.prod_congr rfl fun g _ ↦ by rw [hq g, mul_one, sub_add_cancel]
    _ = 1 := Finset.prod_const_one

theorem isProbDist_circuitProb {p : G → ℝ} {q : (g : G) → F g → ℝ}
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∀ g, p g ≤ 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g, ∑ f : F g, q g f = 1) :
    IsProbDist (circuitProb p q) :=
  ⟨circuitProb_nonneg hp0 hp1 hq0, sum_circuitProb_eq_one p q hq1⟩

/-- Literal pair-complement expression from `circuits.tex:25`:
$\prod_{(i,j)\in E} \Pr(i)\Pr_i(j) \cdot \prod_{(i,j)\notin E} (1 - \Pr(i))$. -/
@[expose] noncomputable def literalPairProduct [∀ g, DecidableEq (F g)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (E : CircuitEvent G F) : ℝ :=
  (∏ e ∈ E.pairs, p e.1 * q e.1 e.2) * (∏ e ∈ E.pairsᶜ, (1 - p e.1))

theorem literalPairProduct_def [∀ g, DecidableEq (F g)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (E : CircuitEvent G F) :
    literalPairProduct p q E =
      (∏ e ∈ E.pairs, p e.1 * q e.1 e.2) * (∏ e ∈ E.pairsᶜ, (1 - p e.1)) := rfl

end SumProb

end CircuitProbVars

/-- **Display-indexing boundary note (`circuits.tex:25-26`)**: reading the complement product
over all `(i, j) ∉ E` literally rather than over inactive gates `i ∉ E.activeGates` includes
unused fault modes at already-active gates, so `literalPairProduct` sums to `1/2 ≠ 1` on
`G = Unit`, `F _ = Bool`, `p _ = 1/2`, `q _ _ = 1/2`. -/
theorem not_isProbDist_literalPairProduct :
    let G := Unit
    let F : G → Type := fun _ ↦ Bool
    let p : G → ℝ := fun _ ↦ 1 / 2
    let q : (g : G) → F g → ℝ := fun _ _ ↦ 1 / 2
    ¬ IsProbDist (literalPairProduct p q) := by
  intro G F p q hprob
  have hpi : ∑ E : CircuitEvent G F, literalPairProduct p q E =
      ∑ o : Option Bool, literalPairProduct p q (optionToCircuitEvent (fun _ : Unit ↦ o)) := by
    rw [← Equiv.sum_comp circuitEventEquivPiOption.symm]
    exact Equiv.sum_comp (Equiv.funUnique Unit (Option Bool))
      (fun o ↦ literalPairProduct p q (optionToCircuitEvent (fun _ : Unit ↦ o)))
  have hsome : ∀ b : Bool,
      literalPairProduct p q (optionToCircuitEvent (fun _ : Unit ↦ some b)) = 1 / 8 := by
    intro b
    simp only [literalPairProduct, optionToCircuitEvent]
    rw [show (Finset.univ.filter fun e : Σ _ : Unit, Bool ↦ some b = some e.2) = {⟨(), b⟩} by
        ext ⟨u, x⟩; cases u; cases b <;> cases x <;> simp,
      show ({⟨(), b⟩}ᶜ : Finset (Σ _ : Unit, Bool)) = {⟨(), !b⟩} by
        ext ⟨u, x⟩; cases u; cases b <;> cases x <;> simp,
      Finset.prod_singleton, Finset.prod_singleton]
    simp only [p, q]; norm_num
  have hnone : literalPairProduct p q (optionToCircuitEvent (fun _ : Unit ↦ none)) = 1 / 4 := by
    simp only [literalPairProduct, optionToCircuitEvent]
    rw [show (Finset.univ.filter fun e : Σ _ : Unit, Bool ↦ (none : Option Bool) = some e.2) = ∅ by
        ext ⟨u, x⟩; cases u; cases x <;> simp,
      Finset.prod_empty, one_mul, Finset.compl_empty]
    simp only [p, Finset.prod_const,
      show (Finset.univ : Finset (Σ _ : Unit, Bool)).card = 2 by decide]
    norm_num
  rw [Fintype.sum_option, Fintype.sum_bool, hnone, hsome true, hsome false] at hpi
  linarith [hprob.sum_eq_one]

end CircuitProbSection

/-! ### 3. Single-move `(gate, fault)` proposal & exact probability ratios (`circuits.tex:7-36`) -/

section CircuitProposal

variable {G : Type*} {F : G → Type*} [DecidableEq G] [∀ g, DecidableEq (F g)]

theorem circuitStep_pairs_of_mem {E : CircuitEvent G F} {e : Σ g : G, F g} (he : e ∈ E.pairs) :
    (circuitStep E e).pairs = E.pairs.erase e :=
  ite_eq_left_iff.mpr fun hn ↦ absurd he hn

theorem circuitStep_pairs_of_notMem {E : CircuitEvent G F} {e : Σ g : G, F g}
    (he : e ∉ E.pairs) :
    (circuitStep E e).pairs = insert e (E.pairs.filter fun x ↦ x.1 ≠ e.1) :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp he

/-- Case 1 (`circuits.tex:8`): for inactive `g`, `circuitStep E ⟨g, f⟩` inserts `⟨g, f⟩`. -/
theorem circuitStep_case1 {E : CircuitEvent G F} {g : G} {f : F g}
    (hg : g ∉ E.activeGates) :
    (circuitStep E ⟨g, f⟩).pairs = insert ⟨g, f⟩ E.pairs := by
  rw [circuitStep_pairs_of_notMem fun hm ↦ hg (mem_activeGates.mpr ⟨f, hm⟩)]
  congr 1; ext ⟨x, fx⟩
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  rintro hx hxg; subst hxg
  exact hg (mem_activeGates.mpr ⟨fx, hx⟩)

/-- Case 2.1 (`circuits.tex:10-11`): if `⟨g, f⟩ ∈ E.pairs`, `circuitStep E ⟨g, f⟩` drops it. -/
theorem circuitStep_case2_1 {E : CircuitEvent G F} {g : G} {f : F g}
    (hgf : (⟨g, f⟩ : Σ x, F x) ∈ E.pairs) :
    (circuitStep E ⟨g, f⟩).pairs = E.pairs.erase ⟨g, f⟩ :=
  circuitStep_pairs_of_mem hgf

/-- Case 2.1 cardinality (`circuits.tex:11`): dropping `⟨g, f⟩ ∈ E.pairs` gives `|E'| = |E| - 1`. -/
theorem card_circuitStep_case2_1 {E : CircuitEvent G F} {g : G} {f : F g}
    (hgf : (⟨g, f⟩ : Σ x, F x) ∈ E.pairs) :
    (circuitStep E ⟨g, f⟩).pairs.card = E.pairs.card - 1 := by
  rw [circuitStep_case2_1 hgf, Finset.card_erase_of_mem hgf]

/-- Case 2.2 (`circuits.tex:9-10`): if `⟨g, h⟩ ∈ E.pairs` and `f ≠ h`, `circuitStep E ⟨g, f⟩`
replaces `⟨g, h⟩` with `⟨g, f⟩`. -/
theorem circuitStep_case2_2 {E : CircuitEvent G F} {g : G} {f h : F g}
    (hgh : (⟨g, h⟩ : Σ x, F x) ∈ E.pairs) (hne : f ≠ h) :
    (circuitStep E ⟨g, f⟩).pairs = insert ⟨g, f⟩ (E.pairs.erase ⟨g, h⟩) := by
  rw [circuitStep_pairs_of_notMem fun hm ↦ hne (E.unique_fault g f h hm hgh)]
  congr 1; ext ⟨x, fx⟩
  simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
  refine ⟨fun ⟨hx, hg⟩ ↦ ⟨fun heq ↦ hg (congrArg Sigma.fst heq), hx⟩, fun ⟨hp, hx⟩ ↦ ⟨hx, ?_⟩⟩
  rintro hxg; subst hxg
  exact hp (congrArg (Sigma.mk x) (E.unique_fault x fx h hx hgh))

/-- Non-viability of symmetric difference (`circuits.tex:11`): when `⟨g, h⟩ ∈ E.pairs` and
`f ≠ h`, `symmDiff E.pairs {⟨g, f⟩}` contains both `⟨g, h⟩` and `⟨g, f⟩`, so it cannot be the
pair set of any physically viable `CircuitEvent`. -/
theorem not_viable_symmDiff {E : CircuitEvent G F} {g : G} {f h : F g}
    (hgh : (⟨g, h⟩ : Σ x, F x) ∈ E.pairs) (hne : f ≠ h) :
    (⟨g, h⟩ : Σ x, F x) ∈ symmDiff E.pairs {⟨g, f⟩} ∧
      (⟨g, f⟩ : Σ x, F x) ∈ symmDiff E.pairs {⟨g, f⟩} ∧
      ¬ ∃ E' : CircuitEvent G F, E'.pairs = symmDiff E.pairs {⟨g, f⟩} := by
  have hnot_sing : (⟨g, h⟩ : Σ x, F x) ∉ ({⟨g, f⟩} : Finset (Σ x, F x)) :=
    fun hs ↦ hne (eq_of_heq (Sigma.mk.inj_iff.mp (Finset.mem_singleton.mp hs)).2).symm
  have hmem1 : (⟨g, h⟩ : Σ x, F x) ∈ symmDiff E.pairs {⟨g, f⟩} :=
    Finset.mem_symmDiff.mpr (Or.inl ⟨hgh, hnot_sing⟩)
  have hmem2 : (⟨g, f⟩ : Σ x, F x) ∈ symmDiff E.pairs {⟨g, f⟩} :=
    Finset.mem_symmDiff.mpr
      (Or.inr ⟨Finset.mem_singleton_self _, fun hm ↦ hne (E.unique_fault g f h hm hgh)⟩)
  exact ⟨hmem1, hmem2, fun ⟨E', hE'⟩ ↦ hne (E'.unique_fault g f h (hE' ▸ hmem2) (hE' ▸ hmem1))⟩

/-- Characterizes `circuitEventToOption (circuitStep E ⟨g₀, f₀⟩)` as a single-gate
`Function.update`. -/
theorem circuitEventToOption_circuitStep (E : CircuitEvent G F) (e : Σ g : G, F g) :
    circuitEventToOption (circuitStep E e) =
      Function.update (circuitEventToOption E) e.1
        (if circuitEventToOption E e.1 = some e.2 then none else some e.2) := by
  cases e with | mk g₀ f₀ =>
  funext g
  by_cases hg : g = g₀
  · subst hg
    rw [Function.update_self]
    by_cases he : (⟨g, f₀⟩ : Σ x, F x) ∈ E.pairs
    · rw [(circuitEventToOption_eq_some_iff E g f₀).mpr he]
      simp only [↓reduceIte]
      rw [circuitEventToOption_eq_none_iff, mem_activeGates]
      rintro ⟨f, hf⟩
      rw [circuitStep_pairs_of_mem he, Finset.mem_erase] at hf
      exact hf.1 (congrArg (Sigma.mk g) (E.unique_fault g f f₀ hf.2 he))
    · have hnot : circuitEventToOption E g ≠ some f₀ :=
        fun hopt ↦ he ((circuitEventToOption_eq_some_iff E g f₀).mp hopt)
      simp only [hnot, ↓reduceIte]
      rw [circuitEventToOption_eq_some_iff, circuitStep_pairs_of_notMem he]
      exact Finset.mem_insert_self _ _
  · rw [Function.update_of_ne hg]
    have hiff : ∀ f : F g, ⟨g, f⟩ ∈ (circuitStep E ⟨g₀, f₀⟩).pairs ↔ ⟨g, f⟩ ∈ E.pairs := fun f ↦ by
      by_cases he : (⟨g₀, f₀⟩ : Σ x, F x) ∈ E.pairs
      · rw [circuitStep_pairs_of_mem he, Finset.mem_erase]
        exact and_iff_right fun hEq ↦ hg (congrArg Sigma.fst hEq)
      · rw [circuitStep_pairs_of_notMem he, Finset.mem_insert, Finset.mem_filter]
        exact ⟨Or.rec (fun hEq ↦ absurd (congrArg Sigma.fst hEq) hg) And.left,
          fun hf ↦ Or.inr ⟨hf, hg⟩⟩
    cases hopt : circuitEventToOption E g with
    | none =>
      rw [circuitEventToOption_eq_none_iff, mem_activeGates]
      simp only [hiff, ← mem_activeGates]
      exact (circuitEventToOption_eq_none_iff E g).mp hopt
    | some f => rwa [circuitEventToOption_eq_some_iff, hiff, ← circuitEventToOption_eq_some_iff]

private lemma circuitEventToOption_circuitStep_self_ne (E : CircuitEvent G F) (e : Σ g : G, F g) :
    circuitEventToOption (circuitStep E e) e.1 ≠ circuitEventToOption E e.1 := by
  rw [circuitEventToOption_circuitStep, Function.update_self]
  cases h : circuitEventToOption E e.1 with
  | none => simp
  | some f =>
    by_cases hfe : f = e.2
    · subst hfe; simp
    · simp [Ne.symm hfe]

theorem circuitStep_ne_self (E : CircuitEvent G F) (e : Σ g : G, F g) :
    circuitStep E e ≠ E :=
  fun h ↦ circuitEventToOption_circuitStep_self_ne E e
    (congrFun (congrArg circuitEventToOption h) e.1)

/-- For fixed `E`, `circuitStep E` is injective on `(gate, fault)` pairs. -/
theorem circuitStep_injective (E : CircuitEvent G F) :
    Function.Injective (circuitStep E) := by
  intro ⟨g₁, f₁⟩ ⟨g₂, f₂⟩ h
  have hopt := congrArg circuitEventToOption h
  have hg : g₁ = g₂ := by
    by_contra hne
    exact circuitEventToOption_circuitStep_self_ne E ⟨g₁, f₁⟩
      (by simpa [circuitEventToOption_circuitStep, Function.update_of_ne hne] using
        congrFun hopt g₁)
  subst hg
  have h1 := congrFun hopt g₁
  simp only [circuitEventToOption_circuitStep, Function.update_self] at h1
  split_ifs at h1 with h1eq h2eq
  · exact congrArg (Sigma.mk g₁) (Option.some.inj (h1eq.symm.trans h2eq))
  · exact congrArg (Sigma.mk g₁) (Option.some.inj h1)

/-- Involution/reversal property of `circuitStep`:
- Case 1 & Case 2.1 (`e.1 ∉ activeGates` or `e ∈ pairs`): applying `e` again returns `E`;
- Case 2.2 (`⟨e.1, h⟩ ∈ pairs`, `h ≠ e.2`): applying `⟨e.1, h⟩` returns `E`. -/
theorem circuitStep_reverse (E : CircuitEvent G F) (e : Σ g : G, F g) :
    ∃ e' : Σ g : G, F g, e'.1 = e.1 ∧ circuitStep (circuitStep E e) e' = E := by
  have hupd : ∀ f' : F e.1,
      (if (if circuitEventToOption E e.1 = some e.2 then none else some e.2) = some f'
        then none else some f') = circuitEventToOption E e.1 →
      circuitStep (circuitStep E e) ⟨e.1, f'⟩ = E := by
    intro f' hself
    ext ⟨gx, fx⟩
    rw [← circuitEventToOption_eq_some_iff, ← circuitEventToOption_eq_some_iff]
    simp only [circuitEventToOption_circuitStep]
    by_cases hx : gx = e.1
    · subst hx; rw [Function.update_self, Function.update_self, hself]
    · rw [Function.update_of_ne hx, Function.update_of_ne hx]
  cases hcur : circuitEventToOption E e.1 with
  | none => exact ⟨e, rfl, hupd e.2 (by simp [hcur])⟩
  | some h =>
    by_cases hfe : e.2 = h
    · exact ⟨e, rfl, hupd e.2 (by simp [hcur, hfe])⟩
    · exact ⟨⟨e.1, h⟩, rfl, hupd h (by simp [hcur, hfe, Ne.symm hfe])⟩

theorem circuitAccept_case1 {p : G → ℝ} {q : (g : G) → F g → ℝ}
    {E : CircuitEvent G F} {e : Σ g : G, F g} (h : e.1 ∉ E.activeGates) :
    circuitAccept p q E e = (p e.1 / (1 - p e.1)) * q e.1 e.2 :=
  ite_eq_left_iff.mpr fun hp ↦ absurd h hp

theorem circuitAccept_case2_1 {p : G → ℝ} {q : (g : G) → F g → ℝ}
    {E : CircuitEvent G F} {e : Σ g : G, F g} (h : e ∈ E.pairs) :
    circuitAccept p q E e = 1 :=
  (ite_eq_right_iff.mpr fun hn ↦ absurd (mem_activeGates.mpr ⟨e.2, h⟩) hn).trans
    (ite_eq_left_iff.mpr fun hn ↦ absurd h hn)

theorem circuitAccept_case2_2 {p : G → ℝ} {q : (g : G) → F g → ℝ}
    {E : CircuitEvent G F} {e : Σ g : G, F g}
    (hact : e.1 ∈ E.activeGates) (hnot : e ∉ E.pairs) :
    circuitAccept p q E e = q e.1 e.2 :=
  (ite_eq_right_iff.mpr fun hn ↦ absurd hact hn).trans
    (ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot)

theorem circuitMetropolisAccept_case1 {p : G → ℝ} {q : (g : G) → F g → ℝ}
    {E : CircuitEvent G F} {e : Σ g : G, F g} (h : e.1 ∉ E.activeGates) :
    circuitMetropolisAccept p q E e = min 1 ((p e.1 / (1 - p e.1)) * q e.1 e.2) :=
  ite_eq_left_iff.mpr fun hp ↦ absurd h hp

theorem circuitMetropolisAccept_case2_1 {p : G → ℝ} {q : (g : G) → F g → ℝ}
    {E : CircuitEvent G F} {e : Σ g : G, F g} (h : e ∈ E.pairs) :
    circuitMetropolisAccept p q E e = min 1 ((1 - p e.1) / (p e.1 * q e.1 e.2)) :=
  (ite_eq_right_iff.mpr fun hn ↦ absurd (mem_activeGates.mpr ⟨e.2, h⟩) hn).trans
    (ite_eq_left_iff.mpr fun hn ↦ absurd h hn)

theorem circuitMetropolisAccept_case2_2 {p : G → ℝ} {q : (g : G) → F g → ℝ}
    {E : CircuitEvent G F} {e : Σ g : G, F g}
    (hact : e.1 ∈ E.activeGates) (hnot : e ∉ E.pairs) :
    circuitMetropolisAccept p q E e = q e.1 e.2 :=
  (ite_eq_right_iff.mpr fun hn ↦ absurd hact hn).trans
    (ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot)

/-- When `(p e.1 / (1 - p e.1)) * q e.1 e.2 ≤ 1` (with `0 < p e.1 < 1` and `0 < q e.1 e.2`),
the clamped `circuitMetropolisAccept` coincides with the paper's `circuitAccept`. -/
theorem circuitMetropolisAccept_eq_circuitAccept_of_le_one
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {E : CircuitEvent G F} {e : Σ g : G, F g}
    (hp0 : 0 < p e.1) (hp1 : p e.1 < 1) (hq0 : 0 < q e.1 e.2)
    (hle : (p e.1 / (1 - p e.1)) * q e.1 e.2 ≤ 1) :
    circuitMetropolisAccept p q E e = circuitAccept p q E e := by
  by_cases h1 : e.1 ∉ E.activeGates
  · rw [circuitMetropolisAccept_case1 h1, circuitAccept_case1 h1, min_eq_right hle]
  · by_cases h2 : e ∈ E.pairs
    · rw [circuitMetropolisAccept_case2_1 h2, circuitAccept_case2_1 h2, min_eq_left]
      have h1p : 0 < 1 - p e.1 := sub_pos.mpr hp1
      rw [le_div_iff₀ (mul_pos hp0 hq0), one_mul]
      have hsimp : (p e.1 / (1 - p e.1)) * q e.1 e.2 * (1 - p e.1) = p e.1 * q e.1 e.2 := by
        field_simp [h1p.ne']
      linarith [mul_le_mul_of_nonneg_right hle h1p.le]
    · rw [circuitMetropolisAccept_case2_2 (not_not.mp h1) h2,
        circuitAccept_case2_2 (not_not.mp h1) h2]

/-- Exact single-move probability ratio (`circuits.tex:25-34`) for all three cases:
- Case 1 (`g ∉ E.activeGates`): `(1 - p g) * π(E') = p g * q g f * π(E)`;
- Case 2.1 (`⟨g, f⟩ ∈ E.pairs`): `p g * q g f * π(E') = (1 - p g) * π(E)`;
- Case 2.2 (`⟨g, h⟩ ∈ E.pairs, f ≠ h`): `q g h * π(E') = q g f * π(E)`. -/
theorem circuitProb_circuitStep_ratio [Fintype G]
    (p : G → ℝ) (q : (g : G) → F g → ℝ)
    (E : CircuitEvent G F) (g : G) (f : F g) :
    (g ∉ E.activeGates →
      (1 - p g) * circuitProb p q (circuitStep E ⟨g, f⟩) = p g * q g f * circuitProb p q E) ∧
    (⟨g, f⟩ ∈ E.pairs →
      p g * q g f * circuitProb p q (circuitStep E ⟨g, f⟩) = (1 - p g) * circuitProb p q E) ∧
    (∀ h : F g, ⟨g, h⟩ ∈ E.pairs → f ≠ h →
      q g h * circuitProb p q (circuitStep E ⟨g, f⟩) = q g f * circuitProb p q E) := by
  have hprod : ∀ w' : Option (F g),
      circuitEventToOption (circuitStep E ⟨g, f⟩) =
        Function.update (circuitEventToOption E) g w' →
      ∃ R : ℝ, circuitProb p q (circuitStep E ⟨g, f⟩) = gateOptionWeight p q g w' * R ∧
        circuitProb p q E = gateOptionWeight p q g (circuitEventToOption E g) * R := by
    intro w' hw
    refine ⟨∏ x ∈ Finset.univ.erase g, gateOptionWeight p q x (circuitEventToOption E x), ?_, ?_⟩
    · rw [circuitProb_eq_prod_option,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ g), hw, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun x hx ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    · rw [circuitProb_eq_prod_option, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ g)]
  refine ⟨fun hg_not ↦ ?_, fun hgf ↦ ?_, fun h hgh hne ↦ ?_⟩
  · have hcur := (circuitEventToOption_eq_none_iff E g).mpr hg_not
    obtain ⟨R, hR1, hR2⟩ := hprod (some f) (by rw [circuitEventToOption_circuitStep, hcur]; simp)
    rw [hR1, hR2, hcur, gateOptionWeight_some, gateOptionWeight_none]; ring
  · have hcur := (circuitEventToOption_eq_some_iff E g f).mpr hgf
    obtain ⟨R, hR1, hR2⟩ := hprod none (by rw [circuitEventToOption_circuitStep, hcur]; simp)
    rw [hR1, hR2, hcur, gateOptionWeight_none, gateOptionWeight_some]; ring
  · have hcur := (circuitEventToOption_eq_some_iff E g h).mpr hgh
    have hne_opt : circuitEventToOption E g ≠ some f :=
      fun hs ↦ hne (Option.some.inj (hcur.symm.trans hs)).symm
    obtain ⟨R, hR1, hR2⟩ :=
      hprod (some f) (by rw [circuitEventToOption_circuitStep]; simp [hne_opt])
    rw [hR1, hR2, hcur, gateOptionWeight_some, gateOptionWeight_some]; ring

end CircuitProposal

/-! ### 4. Circuit subset-sampling & low-`p` bridges (`splitting.tex:12`, `result.tex:54-59`) -/

section CircuitSubsetBridge
open scoped Asymptotics Topology
open Filter
variable {G : Type*} {F : G → Type*} [Fintype G] [DecidableEq G]

/-- Total circuit-noise failure probability over a failing collection `ℱ`. -/
@[expose] noncomputable def circuitFailureProb (p : G → ℝ) (q : (g : G) → F g → ℝ)
    (ℱ : Finset (CircuitEvent G F)) : ℝ := ∑ E ∈ ℱ, circuitProb p q E

theorem circuitFailureProb_def (p : G → ℝ) (q : (g : G) → F g → ℝ)
    (ℱ : Finset (CircuitEvent G F)) :
    circuitFailureProb p q ℱ = ∑ E ∈ ℱ, circuitProb p q E := rfl

/-- Uniform-rate factorization of `circuitProb (fun _ ↦ p) q E` into `iidFaultProb` and `q`. -/
theorem circuitProb_uniform_eq_iidFaultProb_mul (p : ℝ) (q : (g : G) → F g → ℝ)
    (E : CircuitEvent G F) :
    circuitProb (fun _ ↦ p) q E =
      iidFaultProb G p E.activeGates * ∏ e ∈ E.pairs, q e.1 e.2 := by
  rw [circuitProb_apply, prod_mul_distrib, prod_const, prod_const, card_compl,
    ← activeGates_card E, iidFaultProb_apply]; ring

/-- Summing `circuitProb (fun _ ↦ p) q E` over `E.activeGates = S` gives `iidFaultProb G p S`. -/
theorem sum_circuitProb_activeGates_eq_iidFaultProb [∀ g, Fintype (F g)]
    (p : ℝ) (q : (g : G) → F g → ℝ) (hq1 : ∀ g, ∑ f : F g, q g f = 1) (S : Finset G) :
    ∑ E : CircuitEvent G F with E.activeGates = S, circuitProb (fun _ ↦ p) q E =
      iidFaultProb G p S := by
  classical
  let mkφ (ψ : (g : S) → F g.1) (g : G) : Option (F g) :=
    if hg : g ∈ S then some (ψ ⟨g, hg⟩) else none
  have hact (ψ) : (optionToCircuitEvent (mkφ ψ)).activeGates = S := by
    ext g; simp only [mem_activeGates, mem_optionToCircuitEvent, mkφ]; split_ifs with hg
    · exact ⟨fun _ ↦ hg, fun _ ↦ ⟨ψ ⟨g, hg⟩, rfl⟩⟩
    · exact ⟨fun ⟨_, h⟩ ↦ (nomatch h), fun h ↦ absurd h hg⟩
  have hsum : ∑ E : CircuitEvent G F with E.activeGates = S, circuitProb (fun _ ↦ p) q E =
      ∑ ψ : (g : S) → F g.1, iidFaultProb G p S * ∏ g : S, q g.1 (ψ g) := by
    refine (sum_bij (fun ψ _ ↦ optionToCircuitEvent (mkφ ψ))
      (fun ψ _ ↦ mem_filter.mpr ⟨mem_univ _, hact ψ⟩)
      (fun ψ₁ _ ψ₂ _ heq ↦ funext fun ⟨g, hg⟩ ↦ ?_) (fun E hE ↦ ?_) (fun ψ _ ↦ ?_)).symm
    · have h := (mem_optionToCircuitEvent (mkφ ψ₁) ⟨g, ψ₁ ⟨g, hg⟩⟩).mpr (by simp [mkφ, hg])
      rw [heq, mem_optionToCircuitEvent] at h
      exact Option.some.inj (by simpa [mkφ, hg] using h.symm)
    · have hES : E.activeGates = S := (mem_filter.mp hE).2
      refine ⟨fun x ↦ Classical.choose (mem_activeGates.mp (by rw [hES]; exact x.2)), mem_univ _,
        CircuitEvent.ext (Finset.ext fun ⟨g, f⟩ ↦ ?_)⟩
      rw [mem_optionToCircuitEvent]; dsimp only [mkφ]; split_ifs with hg
      · have hs := Classical.choose_spec (mem_activeGates.mp (by rw [hES]; exact hg))
        exact ⟨fun hf ↦ by have := Option.some.inj hf; rwa [← this],
          fun hf ↦ congrArg some (E.unique_fault g _ f hs hf)⟩
      · exact ⟨fun h ↦ (nomatch h), fun hf ↦ absurd (hES ▸ mem_activeGates.mpr ⟨f, hf⟩) hg⟩
    · rw [circuitProb_uniform_eq_iidFaultProb_mul, hact ψ]; congr 1
      refine prod_bij (fun g _ ↦ ⟨g.1, ψ g⟩)
        (fun g _ ↦ by simp [mem_optionToCircuitEvent, mkφ, g.2])
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)) (fun e he ↦ ?_) (fun _ _ ↦ rfl)
      rw [mem_optionToCircuitEvent] at he; dsimp only [mkφ] at he; split_ifs at he with hg
      exact ⟨⟨e.1, hg⟩, mem_univ _, Sigma.ext rfl (heq_of_eq (Option.some.inj he))⟩
  rw [hsum, ← mul_sum, ← Fintype.prod_sum]; simp [hq1]

/-- Expected failing pair count under uniform rate `p` equals `|G| * p` (`result.tex:55`). -/
theorem sum_circuitProb_mul_card_eq [∀ g, Fintype (F g)]
    (p : ℝ) (q : (g : G) → F g → ℝ) (hq1 : ∀ g, ∑ f : F g, q g f = 1) :
    ∑ E : CircuitEvent G F, circuitProb (fun _ ↦ p) q E * (E.pairs.card : ℝ) =
      (Fintype.card G : ℝ) * p := by
  classical
  have hgate (g : G) : ∑ E : CircuitEvent G F, circuitProb (fun _ ↦ p) q E *
      (if (circuitEventToOption E g).isSome then (1 : ℝ) else 0) = p := by
    let wt (x : G) (o : Option (F x)) : ℝ :=
      if x = g then (if o.isSome then gateOptionWeight (fun _ ↦ p) q x o else 0)
      else gateOptionWeight (fun _ ↦ p) q x o
    rw [show (∑ E : CircuitEvent G F, circuitProb (fun _ ↦ p) q E * if (circuitEventToOption E
        g).isSome then (1 : ℝ) else 0) = ∑ E : CircuitEvent G F, ∏ x, wt x
        (circuitEventEquivPiOption E x) from sum_congr rfl fun E _ ↦ by
        simp only [circuitEventEquivPiOption_apply]
        rw [circuitProb_eq_prod_option, ← mul_prod_erase univ _ (mem_univ g),
          ← mul_prod_erase univ (fun x ↦ wt x (circuitEventToOption E x)) (mem_univ g)]
        have hrest :
            ∏ x ∈ univ.erase g, gateOptionWeight (fun _ ↦ p) q x (circuitEventToOption E x) =
              ∏ x ∈ univ.erase g, wt x (circuitEventToOption E x) :=
          prod_congr rfl fun x hx ↦ by simp [wt, ne_of_mem_erase hx]
        rw [hrest]
        dsimp only [wt]; simp only [↓reduceIte]; split_ifs <;> ring,
      Equiv.sum_comp circuitEventEquivPiOption (fun φ ↦ ∏ x, wt x (φ x)), ← Fintype.prod_sum wt,
      ← mul_prod_erase univ _ (mem_univ g),
      show ∑ o : Option (F g), wt g o = p by rw [Fintype.sum_option]; simp [wt, ← mul_sum, hq1 g],
      prod_eq_one fun x hx ↦ by
        rw [Fintype.sum_option]; simp [wt, ne_of_mem_erase hx, ← mul_sum, hq1 x], mul_one]
  have hcard (E : CircuitEvent G F) : (E.pairs.card : ℝ) =
      ∑ g : G, if (circuitEventToOption E g).isSome then (1 : ℝ) else 0 := by
    rw [← activeGates_card E]
    simp only [← mem_activeGates_iff_isSome, sum_boole, filter_mem_eq_inter, univ_inter]
  simp_rw [hcard, mul_sum]; rw [sum_comm]; simp_rw [hgate, sum_const, card_univ, nsmul_eq_mul]

/-- Scaling `circuitFailureProb (fun _ ↦ p) q ℱ = Θ(p ^ t)` as `p → 0⁺` (`splitting.tex:12`). -/
theorem circuitFailureProb_isTheta_pow [∀ g, Fintype (F g)]
    {ℱ : Finset (CircuitEvent G F)} {t : ℕ}
    (hft : ∀ E ∈ ℱ, t ≤ E.pairs.card) (hex : ∃ E₀ ∈ ℱ, E₀.pairs.card = t)
    {q : (g : G) → F g → ℝ} (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g, ∑ f : F g, q g f = 1) :
    (fun p : ℝ ↦ circuitFailureProb (fun _ ↦ p) q ℱ) =Θ[𝓝[≥] 0] (fun p : ℝ ↦ p ^ t) := by
  obtain ⟨E₀, hE₀, ht⟩ := hex
  have hIcc : Set.Icc (0 : ℝ) (1 / 2) ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE (by norm_num)
  have hnn (p) (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 ≤ circuitFailureProb (fun _ ↦ p) q ℱ :=
    sum_nonneg fun E _ ↦ circuitProb_nonneg (fun _ ↦ hp.1) (fun _ ↦ hp.2.trans (by norm_num))
      (fun g f ↦ (hq0 g f).le) E
  let q₀ : ℝ := ∏ e ∈ E₀.pairs, q e.1 e.2
  have hq₀_pos : 0 < q₀ := prod_pos fun e _ ↦ hq0 e.1 e.2
  refine ⟨Asymptotics.IsBigO.of_bound (ℱ.card : ℝ) (Eventually.mono hIcc fun p hp ↦ ?_),
    Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (Fintype.card G - t) * q₀⁻¹)
      (Eventually.mono hIcc fun p hp ↦ ?_)⟩
  · have hp1 : p ≤ 1 := hp.2.trans (by norm_num)
    rw [Real.norm_of_nonneg (hnn p hp), Real.norm_of_nonneg (pow_nonneg hp.1 t),
      circuitFailureProb_def]
    refine (sum_le_sum fun E hE ↦ ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
    rw [circuitProb_uniform_eq_iidFaultProb_mul, iidFaultProb_apply, activeGates_card]
    exact (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp1)
      _)) (prod_le_one₀ (fun e _ ↦ (hq0 e.1 e.2).le) fun e _ ↦ (single_le_sum (fun f' _ ↦
      (hq0 e.1 f').le) (mem_univ e.2)).trans_eq (hq1 e.1))).trans ((mul_le_of_le_one_right
      (pow_nonneg hp.1 _) (pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self 1 hp.1))).trans
      (pow_le_pow_of_le_one hp.1 hp1 (hft E hE)))
  · rw [Real.norm_of_nonneg (pow_nonneg hp.1 t), Real.norm_of_nonneg (hnn p hp)]
    have hge := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by norm_num) (by linarith [hp.2] : (1 / 2 : ℝ) ≤ 1 - p) (Fintype.card G - t)) hq₀_pos.le)
      (pow_nonneg hp.1 t)).trans_eq (by
        rw [circuitProb_uniform_eq_iidFaultProb_mul, iidFaultProb_apply, activeGates_card, ht]
        dsimp only [q₀]; ring) |>.trans (single_le_sum (fun E _ ↦ circuitProb_nonneg
          (fun _ ↦ hp.1) (fun _ ↦ hp.2.trans (by norm_num)) (fun g f ↦ (hq0 g f).le) E) hE₀)
    have h2 : (2 : ℝ) ^ (Fintype.card G - t) * (1 / 2 : ℝ) ^ (Fintype.card G - t) = 1 := by
      rw [← mul_pow]; norm_num
    calc p ^ t = ((2 : ℝ) ^ (Fintype.card G - t) * (1 / 2 : ℝ) ^ (Fintype.card G - t)) *
          (q₀⁻¹ * q₀) * p ^ t := by rw [h2, inv_mul_cancel₀ hq₀_pos.ne']; ring
      _ = ((2 : ℝ) ^ (Fintype.card G - t) * q₀⁻¹) *
          ((1 / 2 : ℝ) ^ (Fintype.card G - t) * q₀ * p ^ t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hge (by positivity)

/-- Conditional min-weight failure probability converges to `1` as `p → 0⁺` (`result.tex:54-59`). -/
theorem tendsto_condProb_minCard_circuit {ℱ : Finset (CircuitEvent G F)} {t : ℕ}
    (hft : ∀ E ∈ ℱ, t ≤ E.pairs.card) (hex : ∃ E₀ ∈ ℱ, E₀.pairs.card = t)
    {q : (g : G) → F g → ℝ} (hq0 : ∀ g f, 0 < q g f) :
    Tendsto (fun p : ℝ ↦ (∑ E ∈ ℱ with E.pairs.card = t, circuitProb (fun _ ↦ p) q E) /
      circuitFailureProb (fun _ ↦ p) q ℱ) (𝓝[>] 0) (𝓝 1) := by
  let ℱ_eq := ℱ.filter (fun E ↦ E.pairs.card = t)
  let ℱ_gt := ℱ.filter (fun E ↦ E.pairs.card ≠ t)
  obtain ⟨E₀, hE₀, ht₀⟩ := hex
  let Q (E : CircuitEvent G F) : ℝ := ∏ e ∈ E.pairs, q e.1 e.2
  have hQ_pos (E : CircuitEvent G F) : 0 < Q E := prod_pos fun e _ ↦ hq0 e.1 e.2
  let c : ℝ := ∑ E ∈ ℱ_eq, Q E
  have hc_pos : 0 < c := sum_pos' (fun E _ ↦ (hQ_pos E).le)
    ⟨E₀, mem_filter.mpr ⟨hE₀, ht₀⟩, hQ_pos E₀⟩
  have hcongr : (fun p : ℝ ↦ (∑ E ∈ ℱ with E.pairs.card = t, circuitProb (fun _ ↦ p) q E) /
      circuitFailureProb (fun _ ↦ p) q ℱ) =ᶠ[𝓝[>] 0]
      fun p : ℝ ↦ c / (c + ∑ E ∈ ℱ_gt, Q E * (p / (1 - p)) ^ (E.pairs.card - t)) := by
    refine Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun p hp ↦ ?_
    dsimp only
    have hw_pos : 0 < p ^ t * (1 - p) ^ (Fintype.card G - t) :=
      mul_pos (pow_pos hp.1 t) (pow_pos (sub_pos.mpr hp.2) _)
    have hterm (E) (hE : E ∈ ℱ) : circuitProb (fun _ ↦ p) q E = (p ^ t * (1 - p) ^
        (Fintype.card G - t)) * (Q E * (p / (1 - p)) ^ (E.pairs.card - t)) := by
      have hEG : E.pairs.card ≤ Fintype.card G := activeGates_card E ▸ card_le_univ _
      have htE : t ≤ E.pairs.card := hft E hE
      have hexp : Fintype.card G - t = Fintype.card G - E.pairs.card + (E.pairs.card - t) := by
        omega
      rw [circuitProb_uniform_eq_iidFaultProb_mul, iidFaultProb_apply, activeGates_card, div_pow,
        show p ^ E.pairs.card = p ^ t * p ^ (E.pairs.card - t) by
          rw [← pow_add, Nat.add_sub_of_le htE],
        show (1 - p) ^ (Fintype.card G - t) = (1 - p) ^ (Fintype.card G - E.pairs.card) *
          (1 - p) ^ (E.pairs.card - t) by rw [← pow_add, hexp]]
      dsimp only [Q]; field_simp [(pow_pos (sub_pos.mpr hp.2) (E.pairs.card - t)).ne']
    have hnum : ∑ E ∈ ℱ with E.pairs.card = t, circuitProb (fun _ ↦ p) q E = (p ^ t * (1 - p) ^
        (Fintype.card G - t)) * c := by
      rw [show c = ∑ E ∈ ℱ_eq, Q E from rfl, mul_sum]
      exact sum_congr rfl fun E hE ↦ by
        simpa [(mem_filter.mp hE).2] using hterm E (mem_filter.mp hE).1
    rw [circuitFailureProb_def, ← sum_filter_add_sum_filter_not ℱ (fun E ↦ E.pairs.card = t),
      hnum, sum_congr rfl fun E hE ↦ hterm E (mem_filter.mp hE).1, ← mul_sum, ← mul_add,
      mul_div_mul_left _ _ hw_pos.ne']
  have hM : Tendsto (fun p : ℝ ↦ (∑ E ∈ ℱ_gt, Q E) * (p / (1 - p))) (𝓝[>] 0) (𝓝 0) := by
    have hr0 : Tendsto (fun p : ℝ ↦ p / (1 - p)) (𝓝 0) (𝓝 (0 / (1 - 0))) :=
      tendsto_id.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
    rw [sub_zero, div_one] at hr0; simpa only [mul_zero] using (tendsto_const_nhds.mul
      (hr0.mono_left nhdsWithin_le_nhds) : Tendsto _ _ (𝓝 ((∑ E ∈ ℱ_gt, Q E) * 0)))
  have hI : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  have hsum : Tendsto (fun p : ℝ ↦ ∑ E ∈ ℱ_gt, Q E * (p / (1 - p)) ^ (E.pairs.card - t))
      (𝓝[>] 0) (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM
    (Eventually.mono hI fun p hp ↦ sum_nonneg fun E _ ↦ mul_nonneg (hQ_pos E).le
      (pow_nonneg (div_nonneg hp.1.le (by linarith [hp.2])) _))
    (Eventually.mono hI fun p hp ↦ (sum_le_sum fun E hE ↦ mul_le_mul_of_nonneg_left
      ((pow_le_pow_of_le_one (div_nonneg hp.1.le (by linarith [hp.2])) (div_le_one_of_le₀
        (by linarith [hp.2]) (by linarith [hp.2]))
        (by have hmem := mem_filter.mp hE; have := hft E hmem.1; omega)).trans_eq (pow_one _))
      (hQ_pos E).le).trans_eq (sum_mul _ _ _).symm)
  have h1 : Tendsto (fun p : ℝ ↦ c / (c + ∑ E ∈ ℱ_gt, Q E * (p / (1 - p)) ^ (E.pairs.card - t)))
      (𝓝[>] 0) (𝓝 (c / (c + 0))) := tendsto_const_nhds.div (tendsto_const_nhds.add hsum)
    (by linarith)
  have h1' : Tendsto (fun p : ℝ ↦ c / (c + ∑ E ∈ ℱ_gt, Q E * (p / (1 - p)) ^ (E.pairs.card - t)))
      (𝓝[>] 0) (𝓝 1) := by
    rw [add_zero, div_self hc_pos.ne'] at h1; exact h1
  exact h1'.congr' hcongr.symm

end CircuitSubsetBridge

attribute [nolint defsWithUnderscore]
  circuitEventToOption optionToCircuitEvent circuitEventEquivPiOption instFintypeCircuitEvent
  thresholdEvents gateOptionWeight literalPairProduct circuitFailureProb

end Papers.arxiv_2509_13678

