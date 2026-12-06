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

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.InformationTheory.Coding.PauliString
public import PaperLib.InformationTheory.Quantum.PauliString
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Core Definitions for Rare-Event Simulation of QEC Circuits

Shared structures and definitions for `Papers.arxiv_2509_13678` across Sections 2–5
(`splitting.tex`, `circuits.tex`, `simulation.tex`, `result.tex`) of Mayer et al.,
*Rare Event Simulation of Quantum Error-Correcting Circuits* (`arXiv:2509.13678v4`).
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2509_13678

/-! ### 1. Subset sampling & splitting definitions (`splitting.tex:12-75`) -/

/-- Independent Bernoulli probability of exactly gate subset `S` failing under rate `p`. -/
@[expose] noncomputable def iidFaultProb (G : Type*) [Fintype G] (p : ℝ) (S : Finset G) : ℝ :=
  p ^ S.card * (1 - p) ^ (Fintype.card G - S.card)

theorem iidFaultProb_def (G : Type*) [Fintype G] (p : ℝ) :
    iidFaultProb G p = fun S ↦ p ^ S.card * (1 - p) ^ (Fintype.card G - S.card) := rfl

@[simp]
theorem iidFaultProb_apply (G : Type*) [Fintype G] (p : ℝ) (S : Finset G) :
    iidFaultProb G p S = p ^ S.card * (1 - p) ^ (Fintype.card G - S.card) := rfl

/-- Total logical failure probability over a failing collection `ℱ : Finset (Finset G)`. -/
@[expose] noncomputable def failureProb (G : Type*) [Fintype G]
    (p : ℝ) (ℱ : Finset (Finset G)) : ℝ :=
  ∑ S ∈ ℱ, iidFaultProb G p S

theorem failureProb_def (G : Type*) [Fintype G] (p : ℝ) (ℱ : Finset (Finset G)) :
    failureProb G p ℱ = ∑ S ∈ ℱ, iidFaultProb G p S := rfl

/-- Conditional failure probability given `k` failing gates (`#{S ∈ ℱ | |S| = k} / C(|G|, k)`). -/
@[expose] noncomputable def condFailureProbAt (G : Type*) [Fintype G]
    (ℱ : Finset (Finset G)) (k : ℕ) : ℝ :=
  ((ℱ.filter fun S ↦ S.card = k).card : ℝ) / (Nat.choose (Fintype.card G) k : ℝ)

theorem condFailureProbAt_def (G : Type*) [Fintype G] (ℱ : Finset (Finset G)) (k : ℕ) :
    condFailureProbAt G ℱ k =
      ((ℱ.filter fun S ↦ S.card = k).card : ℝ) / (Nat.choose (Fintype.card G) k : ℝ) := rfl

/-- Splitting heuristic weight $w_i = \max(d/2, p_i \cdot G)$ (`splitting.tex:70, 75`). -/
@[expose] noncomputable def splittingWeight (d nGates : ℕ) (p : ℝ) : ℝ :=
  max ((d : ℝ) / 2) (p * (nGates : ℝ))

theorem splittingWeight_def (d nGates : ℕ) (p : ℝ) :
    splittingWeight d nGates p = max ((d : ℝ) / 2) (p * (nGates : ℝ)) := rfl

/-- Splitting-sequence step $p_{i+1} = p_i \cdot 2^{\pm 1 / \sqrt{w_i}}$ (`splitting.tex:69`). -/
@[expose] noncomputable def heuristicNextRate (d nGates : ℕ) (inc : Bool) (p : ℝ) : ℝ :=
  p * (2 : ℝ) ^ ((if inc then (1 : ℝ) else -1) / Real.sqrt (splittingWeight d nGates p))

theorem heuristicNextRate_def (d nGates : ℕ) (inc : Bool) (p : ℝ) :
    heuristicNextRate d nGates inc p =
      p * (2 : ℝ) ^ ((if inc then (1 : ℝ) else -1) / Real.sqrt (splittingWeight d nGates p)) := rfl

/-- Fault-tolerance threshold $\lceil d/2 \rceil = (d + 1) / 2$ (`splitting.tex:12, 21`). -/
@[expose] def faultThreshold (d : ℕ) : ℕ := (d + 1) / 2

theorem faultThreshold_def (d : ℕ) : faultThreshold d = (d + 1) / 2 := rfl

/-! ### 2. Conditional failing distribution & Bennett ratio (`splitting.tex:80-123`) -/

/-- Conditional probability distribution $\pi_{\mid\mathcal{F}}$ (`splitting.tex:87`). -/
@[expose] noncomputable def condDist {Ω : Type*} [DecidableEq Ω]
    (ℱ : Finset Ω) (π : Ω → ℝ) (E : Ω) : ℝ :=
  if E ∈ ℱ then π E / ∑ E' ∈ ℱ, π E' else 0

theorem condDist_def {Ω : Type*} [DecidableEq Ω] (ℱ : Finset Ω) (π : Ω → ℝ) :
    condDist ℱ π = fun E ↦ if E ∈ ℱ then π E / ∑ E' ∈ ℱ, π E' else 0 := rfl

@[simp]
theorem condDist_apply_of_mem {Ω : Type*} [DecidableEq Ω] {ℱ : Finset Ω} {π : Ω → ℝ} {E : Ω}
    (hE : E ∈ ℱ) : condDist ℱ π E = π E / ∑ E' ∈ ℱ, π E' := by
  simp [condDist_def, hE]

@[simp]
theorem condDist_apply_of_notMem {Ω : Type*} [DecidableEq Ω] {ℱ : Finset Ω} {π : Ω → ℝ} {E : Ω}
    (hE : E ∉ ℱ) : condDist ℱ π E = 0 := by
  simp [condDist_def, hE]

/-- Subtype restriction of $\pi_{\mid\mathcal{F}}$ to failing events $E \in \mathcal{F}$. -/
@[expose] noncomputable def condSubDist {Ω : Type*} (ℱ : Finset Ω) (π : Ω → ℝ) (E : ℱ) : ℝ :=
  π E.1 / ∑ E' ∈ ℱ, π E'

theorem condSubDist_def {Ω : Type*} (ℱ : Finset Ω) (π : Ω → ℝ) :
    condSubDist ℱ π = fun E : ℱ ↦ π E.1 / ∑ E' ∈ ℱ, π E' := rfl

@[simp]
theorem condSubDist_apply {Ω : Type*} (ℱ : Finset Ω) (π : Ω → ℝ) (E : ℱ) :
    condSubDist ℱ π E = π E.1 / ∑ E' ∈ ℱ, π E' := rfl

/-- Conditional expectation $\mathbb{E}_{\pi \mid \mathcal{F}}[\varphi]$ (`splitting.tex:94`). -/
@[expose] noncomputable def condExpectation {Ω : Type*} [DecidableEq Ω]
    (ℱ : Finset Ω) (π φ : Ω → ℝ) : ℝ :=
  ∑ E ∈ ℱ, condDist ℱ π E * φ E

theorem condExpectation_def {Ω : Type*} [DecidableEq Ω] (ℱ : Finset Ω) (π φ : Ω → ℝ) :
    condExpectation ℱ π φ = ∑ E ∈ ℱ, condDist ℱ π E * φ E := rfl

/-- Optimal Bennett acceptance-ratio weight $g(x) = (1 + x)^{-1}$ (`splitting.tex:103`). -/
@[expose] noncomputable def bennettOptFun (x : ℝ) : ℝ := (1 + x)⁻¹

theorem bennettOptFun_def : bennettOptFun = fun x ↦ (1 + x)⁻¹ := rfl

@[simp]
theorem bennettOptFun_apply (x : ℝ) : bennettOptFun x = (1 + x)⁻¹ := rfl

/-- Empirical average $\frac{1}{N}\sum_{j=1}^N g(C \cdot r_j)$ (`splitting.tex:109`). -/
@[expose] noncomputable def empiricalAvg {ι : Type*} [Fintype ι] (g : ℝ → ℝ) (C : ℝ)
    (r : ι → ℝ) : ℝ :=
  (∑ j : ι, g (C * r j)) / (Fintype.card ι : ℝ)

theorem empiricalAvg_def {ι : Type*} [Fintype ι] (g : ℝ → ℝ) (C : ℝ) (r : ι → ℝ) :
    empiricalAvg g C r = (∑ j : ι, g (C * r j)) / (Fintype.card ι : ℝ) := rfl

/-- Symmetric-difference proposal $E \mapsto E \oplus \{e\}$ (`splitting.tex:129`). -/
@[expose] def phenomStep {U : Type*} [DecidableEq U] (E : Finset U) (e : U) : Finset U :=
  symmDiff E {e}

theorem phenomStep_def {U : Type*} [DecidableEq U] (E : Finset U) (e : U) :
    phenomStep E e = symmDiff E {e} := rfl

/-! ### 3. Physically viable `(gate, fault)` configurations (`circuits.tex:7-25`) -/

/-- A physically viable `(gate, fault)` event containing at most one fault per gate
(`circuits.tex:7-11`). -/
@[ext]
public structure CircuitEvent (G : Type*) (F : G → Type*) where
  /-- Set of `(gate, fault)` pairs occurring in this fault configuration. -/
  pairs : Finset (Σ g : G, F g)
  unique_fault : ∀ g f₁ f₂, ⟨g, f₁⟩ ∈ pairs → ⟨g, f₂⟩ ∈ pairs → f₁ = f₂

instance instDecidableEqCircuitEvent {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] : DecidableEq (CircuitEvent G F) :=
  fun A B ↦ decidable_of_iff (A.pairs = B.pairs) CircuitEvent.ext_iff.symm

instance instMeasurableSpaceCircuitEvent {G : Type*} {F : G → Type*} :
    MeasurableSpace (CircuitEvent G F) := ⊤

instance instMeasurableSingletonClassCircuitEvent {G : Type*} {F : G → Type*} :
    MeasurableSingletonClass (CircuitEvent G F) :=
  ⟨fun _ ↦ trivial⟩

/-- Empty fault event (all gates fault-free). -/
@[expose] def emptyCircuitEvent {G : Type*} {F : G → Type*} : CircuitEvent G F where
  pairs := ∅
  unique_fault := fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)

@[simp]
theorem emptyCircuitEvent_pairs {G : Type*} {F : G → Type*} :
    (emptyCircuitEvent : CircuitEvent G F).pairs = ∅ := rfl

/-- Set of gates experiencing a fault in event `E`. -/
@[expose] def CircuitEvent.activeGates {G : Type*} {F : G → Type*} [DecidableEq G]
    (E : CircuitEvent G F) : Finset G :=
  E.pairs.image Sigma.fst

theorem CircuitEvent.activeGates_def {G : Type*} {F : G → Type*} [DecidableEq G]
    (E : CircuitEvent G F) : E.activeGates = E.pairs.image Sigma.fst := rfl

/-- Single-move `(gate, fault)` proposal (`circuits.tex:7-11`). -/
@[expose] def circuitStep {G : Type*} {F : G → Type*} [DecidableEq G] [∀ g, DecidableEq (F g)]
    (E : CircuitEvent G F) (e : Σ g : G, F g) : CircuitEvent G F where
  pairs := if e ∈ E.pairs then E.pairs.erase e
    else insert e (E.pairs.filter fun x ↦ x.1 ≠ e.1)
  unique_fault := by
    intro g f₁ f₂ h₁ h₂
    by_cases he : e ∈ E.pairs
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd he hn)] at h₁ h₂
      exact E.unique_fault g f₁ f₂ (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂)
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp he)] at h₁ h₂
      rcases Finset.mem_insert.mp h₁ with h1eq | h1f <;>
        rcases Finset.mem_insert.mp h₂ with h2eq | h2f
      · exact eq_of_heq (Sigma.mk.inj_iff.mp (h1eq.trans h2eq.symm)).2
      · exact absurd (congrArg Sigma.fst h1eq) (Finset.mem_filter.mp h2f).2
      · exact absurd (congrArg Sigma.fst h2eq) (Finset.mem_filter.mp h1f).2
      · exact E.unique_fault g f₁ f₂ (Finset.mem_filter.mp h1f).1 (Finset.mem_filter.mp h2f).1

/-- Independent circuit-noise probability of `E : CircuitEvent G F` (`circuits.tex:25`). -/
@[expose] noncomputable def circuitProb {G : Type*} {F : G → Type*} [Fintype G] [DecidableEq G]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (E : CircuitEvent G F) : ℝ :=
  (∏ e ∈ E.pairs, p e.1 * q e.1 e.2) * (∏ g ∈ E.activeGatesᶜ, (1 - p g))

theorem circuitProb_def {G : Type*} {F : G → Type*} [Fintype G] [DecidableEq G]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) : circuitProb p q = fun E : CircuitEvent G F ↦
      (∏ e ∈ E.pairs, p e.1 * q e.1 e.2) * (∏ g ∈ E.activeGatesᶜ, (1 - p g)) := rfl

@[simp] theorem circuitProb_apply {G : Type*} {F : G → Type*} [Fintype G] [DecidableEq G]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (E : CircuitEvent G F) : circuitProb p q E =
      (∏ e ∈ E.pairs, p e.1 * q e.1 e.2) * (∏ g ∈ E.activeGatesᶜ, (1 - p g)) := rfl

/-- Paper's circuit-noise acceptance formula (`circuits.tex:12-21`). -/
@[expose] noncomputable def circuitAccept {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (E : CircuitEvent G F) (e : Σ g : G, F g) : ℝ :=
  if e.1 ∉ E.activeGates then (p e.1 / (1 - p e.1)) * q e.1 e.2
  else if e ∈ E.pairs then 1
  else q e.1 e.2

theorem circuitAccept_def {G : Type*} {F : G → Type*} [DecidableEq G] [∀ g, DecidableEq (F g)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (E : CircuitEvent G F) (e : Σ g : G, F g) :
    circuitAccept p q E e = if e.1 ∉ E.activeGates then (p e.1 / (1 - p e.1)) * q e.1 e.2
      else if e ∈ E.pairs then 1 else q e.1 e.2 := rfl

/-- Clamped Metropolis-Hastings acceptance probability valid for all `0 ≤ p g < 1`. -/
@[expose] noncomputable def circuitMetropolisAccept {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (E : CircuitEvent G F) (e : Σ g : G, F g) : ℝ :=
  if e.1 ∉ E.activeGates then min 1 ((p e.1 / (1 - p e.1)) * q e.1 e.2)
  else if e ∈ E.pairs then min 1 ((1 - p e.1) / (p e.1 * q e.1 e.2))
  else q e.1 e.2

theorem circuitMetropolisAccept_def {G : Type*} {F : G → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] (p : G → ℝ) (q : (g : G) → F g → ℝ)
    (E : CircuitEvent G F) (e : Σ g : G, F g) : circuitMetropolisAccept p q E e =
      if e.1 ∉ E.activeGates then min 1 ((p e.1 / (1 - p e.1)) * q e.1 e.2)
      else if e ∈ E.pairs then min 1 ((1 - p e.1) / (p e.1 * q e.1 e.2)) else q e.1 e.2 := rfl

attribute [nolint defsWithUnderscore]
  iidFaultProb failureProb condFailureProbAt splittingWeight heuristicNextRate faultThreshold
  condDist condSubDist condExpectation bennettOptFun empiricalAvg phenomStep CircuitEvent.pairs
  instDecidableEqCircuitEvent instMeasurableSpaceCircuitEvent emptyCircuitEvent
  CircuitEvent.activeGates circuitStep circuitProb circuitAccept circuitMetropolisAccept

end Papers.arxiv_2509_13678
