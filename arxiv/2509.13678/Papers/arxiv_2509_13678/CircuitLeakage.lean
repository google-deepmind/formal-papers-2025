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

public import Papers.arxiv_2509_13678.CircuitMetropolis

/-!
# Leakage-Extended Circuit Metropolis Markov Chain

Formalizes Section 3.1 ("Extension to Leakage", `circuits.tex:39-81`) of Mayer et al.,
*Rare Event Simulation of Quantum Error-Correcting Circuits* (`arXiv:2509.13678v4`):

1. **Leakage fault-path events and distribution** (`circuits.tex:41-59`):
   `LeakageFault`, `LeakageEvent`, `leakageFaultProb`, `sum_leakageFaultProb_eq_one`,
   `leakageProb`, `sum_leakageProb_eq_one`, `isProbDist_leakageProb`, `leakageStep`.
2. **Leakage Metropolis acceptance, transition matrix, and convergence** (`circuits.tex:48-66`):
   `leakageAccept` (noting and repairing the `circuits.tex:63` `\Pr_f(\nu)` typo to
   `\Pr_f(\rho)`), `leakageMetropolisAccept`, `leakageMatrix`, `leakageMetropolisMatrix`,
   stochasticity, detailed balance, stationarity, kernel reversibility, aperiodicity, total
   variation convergence, and agreement under low-`p`.
3. **Leakage gate-addition invariance and state-space growth** (`circuits.tex:67-81`):
   `leakageMatrix_gateAddProb_eq`, `leakageMatrix_gateAddProb_ratio`,
   `leakageMatrix_gateAddProb_one_vs_M_paths`, `card_leakageTriples_ge`, `card_leakageTriples_lt`,
   `inv_card_leakageTriples_lt`, and the concrete non-vacuous `leakageMatrix_joint_witness`.

## Formalization notes

* `circuits.tex:63`: In Case 2.2 (`(f, \rho) \neq (h, \nu)`), the acceptance probability is
  printed as `\Pr_g(f) \Pr_f(\nu)` using the old path `\nu` instead of the proposed path `\rho`;
  in `leakageAccept` and `leakageMetropolisAccept`, Case 2.2 uses `q g f * r g f ρ`
  (`\Pr_g(f) \Pr_f(\rho)`), preserving detailed balance.
-/

public section

namespace Papers.arxiv_2509_13678

open scoped Papers.arxiv_2509_13678 BigOperators ENNReal Matrix NNReal Topology
open Finset Filter MeasureTheory ProbabilityTheory

/-! ### 1. Leakage fault-path events, distribution, and proposal step (`circuits.tex:41-59`) -/

section LeakageEvents

/-- Per-gate fault-and-leakage-path pair `(f, ρ)` (`circuits.tex:43-46`). -/
public abbrev LeakageFault {G : Type*} (F : G → Type*) (L : (g : G) → F g → Type*)
    (g : G) : Type _ :=
  Σ f : F g, L g f

/-- Physically viable set of `(gate, fault, path)` triples with at most one `(fault, path)` pair
per gate (`circuits.tex:43-52`). -/
public abbrev LeakageEvent (G : Type*) (F : G → Type*) (L : (g : G) → F g → Type*) :=
  CircuitEvent G (LeakageFault F L)

/-- Combined conditional probability `Pr_g(f) * Pr_f(ρ)` of fault `f` and leakage path `ρ`
given that gate `g` failed (`circuits.tex:58-59`). -/
@[expose] noncomputable def leakageFaultProb {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (g : G) (fl : LeakageFault F L g) : ℝ :=
  q g fl.1 * r g fl.1 fl.2

/-- Unapplied definitional equality for `leakageFaultProb`. -/
theorem leakageFaultProb_def {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ) :
    leakageFaultProb q r = fun g fl ↦ q g fl.1 * r g fl.1 fl.2 := rfl

/-- Applied definitional equality for `leakageFaultProb`. -/
@[simp]
theorem leakageFaultProb_apply {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (g : G) (fl : LeakageFault F L g) :
    leakageFaultProb q r g fl = q g fl.1 * r g fl.1 fl.2 := rfl

/-- Normalization of `leakageFaultProb`: when `q g` sums to `1` over faults and `r g f` sums to
`1` over leakage paths, `leakageFaultProb q r g` sums to `1` (`circuits.tex:75-77`). -/
theorem sum_leakageFaultProb_eq_one {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [∀ g, Fintype (F g)] [∀ g f, Fintype (L g f)]
    {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (hq1 : ∀ g, ∑ f : F g, q g f = 1) (hr1 : ∀ g f, ∑ ρ : L g f, r g f ρ = 1) (g : G) :
    ∑ fl : LeakageFault F L g, leakageFaultProb q r g fl = 1 := by
  rw [Fintype.sum_sigma]
  calc ∑ f : F g, ∑ ρ : L g f, leakageFaultProb q r g ⟨f, ρ⟩
      = ∑ f : F g, q g f * ∑ ρ : L g f, r g f ρ :=
        Finset.sum_congr rfl fun f _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ _ ↦ rfl
    _ = ∑ f : F g, q g f := Finset.sum_congr rfl fun f _ ↦ by rw [hr1 g f, mul_one]
    _ = 1 := hq1 g

/-- Independent circuit-with-leakage probability of `E : LeakageEvent G F L`
(`circuits.tex:43-59`). -/
@[expose] noncomputable def leakageProb {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (E : LeakageEvent G F L) : ℝ :=
  circuitProb p (leakageFaultProb q r) E

/-- Unapplied definitional equality for `leakageProb`. -/
theorem leakageProb_def {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ) :
    leakageProb p q r = circuitProb p (leakageFaultProb q r) := rfl

/-- Characterization of `leakageProb` as `circuitProb p (leakageFaultProb q r)`. -/
theorem leakageProb_eq_circuitProb {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (E : LeakageEvent G F L) :
    leakageProb p q r E = circuitProb p (leakageFaultProb q r) E := rfl

/-- Nonnegativity of `leakageProb` when `0 ≤ p g ≤ 1`, `0 ≤ q g f`, and `0 ≤ r g f ρ`. -/
theorem leakageProb_nonneg {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∀ g, p g ≤ 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hr0 : ∀ g f ρ, 0 ≤ r g f ρ)
    (E : LeakageEvent G F L) : 0 ≤ leakageProb p q r E :=
  circuitProb_nonneg (q := leakageFaultProb q r) hp0 hp1
    (fun g fl ↦ mul_nonneg (hq0 g fl.1) (hr0 g fl.1 fl.2)) E

/-- Strict positivity of `leakageProb` when `0 < p g < 1`, `0 < q g f`, and `0 < r g f ρ`. -/
theorem leakageProb_pos {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hr0 : ∀ g f ρ, 0 < r g f ρ)
    (E : LeakageEvent G F L) : 0 < leakageProb p q r E :=
  circuitProb_pos (q := leakageFaultProb q r) hp0 hp1
    (fun g fl ↦ mul_pos (hq0 g fl.1) (hr0 g fl.1 fl.2)) E

/-- Total mass of `leakageProb p q r` over all physically viable `LeakageEvent`s equals `1`. -/
theorem sum_leakageProb_eq_one {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g f, Fintype (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (hq1 : ∀ g, ∑ f : F g, q g f = 1) (hr1 : ∀ g f, ∑ ρ : L g f, r g f ρ = 1) :
    ∑ E : LeakageEvent G F L, leakageProb p q r E = 1 :=
  sum_circuitProb_eq_one p (leakageFaultProb q r) (sum_leakageFaultProb_eq_one hq1 hr1)

/-- `leakageProb p q r` is a finite probability distribution on `LeakageEvent G F L`. -/
theorem isProbDist_leakageProb {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g f, Fintype (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∀ g, p g ≤ 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g, ∑ f : F g, q g f = 1)
    (hr0 : ∀ g f ρ, 0 ≤ r g f ρ) (hr1 : ∀ g f, ∑ ρ : L g f, r g f ρ = 1) :
    IsProbDist (leakageProb p q r) :=
  isProbDist_circuitProb hp0 hp1 (fun g fl ↦ mul_nonneg (hq0 g fl.1) (hr0 g fl.1 fl.2))
    (sum_leakageFaultProb_eq_one hq1 hr1)

/-- Single-move `(gate, fault, path)` proposal mapping `E` to `E ∪ {e}` if `g` is inactive,
dropping `e` if `e ∈ E`, or replacing `(g, h, ν)` with `(g, f, ρ)` (`circuits.tex:44-52`). -/
@[expose] def leakageStep {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    (E : LeakageEvent G F L) (e : Σ g : G, LeakageFault F L g) : LeakageEvent G F L :=
  circuitStep E e

/-- Unapplied definitional equality for `leakageStep`. -/
theorem leakageStep_def {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)] :
    leakageStep (G := G) (F := F) (L := L) = circuitStep := rfl

/-- Applied definitional equality for `leakageStep`. -/
@[simp]
theorem leakageStep_apply {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    (E : LeakageEvent G F L) (e : Σ g : G, LeakageFault F L g) :
    leakageStep E e = circuitStep E e := rfl

/-- `leakageStep E e` always differs from `E`. -/
theorem leakageStep_ne_self {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    (E : LeakageEvent G F L) (e : Σ g : G, LeakageFault F L g) :
    leakageStep E e ≠ E :=
  circuitStep_ne_self E e

/-- For fixed `E`, `leakageStep E` is injective on `(gate, fault, path)` triples. -/
theorem leakageStep_injective {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    (E : LeakageEvent G F L) :
    Function.Injective (leakageStep E) :=
  circuitStep_injective E

/-- Involution/reversal property of `leakageStep` (`circuits.tex:48-52`). -/
theorem leakageStep_reverse {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    (E : LeakageEvent G F L) (e : Σ g : G, LeakageFault F L g) :
    ∃ e' : Σ g : G, LeakageFault F L g,
      e'.1 = e.1 ∧ leakageStep (leakageStep E e) e' = E :=
  circuitStep_reverse E e

/-- Case 1 (`circuits.tex:48`): for inactive `g`, `leakageStep E ⟨g, fl⟩` inserts `⟨g, fl⟩`. -/
theorem leakageStep_case1 {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    {E : LeakageEvent G F L} {g : G} {fl : LeakageFault F L g}
    (hg : g ∉ E.activeGates) :
    (leakageStep E ⟨g, fl⟩).pairs = insert ⟨g, fl⟩ E.pairs :=
  circuitStep_case1 hg

/-- Case 2.1 (`circuits.tex:50-51`): if `⟨g, fl⟩ ∈ E.pairs`, `leakageStep E ⟨g, fl⟩` drops
it. -/
theorem leakageStep_case2_1 {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    {E : LeakageEvent G F L} {g : G} {fl : LeakageFault F L g}
    (hmem : (⟨g, fl⟩ : Σ x, LeakageFault F L x) ∈ E.pairs) :
    (leakageStep E ⟨g, fl⟩).pairs = E.pairs.erase ⟨g, fl⟩ :=
  circuitStep_case2_1 hmem

/-- Case 2.1 cardinality (`circuits.tex:50-51`): dropping `⟨g, fl⟩ ∈ E.pairs` yields
`|E'| = |E| - 1`. -/
theorem card_leakageStep_case2_1 {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    {E : LeakageEvent G F L} {g : G} {fl : LeakageFault F L g}
    (hmem : (⟨g, fl⟩ : Σ x, LeakageFault F L x) ∈ E.pairs) :
    (leakageStep E ⟨g, fl⟩).pairs.card = E.pairs.card - 1 :=
  card_circuitStep_case2_1 hmem

/-- Case 2.2 (`circuits.tex:49-50`): if `⟨g, hl⟩ ∈ E.pairs` and `fl ≠ hl`, `leakageStep`
replaces `⟨g, hl⟩` with `⟨g, fl⟩`. -/
theorem leakageStep_case2_2 {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    {E : LeakageEvent G F L} {g : G} {fl hl : LeakageFault F L g}
    (hmem : (⟨g, hl⟩ : Σ x, LeakageFault F L x) ∈ E.pairs) (hne : fl ≠ hl) :
    (leakageStep E ⟨g, fl⟩).pairs = insert ⟨g, fl⟩ (E.pairs.erase ⟨g, hl⟩) :=
  circuitStep_case2_2 hmem hne

/-- Exact single-move leakage probability ratio across Cases 1, 2.1, and 2.2 (`circuits.tex:48-66`).
-/
theorem leakageProb_leakageStep_ratio {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (E : LeakageEvent G F L) (g : G) (fl : LeakageFault F L g) :
    (g ∉ E.activeGates →
      (1 - p g) * leakageProb p q r (leakageStep E ⟨g, fl⟩) =
        p g * leakageFaultProb q r g fl * leakageProb p q r E) ∧
    ((⟨g, fl⟩ : Σ x, LeakageFault F L x) ∈ E.pairs →
      p g * leakageFaultProb q r g fl * leakageProb p q r (leakageStep E ⟨g, fl⟩) =
        (1 - p g) * leakageProb p q r E) ∧
    (∀ hl : LeakageFault F L g, (⟨g, hl⟩ : Σ x, LeakageFault F L x) ∈ E.pairs → fl ≠ hl →
      leakageFaultProb q r g hl * leakageProb p q r (leakageStep E ⟨g, fl⟩) =
        leakageFaultProb q r g fl * leakageProb p q r E) :=
  circuitProb_circuitStep_ratio p (leakageFaultProb q r) E g fl

end LeakageEvents

/-! ### 2. Leakage acceptance, transition matrices, and convergence (`circuits.tex:48-66`) -/

section LeakageMetropolis

/-- Paper's leakage Metropolis acceptance formula (`circuits.tex:54-65`):
- Case 1 (`e.1 ∉ E.activeGates`): `(p g / (1 - p g)) * (q g f * r g f ρ)`;
- Case 2.1 (`e ∈ E.pairs`): `1`;
- Case 2.2 (`e.1 ∈ E.activeGates`, `e ∉ E.pairs`): `q g f * r g f ρ`.

Note (`circuits.tex:63`): the source prints Case 2.2 as `\Pr_g(f) \Pr_f(\nu)` using the old path
`\nu` rather than the proposed path `\rho`; here Case 2.2 uses the proposed path weight
`q g f * r g f ρ` (`\Pr_g(f) \Pr_f(\rho)`), preserving detailed balance. -/
@[expose] noncomputable def leakageAccept {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (E : LeakageEvent G F L) (e : Σ g : G, LeakageFault F L g) : ℝ :=
  circuitAccept p (leakageFaultProb q r) E e

/-- Unapplied definitional equality for `leakageAccept`. -/
theorem leakageAccept_def {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ) :
    leakageAccept p q r = circuitAccept p (leakageFaultProb q r) := rfl

/-- Applied definitional equality for `leakageAccept`. -/
@[simp]
theorem leakageAccept_apply {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (E : LeakageEvent G F L) (e : Σ g : G, LeakageFault F L g) :
    leakageAccept p q r E e = circuitAccept p (leakageFaultProb q r) E e := rfl

/-- Case 1 evaluation of `leakageAccept` (`circuits.tex:58`). -/
theorem leakageAccept_case1 {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    {E : LeakageEvent G F L} {e : Σ g : G, LeakageFault F L g} (h : e.1 ∉ E.activeGates) :
    leakageAccept p q r E e = (p e.1 / (1 - p e.1)) * leakageFaultProb q r e.1 e.2 :=
  circuitAccept_case1 h

/-- Case 2.1 evaluation of `leakageAccept` (`circuits.tex:62`). -/
theorem leakageAccept_case2_1 {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    {E : LeakageEvent G F L} {e : Σ g : G, LeakageFault F L g} (h : e ∈ E.pairs) :
    leakageAccept p q r E e = 1 :=
  circuitAccept_case2_1 h

/-- Case 2.2 evaluation of `leakageAccept` (`circuits.tex:63`, repairing `\Pr_f(\nu)` to
`\Pr_f(\rho)`). -/
theorem leakageAccept_case2_2 {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    {E : LeakageEvent G F L} {e : Σ g : G, LeakageFault F L g}
    (hact : e.1 ∈ E.activeGates) (hnot : e ∉ E.pairs) :
    leakageAccept p q r E e = leakageFaultProb q r e.1 e.2 :=
  circuitAccept_case2_2 hact hnot

/-- Clamped leakage Metropolis-Hastings acceptance probability matching
`min 1 (Pr(E') / Pr(E))` in Cases 1 and 2.1 (`circuits.tex:48`), and `q g f * r g f ρ` in Case 2.2
(`circuits.tex:63`, using `\Pr_f(\rho)` in place of `\Pr_f(\nu)`), valid for all
`0 < p g < 1`. -/
@[expose] noncomputable def leakageMetropolisAccept {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (E : LeakageEvent G F L) (e : Σ g : G, LeakageFault F L g) : ℝ :=
  circuitMetropolisAccept p (leakageFaultProb q r) E e

/-- Unapplied definitional equality for `leakageMetropolisAccept`. -/
theorem leakageMetropolisAccept_def {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ) :
    leakageMetropolisAccept p q r = circuitMetropolisAccept p (leakageFaultProb q r) := rfl

/-- Applied definitional equality for `leakageMetropolisAccept`. -/
@[simp]
theorem leakageMetropolisAccept_apply {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (E : LeakageEvent G F L) (e : Σ g : G, LeakageFault F L g) :
    leakageMetropolisAccept p q r E e =
      circuitMetropolisAccept p (leakageFaultProb q r) E e := rfl

/-- Case 1 evaluation of `leakageMetropolisAccept` (`circuits.tex:48`). -/
theorem leakageMetropolisAccept_case1 {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    {E : LeakageEvent G F L} {e : Σ g : G, LeakageFault F L g} (h : e.1 ∉ E.activeGates) :
    leakageMetropolisAccept p q r E e =
      min 1 ((p e.1 / (1 - p e.1)) * leakageFaultProb q r e.1 e.2) :=
  circuitMetropolisAccept_case1 h

/-- Case 2.1 evaluation of `leakageMetropolisAccept` (`circuits.tex:48`). -/
theorem leakageMetropolisAccept_case2_1 {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    {E : LeakageEvent G F L} {e : Σ g : G, LeakageFault F L g} (h : e ∈ E.pairs) :
    leakageMetropolisAccept p q r E e =
      min 1 ((1 - p e.1) / (p e.1 * leakageFaultProb q r e.1 e.2)) :=
  circuitMetropolisAccept_case2_1 h

/-- Case 2.2 evaluation of `leakageMetropolisAccept` (`circuits.tex:63`, repairing `\Pr_f(\nu)`
to `\Pr_f(\rho)`). -/
theorem leakageMetropolisAccept_case2_2 {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    {E : LeakageEvent G F L} {e : Σ g : G, LeakageFault F L g}
    (hact : e.1 ∈ E.activeGates) (hnot : e ∉ E.pairs) :
    leakageMetropolisAccept p q r E e = leakageFaultProb q r e.1 e.2 :=
  circuitMetropolisAccept_case2_2 hact hnot

/-- In Case 1 (`e.1 ∉ E.activeGates`), `leakageMetropolisAccept` equals
`min 1 (Pr(E') / Pr(E))` (`circuits.tex:48`). -/
theorem leakageMetropolisAccept_case1_eq_min_ratio {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hr0 : ∀ g f ρ, 0 < r g f ρ)
    {E : LeakageEvent G F L} {e : Σ g : G, LeakageFault F L g}
    (hg : e.1 ∉ E.activeGates) :
    leakageMetropolisAccept p q r E e =
      min 1 (leakageProb p q r (leakageStep E e) / leakageProb p q r E) := by
  cases e with | mk g fl =>
  have h1pg : (1 - p g) ≠ 0 := (sub_pos.mpr (hp1 g)).ne'
  have hprob : leakageProb p q r E ≠ 0 := (leakageProb_pos hp0 hp1 hq0 hr0 E).ne'
  have hrat := (leakageProb_leakageStep_ratio p q r E g fl).1 hg
  have hdiv : leakageProb p q r (leakageStep E ⟨g, fl⟩) / leakageProb p q r E =
      (p g / (1 - p g)) * leakageFaultProb q r g fl := by
    rw [div_eq_iff hprob]
    field_simp [h1pg]
    linarith
  rw [leakageMetropolisAccept_case1 hg, hdiv]

/-- In Case 2.1 (`e ∈ E.pairs`), `leakageMetropolisAccept` equals
`min 1 (Pr(E') / Pr(E))` (`circuits.tex:48`). -/
theorem leakageMetropolisAccept_case2_1_eq_min_ratio {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hr0 : ∀ g f ρ, 0 < r g f ρ)
    {E : LeakageEvent G F L} {e : Σ g : G, LeakageFault F L g}
    (he : e ∈ E.pairs) :
    leakageMetropolisAccept p q r E e =
      min 1 (leakageProb p q r (leakageStep E e) / leakageProb p q r E) := by
  cases e with | mk g fl =>
  have hprob : leakageProb p q r E ≠ 0 := (leakageProb_pos hp0 hp1 hq0 hr0 E).ne'
  have hfl_pos : 0 < leakageFaultProb q r g fl := mul_pos (hq0 g fl.1) (hr0 g fl.1 fl.2)
  have hden : p g * leakageFaultProb q r g fl ≠ 0 := (mul_pos (hp0 g) hfl_pos).ne'
  have hrat := (leakageProb_leakageStep_ratio p q r E g fl).2.1 he
  have hdiv : leakageProb p q r (leakageStep E ⟨g, fl⟩) / leakageProb p q r E =
      (1 - p g) / (p g * leakageFaultProb q r g fl) := by
    rw [div_eq_iff hprob, div_mul_eq_mul_div, eq_div_iff hden]
    linarith
  rw [leakageMetropolisAccept_case2_1 he, hdiv]

/-- When `(p e.1 / (1 - p e.1)) * (q e.1 e.2.1 * r e.1 e.2.1 e.2.2) ≤ 1`,
`leakageMetropolisAccept` coincides with `leakageAccept`. -/
theorem leakageMetropolisAccept_eq_leakageAccept_of_le_one {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [DecidableEq G] [∀ g, DecidableEq (F g)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    {E : LeakageEvent G F L} {e : Σ g : G, LeakageFault F L g}
    (hp0 : 0 < p e.1) (hp1 : p e.1 < 1)
    (hq0 : 0 < q e.1 e.2.1) (hr0 : 0 < r e.1 e.2.1 e.2.2)
    (hle : (p e.1 / (1 - p e.1)) * leakageFaultProb q r e.1 e.2 ≤ 1) :
    leakageMetropolisAccept p q r E e = leakageAccept p q r E e :=
  circuitMetropolisAccept_eq_circuitAccept_of_le_one hp0 hp1 (mul_pos hq0 hr0) hle

/-- Leakage Metropolis transition matrix on `↥ℱ` using `leakageAccept` (`circuits.tex:43-65`). -/
@[expose] noncomputable def leakageMatrix {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (ℱ : Finset (LeakageEvent G F L)) : Matrix ℱ ℱ ℝ :=
  circuitMatrix p (leakageFaultProb q r) ℱ

/-- Unapplied definitional equality for `leakageMatrix`. -/
theorem leakageMatrix_def {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (ℱ : Finset (LeakageEvent G F L)) :
    leakageMatrix p q r ℱ = circuitMatrix p (leakageFaultProb q r) ℱ := rfl

/-- Applied definitional equality for `leakageMatrix`. -/
@[simp]
theorem leakageMatrix_apply {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (ℱ : Finset (LeakageEvent G F L)) (E E' : ℱ) :
    leakageMatrix p q r ℱ E E' = circuitMatrix p (leakageFaultProb q r) ℱ E E' := rfl

/-- Diagonal holding probability of `leakageMatrix p q r ℱ`. -/
theorem leakageMatrix_apply_self {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (ℱ : Finset (LeakageEvent G F L)) (E : ℱ) :
    leakageMatrix p q r ℱ E E =
      1 - (Fintype.card (Σ g : G, LeakageFault F L g) : ℝ)⁻¹ *
        ∑ e : Σ g : G, LeakageFault F L g,
          if leakageStep E.1 e ∈ ℱ then leakageAccept p q r E.1 e else 0 :=
  circuitMatrix_apply_self p (leakageFaultProb q r) ℱ E

/-- Single-move off-diagonal entry of `leakageMatrix p q r ℱ`. -/
theorem leakageMatrix_apply_step {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    {ℱ : Finset (LeakageEvent G F L)} {E E' : ℱ} {e : Σ g : G, LeakageFault F L g}
    (hstep : leakageStep E.1 e = E'.1) :
    leakageMatrix p q r ℱ E E' =
      (Fintype.card (Σ g : G, LeakageFault F L g) : ℝ)⁻¹ * leakageAccept p q r E.1 e :=
  circuitMatrix_apply_step hstep

/-- Zero off-diagonal entry of `leakageMatrix` when no single move connects `E` to `E'`. -/
theorem leakageMatrix_apply_of_no_step {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    {ℱ : Finset (LeakageEvent G F L)} {E E' : ℱ} (hne : E ≠ E')
    (hno : ¬ ∃ e : Σ g : G, LeakageFault F L g, leakageStep E.1 e = E'.1) :
    leakageMatrix p q r ℱ E E' = 0 :=
  circuitMatrix_apply_of_no_step hne hno

/-- Clamped leakage Metropolis-Hastings transition matrix on `↥ℱ` valid for all
`0 < p g < 1` (`circuits.tex:48`). -/
@[expose] noncomputable def leakageMetropolisMatrix {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (ℱ : Finset (LeakageEvent G F L)) : Matrix ℱ ℱ ℝ :=
  circuitMetropolisMatrix p (leakageFaultProb q r) ℱ

/-- Unapplied definitional equality for `leakageMetropolisMatrix`. -/
theorem leakageMetropolisMatrix_def {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (ℱ : Finset (LeakageEvent G F L)) :
    leakageMetropolisMatrix p q r ℱ = circuitMetropolisMatrix p (leakageFaultProb q r) ℱ := rfl

/-- Applied definitional equality for `leakageMetropolisMatrix`. -/
@[simp]
theorem leakageMetropolisMatrix_apply {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (ℱ : Finset (LeakageEvent G F L)) (E E' : ℱ) :
    leakageMetropolisMatrix p q r ℱ E E' =
      circuitMetropolisMatrix p (leakageFaultProb q r) ℱ E E' := rfl

/-- Single-move off-diagonal entry of `leakageMetropolisMatrix p q r ℱ`. -/
theorem leakageMetropolisMatrix_apply_step {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    {ℱ : Finset (LeakageEvent G F L)} {E E' : ℱ} {e : Σ g : G, LeakageFault F L g}
    (hstep : leakageStep E.1 e = E'.1) :
    leakageMetropolisMatrix p q r ℱ E E' =
      (Fintype.card (Σ g : G, LeakageFault F L g) : ℝ)⁻¹ *
        leakageMetropolisAccept p q r E.1 e :=
  circuitMetropolisMatrix_apply_step hstep

/-- Row-stochasticity of `leakageMatrix` under `0 ≤ p g < 1`, `0 ≤ q g f ≤ 1`, `0 ≤ r g f ρ ≤ 1`,
and the Case 1 boundedness hypothesis `p g / (1 - p g) * (q g f * r g f ρ) ≤ 1`. -/
theorem isStochasticMatrix_leakageMatrix {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    [Nonempty G] [∀ g, Nonempty (F g)] [∀ g f, Nonempty (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr0 : ∀ g f ρ, 0 ≤ r g f ρ) (hr1 : ∀ g f ρ, r g f ρ ≤ 1)
    (hcase1 : ∀ g f ρ, p g / (1 - p g) * (q g f * r g f ρ) ≤ 1) :
    IsStochasticMatrix (leakageMatrix p q r ℱ) := by
  have : ∀ g, Nonempty (LeakageFault F L g) :=
    fun g ↦ ⟨⟨Classical.arbitrary (F g), Classical.arbitrary _⟩⟩
  exact isStochasticMatrix_circuitMatrix ℱ hp0 hp1
    (fun g fl ↦ mul_nonneg (hq0 g fl.1) (hr0 g fl.1 fl.2))
    (fun g fl ↦ (mul_le_of_le_one_right (hq0 g fl.1) (hr1 g fl.1 fl.2)).trans (hq1 g fl.1))
    (fun g fl ↦ hcase1 g fl.1 fl.2)

/-- Row-stochasticity of `leakageMetropolisMatrix` for all `0 < p g < 1`, `0 ≤ q g f ≤ 1`,
and `0 ≤ r g f ρ ≤ 1` (`circuits.tex:48`). -/
theorem isStochasticMatrix_leakageMetropolisMatrix {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    [Nonempty G] [∀ g, Nonempty (F g)] [∀ g f, Nonempty (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr0 : ∀ g f ρ, 0 ≤ r g f ρ) (hr1 : ∀ g f ρ, r g f ρ ≤ 1) :
    IsStochasticMatrix (leakageMetropolisMatrix p q r ℱ) := by
  have : ∀ g, Nonempty (LeakageFault F L g) :=
    fun g ↦ ⟨⟨Classical.arbitrary (F g), Classical.arbitrary _⟩⟩
  exact isStochasticMatrix_circuitMetropolisMatrix ℱ hp0 hp1
    (fun g fl ↦ mul_nonneg (hq0 g fl.1) (hr0 g fl.1 fl.2))
    (fun g fl ↦ (mul_le_of_le_one_right (hq0 g fl.1) (hr1 g fl.1 fl.2)).trans (hq1 g fl.1))

/-- **Detailed balance (`circuits.tex:66`)**: `leakageMatrix p q r ℱ` satisfies the detailed
balance equations (`IsReversibleMeasure`) with respect to `condSubDist ℱ (leakageProb p q r)`. -/
theorem isReversibleMeasure_leakageMatrix {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (r : (g : G) → (f : F g) → L g f → ℝ)
    (ℱ : Finset (LeakageEvent G F L)) (hp1 : ∀ g, p g < 1) :
    IsReversibleMeasure (leakageMatrix p q r ℱ) (condSubDist ℱ (leakageProb p q r)) :=
  isReversibleMeasure_circuitMatrix p (leakageFaultProb q r) ℱ hp1

/-- Explicit detailed-balance transition ratio `\Pr(E') / \Pr(E) = \Pr(E'|E) / \Pr(E|E')`
(`circuits.tex:66`) for any single-move leakage transition `leakageStep E.1 e = E'.1` in `ℱ`. -/
theorem leakageMatrix_detailedBalance_ratio {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hr0 : ∀ g f ρ, 0 < r g f ρ)
    {E E' : ℱ} {e : Σ g : G, LeakageFault F L g} (hstep : leakageStep E.1 e = E'.1) :
    leakageProb p q r E'.1 / leakageProb p q r E.1 =
      leakageMatrix p q r ℱ E E' / leakageMatrix p q r ℱ E' E :=
  circuitMatrix_detailedBalance_ratio ℱ hp0 hp1
    (fun g fl ↦ mul_pos (hq0 g fl.1) (hr0 g fl.1 fl.2)) hstep

/-- Detailed balance (`IsReversibleMeasure`) for the clamped `leakageMetropolisMatrix` across all
`0 < p g < 1` (`circuits.tex:48, 66`). -/
theorem isReversibleMeasure_leakageMetropolisMatrix {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hr0 : ∀ g f ρ, 0 < r g f ρ) :
    IsReversibleMeasure (leakageMetropolisMatrix p q r ℱ)
      (condSubDist ℱ (leakageProb p q r)) :=
  isReversibleMeasure_circuitMetropolisMatrix ℱ hp0 hp1
    (fun g fl ↦ mul_pos (hq0 g fl.1) (hr0 g fl.1 fl.2))

/-- Stationarity (`circuits.tex:66`): `condSubDist ℱ (leakageProb p q r)` is stationary for
`leakageMatrix p q r ℱ`. -/
theorem isStationaryMeasure_leakageMatrix {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    [Nonempty G] [∀ g, Nonempty (F g)] [∀ g f, Nonempty (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr0 : ∀ g f ρ, 0 < r g f ρ) (hr1 : ∀ g f ρ, r g f ρ ≤ 1)
    (hcase1 : ∀ g f ρ, p g / (1 - p g) * (q g f * r g f ρ) ≤ 1) :
    IsStationaryMeasure (leakageMatrix p q r ℱ) (condSubDist ℱ (leakageProb p q r)) := by
  have : ∀ g, Nonempty (LeakageFault F L g) :=
    fun g ↦ ⟨⟨Classical.arbitrary (F g), Classical.arbitrary _⟩⟩
  exact isStationaryMeasure_circuitMatrix ℱ hp0 hp1
    (fun g fl ↦ mul_pos (hq0 g fl.1) (hr0 g fl.1 fl.2))
    (fun g fl ↦ (mul_le_of_le_one_right (hq0 g fl.1).le (hr1 g fl.1 fl.2)).trans (hq1 g fl.1))
    (fun g fl ↦ hcase1 g fl.1 fl.2)

/-- Stationarity of `condSubDist ℱ (leakageProb p q r)` for the clamped
`leakageMetropolisMatrix` across all `0 < p g < 1` (`circuits.tex:48, 66`). -/
theorem isStationaryMeasure_leakageMetropolisMatrix {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    [Nonempty G] [∀ g, Nonempty (F g)] [∀ g f, Nonempty (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr0 : ∀ g f ρ, 0 < r g f ρ) (hr1 : ∀ g f ρ, r g f ρ ≤ 1) :
    IsStationaryMeasure (leakageMetropolisMatrix p q r ℱ)
      (condSubDist ℱ (leakageProb p q r)) := by
  have : ∀ g, Nonempty (LeakageFault F L g) :=
    fun g ↦ ⟨⟨Classical.arbitrary (F g), Classical.arbitrary _⟩⟩
  exact isStationaryMeasure_circuitMetropolisMatrix ℱ hp0 hp1
    (fun g fl ↦ mul_pos (hq0 g fl.1) (hr0 g fl.1 fl.2))
    (fun g fl ↦ (mul_le_of_le_one_right (hq0 g fl.1).le (hr1 g fl.1 fl.2)).trans (hq1 g fl.1))

/-- Kernel reversibility and invariance for `leakageMatrix p q r ℱ` (`circuits.tex:66`). -/
theorem isReversible_leakageKernel {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    [Nonempty G] [∀ g, Nonempty (F g)] [∀ g f, Nonempty (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L)) (hℱ : ℱ.Nonempty)
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr0 : ∀ g f ρ, 0 < r g f ρ) (hr1 : ∀ g f ρ, r g f ρ ≤ 1)
    (hcase1 : ∀ g f ρ, p g / (1 - p g) * (q g f * r g f ρ) ≤ 1) :
    let hS := isStochasticMatrix_leakageMatrix ℱ (fun g ↦ (hp0 g).le) hp1
      (fun g f ↦ (hq0 g f).le) hq1 (fun g f ρ ↦ (hr0 g f ρ).le) hr1 hcase1
    let hπ : ∀ E ∈ ℱ, 0 < leakageProb p q r E :=
      fun E _ ↦ leakageProb_pos hp0 hp1 hq0 hr0 E
    let hsum : 0 < ∑ E ∈ ℱ, leakageProb p q r E := Finset.sum_pos (fun E hE ↦ hπ E hE) hℱ
    let μ := (isProbDist_condSubDist (fun E hE ↦ (hπ E hE).le) hsum).toPMF.toMeasure
    (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hS)).IsReversible μ ∧
      (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hS)).Invariant μ := by
  have : ∀ g, Nonempty (LeakageFault F L g) :=
    fun g ↦ ⟨⟨Classical.arbitrary (F g), Classical.arbitrary _⟩⟩
  exact isReversible_circuitKernel ℱ hℱ hp0 hp1
    (fun g fl ↦ mul_pos (hq0 g fl.1) (hr0 g fl.1 fl.2))
    (fun g fl ↦ (mul_le_of_le_one_right (hq0 g fl.1).le (hr1 g fl.1 fl.2)).trans (hq1 g fl.1))
    (fun g fl ↦ hcase1 g fl.1 fl.2)

/-- Kernel reversibility and invariance for `leakageMetropolisMatrix p q r ℱ` across all
`0 < p g < 1` (`circuits.tex:48, 66`). -/
theorem isReversible_leakageMetropolisKernel {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    [Nonempty G] [∀ g, Nonempty (F g)] [∀ g f, Nonempty (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L)) (hℱ : ℱ.Nonempty)
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr0 : ∀ g f ρ, 0 < r g f ρ) (hr1 : ∀ g f ρ, r g f ρ ≤ 1) :
    let hS := isStochasticMatrix_leakageMetropolisMatrix ℱ hp0 hp1
      (fun g f ↦ (hq0 g f).le) hq1 (fun g f ρ ↦ (hr0 g f ρ).le) hr1
    let hπ : ∀ E ∈ ℱ, 0 < leakageProb p q r E :=
      fun E _ ↦ leakageProb_pos hp0 hp1 hq0 hr0 E
    let hsum : 0 < ∑ E ∈ ℱ, leakageProb p q r E := Finset.sum_pos (fun E hE ↦ hπ E hE) hℱ
    let μ := (isProbDist_condSubDist (fun E hE ↦ (hπ E hE).le) hsum).toPMF.toMeasure
    (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hS)).IsReversible μ ∧
      (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hS)).Invariant μ := by
  intro hS hπ hsum μ
  have hrev :
      (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hS)).IsReversible μ := by
    rw [Matrix.rowStochastic.isReversible_toKernel_iff_isSymm_diagonal_mul,
      ← isReversibleMeasure_iff_isSymm_diagonal_mul]
    intro E E'
    have hprob := isProbDist_condSubDist (fun X hX ↦ (hπ X hX).le) hsum
    have hval (X : ℱ) : ((μ {X}).toNNReal : ℝ) = condSubDist ℱ (leakageProb p q r) X := by
      simp only [μ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        IsProbDist.toPMF_apply]
      rw [show (ENNReal.ofReal (condSubDist ℱ (leakageProb p q r) X)).toNNReal =
          Real.toNNReal (condSubDist ℱ (leakageProb p q r) X) from rfl,
        Real.coe_toNNReal _ (hprob.nonneg X)]
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, IsStochasticMatrix.coe_toRowStochastic_apply, hval]
    exact isReversibleMeasure_leakageMetropolisMatrix ℱ hp0 hp1 hq0 hr0 E E'
  exact ⟨hrev, hrev.invariant⟩

/-- If `ℱ` is connected under single-move `leakageStep` transitions, then
`leakageMatrix p q r ℱ` is irreducible (`circuits.tex:43-66`). -/
theorem isIrreducible_leakageMatrix_of_stepConnected {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    [Nonempty G] [∀ g, Nonempty (F g)] [∀ g f, Nonempty (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr0 : ∀ g f ρ, 0 < r g f ρ) (hr1 : ∀ g f ρ, r g f ρ ≤ 1)
    (hcase1 : ∀ g f ρ, p g / (1 - p g) * (q g f * r g f ρ) ≤ 1)
    (hconn : ∀ A B : ℱ,
      Relation.ReflTransGen
        (fun X Y : ℱ ↦ ∃ e : Σ g : G, LeakageFault F L g, leakageStep X.1 e = Y.1) A B) :
    (leakageMatrix p q r ℱ).IsIrreducible := by
  have : ∀ g, Nonempty (LeakageFault F L g) :=
    fun g ↦ ⟨⟨Classical.arbitrary (F g), Classical.arbitrary _⟩⟩
  exact isIrreducible_circuitMatrix_of_stepConnected ℱ hp0 hp1
    (fun g fl ↦ mul_pos (hq0 g fl.1) (hr0 g fl.1 fl.2))
    (fun g fl ↦ (mul_le_of_le_one_right (hq0 g fl.1).le (hr1 g fl.1 fl.2)).trans (hq1 g fl.1))
    (fun g fl ↦ hcase1 g fl.1 fl.2) hconn

/-- **Positive QEC holding probability for leakage chains**: if `ℱ` is nonempty and
`emptyCircuitEvent ∉ ℱ`, then a minimum-cardinality failing event `E₀ ∈ ℱ` has positive holding
probability `0 < leakageMatrix p q r ℱ E₀ E₀`. -/
theorem exists_pos_self_leakageMatrix_of_notMem_empty {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr1 : ∀ g f ρ, r g f ρ ≤ 1)
    (hcase1 : ∀ g f ρ, p g / (1 - p g) * (q g f * r g f ρ) ≤ 1)
    (hℱ : ℱ.Nonempty) (hnot : emptyCircuitEvent ∉ ℱ) :
    ∃ E₀ : ℱ, 0 < leakageMatrix p q r ℱ E₀ E₀ :=
  exists_pos_self_circuitMatrix_of_notMem_empty ℱ
    (fun g fl ↦ (mul_le_of_le_one_right (hq0 g fl.1) (hr1 g fl.1 fl.2)).trans (hq1 g fl.1))
    (fun g fl ↦ hcase1 g fl.1 fl.2) hℱ hnot

/-- **Aperiodicity and primitivity for `leakageMatrix`**: if `leakageMatrix p q r ℱ` is
irreducible and some state `E₀ : ℱ` has positive holding probability `0 < P E₀ E₀`, then `P` is
aperiodic and primitive. -/
theorem isAperiodic_leakageMatrix_of_pos_self {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    [Nonempty G] [∀ g, Nonempty (F g)] [∀ g f, Nonempty (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr0 : ∀ g f ρ, 0 ≤ r g f ρ) (hr1 : ∀ g f ρ, r g f ρ ≤ 1)
    (hcase1 : ∀ g f ρ, p g / (1 - p g) * (q g f * r g f ρ) ≤ 1)
    (hirr : (leakageMatrix p q r ℱ).IsIrreducible)
    (E₀ : ℱ) (hself : 0 < leakageMatrix p q r ℱ E₀ E₀) :
    (leakageMatrix p q r ℱ).IsAperiodic ∧ (leakageMatrix p q r ℱ).IsPrimitive := by
  have : ∀ g, Nonempty (LeakageFault F L g) :=
    fun g ↦ ⟨⟨Classical.arbitrary (F g), Classical.arbitrary _⟩⟩
  exact isAperiodic_circuitMatrix_of_pos_self ℱ hp0 hp1
    (fun g fl ↦ mul_nonneg (hq0 g fl.1) (hr0 g fl.1 fl.2))
    (fun g fl ↦ (mul_le_of_le_one_right (hq0 g fl.1) (hr1 g fl.1 fl.2)).trans (hq1 g fl.1))
    (fun g fl ↦ hcase1 g fl.1 fl.2) hirr E₀ hself

/-- **Aperiodicity and primitivity for QEC failing sets** (`circuits.tex:43-66`): if
`leakageMatrix p q r ℱ` is irreducible, `ℱ` is nonempty, and `emptyCircuitEvent ∉ ℱ`, then
`leakageMatrix p q r ℱ` is aperiodic and primitive. -/
theorem isAperiodic_leakageMatrix_of_notMem_empty {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    [Nonempty G] [∀ g, Nonempty (F g)] [∀ g f, Nonempty (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr0 : ∀ g f ρ, 0 ≤ r g f ρ) (hr1 : ∀ g f ρ, r g f ρ ≤ 1)
    (hcase1 : ∀ g f ρ, p g / (1 - p g) * (q g f * r g f ρ) ≤ 1)
    (hirr : (leakageMatrix p q r ℱ).IsIrreducible)
    (hℱ : ℱ.Nonempty) (hnot : emptyCircuitEvent ∉ ℱ) :
    (leakageMatrix p q r ℱ).IsAperiodic ∧ (leakageMatrix p q r ℱ).IsPrimitive := by
  obtain ⟨E₀, hself⟩ :=
    exists_pos_self_leakageMatrix_of_notMem_empty ℱ hq0 hq1 hr1 hcase1 hℱ hnot
  exact isAperiodic_leakageMatrix_of_pos_self ℱ hp0 hp1 hq0 hq1 hr0 hr1 hcase1 hirr E₀ hself

/-- **Aperiodicity and primitivity for `leakageMetropolisMatrix`**: if
`leakageMetropolisMatrix p q r ℱ` is irreducible and some state `E₀ : ℱ` has positive holding
probability `0 < P E₀ E₀`, then `P` is aperiodic and primitive. -/
theorem isAperiodic_leakageMetropolisMatrix_of_pos_self {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    [Nonempty G] [∀ g, Nonempty (F g)] [∀ g f, Nonempty (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 ≤ q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr0 : ∀ g f ρ, 0 ≤ r g f ρ) (hr1 : ∀ g f ρ, r g f ρ ≤ 1)
    (hirr : (leakageMetropolisMatrix p q r ℱ).IsIrreducible)
    (E₀ : ℱ) (hself : 0 < leakageMetropolisMatrix p q r ℱ E₀ E₀) :
    (leakageMetropolisMatrix p q r ℱ).IsAperiodic ∧
      (leakageMetropolisMatrix p q r ℱ).IsPrimitive := by
  let P := leakageMetropolisMatrix p q r ℱ
  have hS := isStochasticMatrix_leakageMetropolisMatrix ℱ hp0 hp1 hq0 hq1 hr0 hr1
  have hdiag : ∀ k : ℕ, 0 < (P ^ k) E₀ E₀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun D _ ↦ mul_nonneg ((hS.pow k).nonneg E₀ D) (hS.nonneg D E₀))
        ⟨E₀, Finset.mem_univ E₀, mul_pos ih hself⟩
  have hap : P.IsAperiodic := by
    rw [Matrix.isAperiodic_iff]
    intro E
    obtain ⟨m, _, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hS.nonneg).mp hirr E E₀
    obtain ⟨n, _, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hS.nonneg).mp hirr E₀ E
    refine ⟨m + n, fun k hk ↦ ?_⟩
    rw [show k = m + (k - m - n + n) by omega, pow_add, Matrix.mul_apply]
    refine Finset.sum_pos' (fun D _ ↦
        mul_nonneg ((hS.pow m).nonneg E D) ((hS.pow (k - m - n + n)).nonneg D E))
      ⟨E₀, Finset.mem_univ E₀, mul_pos hm ?_⟩
    rw [pow_add, Matrix.mul_apply]
    exact Finset.sum_pos' (fun D _ ↦
        mul_nonneg ((hS.pow (k - m - n)).nonneg E₀ D) ((hS.pow n).nonneg D E))
      ⟨E₀, Finset.mem_univ E₀, mul_pos (hdiag (k - m - n)) hn⟩
  exact ⟨hap, (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hirr, hap⟩⟩

/-- **Total variation convergence of `leakageMatrix`**: if `leakageMatrix p q r ℱ` is
irreducible and some state `E₀ : ℱ` has positive holding probability, then
`leakageMatrix p q r ℱ` converges in total variation distance to
`condSubDist ℱ (leakageProb p q r)`. -/
theorem tendsto_maxTvDist_leakageMatrix_of_pos_self {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    [Nonempty G] [∀ g, Nonempty (F g)] [∀ g f, Nonempty (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr0 : ∀ g f ρ, 0 < r g f ρ) (hr1 : ∀ g f ρ, r g f ρ ≤ 1)
    (hcase1 : ∀ g f ρ, p g / (1 - p g) * (q g f * r g f ρ) ≤ 1)
    (hirr : (leakageMatrix p q r ℱ).IsIrreducible)
    (E₀ : ℱ) (hself : 0 < leakageMatrix p q r ℱ E₀ E₀) :
    Tendsto ((leakageMatrix p q r ℱ).maxTvDist (condSubDist ℱ (leakageProb p q r)))
      atTop (𝓝 0) := by
  have hS := isStochasticMatrix_leakageMatrix ℱ (fun g ↦ (hp0 g).le) hp1
    (fun g f ↦ (hq0 g f).le) hq1 (fun g f ρ ↦ (hr0 g f ρ).le) hr1 hcase1
  have hprim := (isAperiodic_leakageMatrix_of_pos_self ℱ (fun g ↦ (hp0 g).le) hp1
    (fun g f ↦ (hq0 g f).le) hq1 (fun g f ρ ↦ (hr0 g f ρ).le) hr1 hcase1 hirr E₀ hself).2
  have hstat := isStationaryMeasure_leakageMatrix ℱ hp0 hp1 hq0 hq1 hr0 hr1 hcase1
  have hπ : ∀ E ∈ ℱ, 0 < leakageProb p q r E := fun E _ ↦ leakageProb_pos hp0 hp1 hq0 hr0 E
  have hsum : 0 < ∑ E ∈ ℱ, leakageProb p q r E := Finset.sum_pos (fun E hE ↦ hπ E hE) ⟨E₀.1, E₀.2⟩
  have hprob := isProbDist_condSubDist (fun E hE ↦ (hπ E hE).le) hsum
  exact hprim.tendsto_maxTvDist hS hstat hprob

/-- **Total variation convergence for QEC failing sets**: if `leakageMatrix p q r ℱ` is
irreducible, `ℱ` is nonempty, and `emptyCircuitEvent ∉ ℱ`, then `leakageMatrix p q r ℱ`
converges in total variation distance to `condSubDist ℱ (leakageProb p q r)`. -/
theorem tendsto_maxTvDist_leakageMatrix_of_notMem_empty {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    [Nonempty G] [∀ g, Nonempty (F g)] [∀ g f, Nonempty (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr0 : ∀ g f ρ, 0 < r g f ρ) (hr1 : ∀ g f ρ, r g f ρ ≤ 1)
    (hcase1 : ∀ g f ρ, p g / (1 - p g) * (q g f * r g f ρ) ≤ 1)
    (hirr : (leakageMatrix p q r ℱ).IsIrreducible)
    (hℱ : ℱ.Nonempty) (hnot : emptyCircuitEvent ∉ ℱ) :
    Tendsto ((leakageMatrix p q r ℱ).maxTvDist (condSubDist ℱ (leakageProb p q r)))
      atTop (𝓝 0) := by
  obtain ⟨E₀, hself⟩ := exists_pos_self_leakageMatrix_of_notMem_empty ℱ
    (fun g f ↦ (hq0 g f).le) hq1 hr1 hcase1 hℱ hnot
  exact tendsto_maxTvDist_leakageMatrix_of_pos_self ℱ hp0 hp1 hq0 hq1 hr0 hr1 hcase1
    hirr E₀ hself

/-- **Total variation convergence of `leakageMetropolisMatrix`**: if
`leakageMetropolisMatrix p q r ℱ` is irreducible and some state `E₀ : ℱ` has positive holding
probability, then `leakageMetropolisMatrix p q r ℱ` converges in total variation distance to
`condSubDist ℱ (leakageProb p q r)`. -/
theorem tendsto_maxTvDist_leakageMetropolisMatrix_of_pos_self {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    [Nonempty G] [∀ g, Nonempty (F g)] [∀ g f, Nonempty (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr0 : ∀ g f ρ, 0 < r g f ρ) (hr1 : ∀ g f ρ, r g f ρ ≤ 1)
    (hirr : (leakageMetropolisMatrix p q r ℱ).IsIrreducible)
    (E₀ : ℱ) (hself : 0 < leakageMetropolisMatrix p q r ℱ E₀ E₀) :
    Tendsto ((leakageMetropolisMatrix p q r ℱ).maxTvDist (condSubDist ℱ (leakageProb p q r)))
      atTop (𝓝 0) := by
  have hS := isStochasticMatrix_leakageMetropolisMatrix ℱ hp0 hp1
    (fun g f ↦ (hq0 g f).le) hq1 (fun g f ρ ↦ (hr0 g f ρ).le) hr1
  have hprim := (isAperiodic_leakageMetropolisMatrix_of_pos_self ℱ hp0 hp1
    (fun g f ↦ (hq0 g f).le) hq1 (fun g f ρ ↦ (hr0 g f ρ).le) hr1 hirr E₀ hself).2
  have hstat := isStationaryMeasure_leakageMetropolisMatrix ℱ hp0 hp1 hq0 hq1 hr0 hr1
  have hπ : ∀ E ∈ ℱ, 0 < leakageProb p q r E := fun E _ ↦ leakageProb_pos hp0 hp1 hq0 hr0 E
  have hsum : 0 < ∑ E ∈ ℱ, leakageProb p q r E := Finset.sum_pos (fun E hE ↦ hπ E hE) ⟨E₀.1, E₀.2⟩
  have hprob := isProbDist_condSubDist (fun E hE ↦ (hπ E hE).le) hsum
  exact hprim.tendsto_maxTvDist hS hstat hprob

/-- When `(p g / (1 - p g)) * (q g f * r g f ρ) ≤ 1` for all `g, f, ρ`,
`leakageMetropolisMatrix` coincides entrywise with `leakageMatrix`. -/
theorem leakageMetropolisMatrix_eq_leakageMatrix_of_le_one {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hr0 : ∀ g f ρ, 0 < r g f ρ)
    (hcase1 : ∀ g f ρ, p g / (1 - p g) * (q g f * r g f ρ) ≤ 1) :
    leakageMetropolisMatrix p q r ℱ = leakageMatrix p q r ℱ :=
  circuitMetropolisMatrix_eq_circuitMatrix_of_le_one ℱ hp0 hp1
    (fun g fl ↦ mul_pos (hq0 g fl.1) (hr0 g fl.1 fl.2))
    (fun g fl ↦ hcase1 g fl.1 fl.2)

/-- Agreement under low-`p`: whenever `0 < p g ≤ 1 / 2`, `0 < q g f ≤ 1`, and `0 < r g f ρ ≤ 1`,
`leakageMetropolisMatrix p q r ℱ` coincides entrywise with `leakageMatrix p q r ℱ`. -/
theorem leakageMetropolisMatrix_eq_leakageMatrix_of_le_half {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    (ℱ : Finset (LeakageEvent G F L))
    (hp0 : ∀ g, 0 < p g) (hp_half : ∀ g, p g ≤ 1 / 2)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hr0 : ∀ g f ρ, 0 < r g f ρ) (hr1 : ∀ g f ρ, r g f ρ ≤ 1) :
    leakageMetropolisMatrix p q r ℱ = leakageMatrix p q r ℱ := by
  refine leakageMetropolisMatrix_eq_leakageMatrix_of_le_one ℱ hp0
    (fun g ↦ (hp_half g).trans_lt (by norm_num)) hq0 hr0 fun g f ρ ↦ ?_
  have hp1g : 0 < 1 - p g := by linarith [hp_half g]
  have hfrac : p g / (1 - p g) ≤ 1 := (div_le_one hp1g).mpr (by linarith [hp_half g])
  have hqr : q g f * r g f ρ ≤ 1 :=
    (mul_le_of_le_one_right (hq0 g f).le (hr1 g f ρ)).trans (hq1 g f)
  exact (mul_le_of_le_one_right (div_nonneg (hp0 g).le hp1g.le) hqr).trans hfrac

end LeakageMetropolis

/-! ### 3. Gate-addition invariance, state-space growth, and witness (`circuits.tex:67-81`) -/

section LeakageInvariance

/-- Total probability of adding gate `g` to a malignant set `E` not containing `g`
(`circuits.tex:70-80`): summing over all `(f, ρ) : LeakageFault F L g` cancels
`\sum_f \sum_ρ Pr_g(f) Pr_f(ρ) = 1`, leaving `(1 / N) * (Pr(g) / (1 - Pr(g)))` where `N` is the
total number of `(gate, fault, path)` triples. -/
theorem leakageMatrix_gateAddProb_eq {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    {ℱ : Finset (LeakageEvent G F L)} (E : ℱ) (g : G)
    (hg : g ∉ E.1.activeGates)
    (hmem : ∀ fl : LeakageFault F L g, leakageStep E.1 ⟨g, fl⟩ ∈ ℱ)
    (hq1 : ∑ f : F g, q g f = 1) (hr1 : ∀ f : F g, ∑ ρ : L g f, r g f ρ = 1) :
    (∑ fl : LeakageFault F L g,
      leakageMatrix p q r ℱ E ⟨leakageStep E.1 ⟨g, fl⟩, hmem fl⟩) =
      (Fintype.card (Σ x : G, LeakageFault F L x) : ℝ)⁻¹ * (p g / (1 - p g)) := by
  have hsum_fl : ∑ fl : LeakageFault F L g, leakageFaultProb q r g fl = 1 := by
    rw [Fintype.sum_sigma]
    calc ∑ f : F g, ∑ ρ : L g f, leakageFaultProb q r g ⟨f, ρ⟩
        = ∑ f : F g, q g f * ∑ ρ : L g f, r g f ρ :=
          Finset.sum_congr rfl fun f _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ _ ↦ rfl
      _ = ∑ f : F g, q g f := Finset.sum_congr rfl fun f _ ↦ by rw [hr1 f, mul_one]
      _ = 1 := hq1
  have hterm (fl : LeakageFault F L g) :
      leakageMatrix p q r ℱ E ⟨leakageStep E.1 ⟨g, fl⟩, hmem fl⟩ =
        (Fintype.card (Σ x : G, LeakageFault F L x) : ℝ)⁻¹ *
          ((p g / (1 - p g)) * leakageFaultProb q r g fl) := by
    rw [leakageMatrix_apply_step (e := ⟨g, fl⟩) rfl, leakageAccept_case1 hg]
  calc ∑ fl : LeakageFault F L g,
        leakageMatrix p q r ℱ E ⟨leakageStep E.1 ⟨g, fl⟩, hmem fl⟩
      = ∑ fl : LeakageFault F L g,
          (Fintype.card (Σ x : G, LeakageFault F L x) : ℝ)⁻¹ *
            ((p g / (1 - p g)) * leakageFaultProb q r g fl) :=
        Finset.sum_congr rfl fun fl _ ↦ hterm fl
    _ = (Fintype.card (Σ x : G, LeakageFault F L x) : ℝ)⁻¹ *
          ((p g / (1 - p g)) * ∑ fl : LeakageFault F L g, leakageFaultProb q r g fl) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = (Fintype.card (Σ x : G, LeakageFault F L x) : ℝ)⁻¹ * (p g / (1 - p g)) := by
        rw [hsum_fl, mul_one]

/-- Gate-addition probability ratio (`circuits.tex:70-81`): the ratio of total probabilities of
adding gate `g₁` (to `E₁` inactive at `g₁`) versus gate `g₂` (to `E₂` inactive at `g₂`) equals
`(p g₁ / (1 - p g₁)) / (p g₂ / (1 - p g₂))`, remaining unperturbed by leakage-path
multiplicities. -/
theorem leakageMatrix_gateAddProb_ratio {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    {ℱ : Finset (LeakageEvent G F L)} (E₁ E₂ : ℱ) (g₁ g₂ : G)
    (hg₁ : g₁ ∉ E₁.1.activeGates) (hg₂ : g₂ ∉ E₂.1.activeGates)
    (hmem₁ : ∀ fl : LeakageFault F L g₁, leakageStep E₁.1 ⟨g₁, fl⟩ ∈ ℱ)
    (hmem₂ : ∀ fl : LeakageFault F L g₂, leakageStep E₂.1 ⟨g₂, fl⟩ ∈ ℱ)
    (hq₁ : ∑ f : F g₁, q g₁ f = 1) (hr₁ : ∀ f : F g₁, ∑ ρ : L g₁ f, r g₁ f ρ = 1)
    (hq₂ : ∑ f : F g₂, q g₂ f = 1) (hr₂ : ∀ f : F g₂, ∑ ρ : L g₂ f, r g₂ f ρ = 1) :
    (∑ fl : LeakageFault F L g₁,
      leakageMatrix p q r ℱ E₁ ⟨leakageStep E₁.1 ⟨g₁, fl⟩, hmem₁ fl⟩) /
    (∑ fl : LeakageFault F L g₂,
      leakageMatrix p q r ℱ E₂ ⟨leakageStep E₂.1 ⟨g₂, fl⟩, hmem₂ fl⟩) =
      (p g₁ / (1 - p g₁)) / (p g₂ / (1 - p g₂)) := by
  rw [leakageMatrix_gateAddProb_eq E₁ g₁ hg₁ hmem₁ hq₁ hr₁,
    leakageMatrix_gateAddProb_eq E₂ g₂ hg₂ hmem₂ hq₂ hr₂]
  have hne₂ : Nonempty (LeakageFault F L g₂) := by
    by_contra hemp
    have hzero : ∑ fl : LeakageFault F L g₂, leakageFaultProb q r g₂ fl = 0 :=
      Finset.sum_eq_zero fun fl _ ↦ False.elim (hemp ⟨fl⟩)
    have hone : ∑ fl : LeakageFault F L g₂, leakageFaultProb q r g₂ fl = 1 := by
      rw [Fintype.sum_sigma]
      calc ∑ f : F g₂, ∑ ρ : L g₂ f, leakageFaultProb q r g₂ ⟨f, ρ⟩
          = ∑ f : F g₂, q g₂ f * ∑ ρ : L g₂ f, r g₂ f ρ :=
            Finset.sum_congr rfl fun f _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ _ ↦ rfl
        _ = ∑ f : F g₂, q g₂ f := Finset.sum_congr rfl fun f _ ↦ by rw [hr₂ f, mul_one]
        _ = 1 := hq₂
    linarith
  have hNpos : (0 : ℝ) < Fintype.card (Σ x : G, LeakageFault F L x) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨g₂, Classical.arbitrary _⟩⟩)
  exact mul_div_mul_left _ _ (inv_ne_zero hNpos.ne')

/-- Single-fault `1` vs `M` leakage-path comparison (`circuits.tex:69-81`): when gate `g₁` has
one fault and one (empty) path (`|F g₁| = 1`, `∀ f, |L g₁ f| = 1`) while gate `g₂` has one fault
and `M` leakage paths (`|F g₂| = 1`, `∀ f, |L g₂ f| = M`), the proposal triple multiplicities
are `1` versus `M`, yet the Metropolis addition probabilities equal
`(1 / N) * (Pr(g₁) / (1 - Pr(g₁)))` and `(1 / N) * (Pr(g₂) / (1 - Pr(g₂)))`, keeping their
selection ratio unperturbed. -/
theorem leakageMatrix_gateAddProb_one_vs_M_paths {G : Type*} {F : G → Type*}
    {L : (g : G) → F g → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    [∀ g f, Fintype (L g f)] [∀ g f, DecidableEq (L g f)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {r : (g : G) → (f : F g) → L g f → ℝ}
    {ℱ : Finset (LeakageEvent G F L)} (E₁ E₂ : ℱ) (g₁ g₂ : G) (M : ℕ)
    (hF₁ : Fintype.card (F g₁) = 1) (hL₁ : ∀ f : F g₁, Fintype.card (L g₁ f) = 1)
    (hF₂ : Fintype.card (F g₂) = 1) (hL₂ : ∀ f : F g₂, Fintype.card (L g₂ f) = M)
    (hg₁ : g₁ ∉ E₁.1.activeGates) (hg₂ : g₂ ∉ E₂.1.activeGates)
    (hmem₁ : ∀ fl : LeakageFault F L g₁, leakageStep E₁.1 ⟨g₁, fl⟩ ∈ ℱ)
    (hmem₂ : ∀ fl : LeakageFault F L g₂, leakageStep E₂.1 ⟨g₂, fl⟩ ∈ ℱ)
    (hq₁ : ∑ f : F g₁, q g₁ f = 1) (hr₁ : ∀ f : F g₁, ∑ ρ : L g₁ f, r g₁ f ρ = 1)
    (hq₂ : ∑ f : F g₂, q g₂ f = 1) (hr₂ : ∀ f : F g₂, ∑ ρ : L g₂ f, r g₂ f ρ = 1) :
    let N : ℕ := Fintype.card (Σ x : G, LeakageFault F L x)
    Fintype.card (LeakageFault F L g₁) = 1 ∧
      Fintype.card (LeakageFault F L g₂) = M ∧
      (∑ fl : LeakageFault F L g₁,
        leakageMatrix p q r ℱ E₁ ⟨leakageStep E₁.1 ⟨g₁, fl⟩, hmem₁ fl⟩) =
        (N : ℝ)⁻¹ * (p g₁ / (1 - p g₁)) ∧
      (∑ fl : LeakageFault F L g₂,
        leakageMatrix p q r ℱ E₂ ⟨leakageStep E₂.1 ⟨g₂, fl⟩, hmem₂ fl⟩) =
        (N : ℝ)⁻¹ * (p g₂ / (1 - p g₂)) ∧
      (∑ fl : LeakageFault F L g₁,
        leakageMatrix p q r ℱ E₁ ⟨leakageStep E₁.1 ⟨g₁, fl⟩, hmem₁ fl⟩) /
      (∑ fl : LeakageFault F L g₂,
        leakageMatrix p q r ℱ E₂ ⟨leakageStep E₂.1 ⟨g₂, fl⟩, hmem₂ fl⟩) =
        (p g₁ / (1 - p g₁)) / (p g₂ / (1 - p g₂)) := by
  intro N
  have hcard₁ : Fintype.card (LeakageFault F L g₁) = 1 := by
    rw [Fintype.card_sigma]
    calc ∑ f : F g₁, Fintype.card (L g₁ f) = ∑ _f : F g₁, 1 :=
          Finset.sum_congr rfl fun f _ ↦ hL₁ f
      _ = Fintype.card (F g₁) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ = 1 := hF₁
  have hcard₂ : Fintype.card (LeakageFault F L g₂) = M := by
    rw [Fintype.card_sigma]
    calc ∑ f : F g₂, Fintype.card (L g₂ f) = ∑ _f : F g₂, M :=
          Finset.sum_congr rfl fun f _ ↦ hL₂ f
      _ = Fintype.card (F g₂) * M := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = M := by rw [hF₂, one_mul]
  exact ⟨hcard₁, hcard₂,
    leakageMatrix_gateAddProb_eq E₁ g₁ hg₁ hmem₁ hq₁ hr₁,
    leakageMatrix_gateAddProb_eq E₂ g₂ hg₂ hmem₂ hq₂ hr₂,
    leakageMatrix_gateAddProb_ratio E₁ E₂ g₁ g₂ hg₁ hg₂ hmem₁ hmem₂ hq₁ hr₁ hq₂ hr₂⟩

/-- Adding leakage paths never decreases the proposal state space cardinality
(`circuits.tex:81`): when every `(gate, fault)` pair admits at least one path (e.g. an empty
path for pure Pauli faults), `|Σ g, F g| ≤ |Σ g, LeakageFault F L g|`. -/
theorem card_leakageTriples_ge {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [∀ g, Fintype (F g)] [∀ g f, Fintype (L g f)]
    [∀ g f, Nonempty (L g f)] :
    Fintype.card (Σ g : G, F g) ≤ Fintype.card (Σ g : G, LeakageFault F L g) := by
  rw [Fintype.card_sigma, Fintype.card_sigma]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  rw [Fintype.card_sigma]
  calc Fintype.card (F g)
      = ∑ _f : F g, 1 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    _ ≤ ∑ f : F g, Fintype.card (L g f) := Finset.sum_le_sum fun _ _ ↦ Fintype.card_pos

/-- Strict increase in proposal state-space size under leakage (`circuits.tex:81`): if every
`(gate, fault)` pair has at least one path and some `(g₀, f₀)` has strictly more than one
leakage path, then `|Σ g, F g| < |Σ g, LeakageFault F L g|`. -/
theorem card_leakageTriples_lt {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [∀ g, Fintype (F g)] [∀ g f, Fintype (L g f)]
    [∀ g f, Nonempty (L g f)]
    (hex : ∃ g₀ : G, ∃ f₀ : F g₀, 1 < Fintype.card (L g₀ f₀)) :
    Fintype.card (Σ g : G, F g) < Fintype.card (Σ g : G, LeakageFault F L g) := by
  obtain ⟨g₀, f₀, hgt⟩ := hex
  rw [Fintype.card_sigma, Fintype.card_sigma]
  refine Finset.sum_lt_sum (fun g _ ↦ ?_) ⟨g₀, Finset.mem_univ g₀, ?_⟩
  · rw [Fintype.card_sigma]
    calc Fintype.card (F g)
        = ∑ _f : F g, 1 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ ≤ ∑ f : F g, Fintype.card (L g f) := Finset.sum_le_sum fun _ _ ↦ Fintype.card_pos
  · rw [Fintype.card_sigma]
    calc Fintype.card (F g₀)
        = ∑ _f : F g₀, 1 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ < ∑ f : F g₀, Fintype.card (L g₀ f) :=
        Finset.sum_lt_sum (fun _ _ ↦ Fintype.card_pos) ⟨f₀, Finset.mem_univ f₀, hgt⟩

/-- Strict decrease of the uniform single-triple selection probability `1 / N` when some
`(gate, fault)` pair admits more than one leakage path (`circuits.tex:81`). -/
theorem inv_card_leakageTriples_lt {G : Type*} {F : G → Type*} {L : (g : G) → F g → Type*}
    [Fintype G] [∀ g, Fintype (F g)] [∀ g f, Fintype (L g f)]
    [Nonempty G] [∀ g, Nonempty (F g)] [∀ g f, Nonempty (L g f)]
    (hex : ∃ g₀ : G, ∃ f₀ : F g₀, 1 < Fintype.card (L g₀ f₀)) :
    (Fintype.card (Σ g : G, LeakageFault F L g) : ℝ)⁻¹ <
      (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ := by
  have hlt : (Fintype.card (Σ g : G, F g) : ℝ) <
      (Fintype.card (Σ g : G, LeakageFault F L g) : ℝ) :=
    Nat.cast_lt.mpr (card_leakageTriples_lt hex)
  have hpos : (0 : ℝ) < Fintype.card (Σ g : G, F g) := by
    have : Nonempty (Σ g : G, F g) := ⟨⟨Classical.arbitrary G, Classical.arbitrary _⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  exact inv_strictAnti₀ hpos hlt

/-- Non-vacuous joint convergence and leakage-invariance witness (`circuits.tex:67-81`): on
`G = Fin 2` with two faults per gate (`F _ = Bool`, uniform `q _ _ = 1 / 2`), one empty path per
fault on gate `0` (`L 0 _ = Fin 1`), two leakage paths per fault on gate `1` (`L 1 _ = Fin 2`),
uniform gate-fault rate `p = 1 / 4`, uniform path weights (`r 0 _ _ = 1`, `r 1 _ _ = 1 / 2`),
and threshold failing set `|E| ≥ 1`:
1. The triple state space grows strictly (`|pairs| = 4 < 6 = |triples|`) with per-gate fault-path
   multiplicities `2` and `4`.
2. Failing states `E₀, E₁ ∈ ℱ` (inactive at `0` and `1` respectively) satisfy gate-addition
   probabilities `1 / 18` and ratio `1`.
3. `leakageMatrix p q r ℱ` is stochastic, reversible, stationary for
   `condSubDist ℱ (leakageProb p q r)`, irreducible, aperiodic, primitive, converges in total
   variation distance to `condSubDist ℱ (leakageProb p q r)`, and agrees with
   `leakageMetropolisMatrix p q r ℱ`. -/
theorem leakageMatrix_joint_witness :
    let G := Fin 2
    let F : G → Type := fun _ ↦ Bool
    let L : (g : G) → F g → Type := fun g _ ↦ Fin (g.1 + 1)
    let p : G → ℝ := fun _ ↦ 1 / 4
    let q : (g : G) → F g → ℝ := fun _ _ ↦ 1 / 2
    let r : (g : G) → (f : F g) → L g f → ℝ := fun g _ _ ↦ ((g.1 + 1 : ℕ) : ℝ)⁻¹
    let ℱ : Finset (LeakageEvent G F L) := thresholdEvents G (LeakageFault F L) 1
    let P := leakageMatrix p q r ℱ
    let πCond := condSubDist ℱ (leakageProb p q r)
    Fintype.card (Σ g : G, F g) = 4 ∧
      Fintype.card (Σ g : G, LeakageFault F L g) = 6 ∧
      Fintype.card (LeakageFault F L 0) = 2 ∧
      Fintype.card (LeakageFault F L 1) = 4 ∧
      (∃ (E₀ E₁ : ℱ)
        (hmem₀ : ∀ fl : LeakageFault F L 0, leakageStep E₀.1 ⟨0, fl⟩ ∈ ℱ)
        (hmem₁ : ∀ fl : LeakageFault F L 1, leakageStep E₁.1 ⟨1, fl⟩ ∈ ℱ),
        (0 : G) ∉ E₀.1.activeGates ∧ (1 : G) ∉ E₁.1.activeGates ∧
          (∑ fl : LeakageFault F L 0, P E₀ ⟨leakageStep E₀.1 ⟨0, fl⟩, hmem₀ fl⟩) = 1 / 18 ∧
          (∑ fl : LeakageFault F L 1, P E₁ ⟨leakageStep E₁.1 ⟨1, fl⟩, hmem₁ fl⟩) = 1 / 18 ∧
          (∑ fl : LeakageFault F L 0, P E₀ ⟨leakageStep E₀.1 ⟨0, fl⟩, hmem₀ fl⟩) /
          (∑ fl : LeakageFault F L 1, P E₁ ⟨leakageStep E₁.1 ⟨1, fl⟩, hmem₁ fl⟩) = 1) ∧
      IsStochasticMatrix P ∧
      IsReversibleMeasure P πCond ∧
      IsStationaryMeasure P πCond ∧
      P.IsIrreducible ∧
      P.IsAperiodic ∧
      P.IsPrimitive ∧
      Tendsto (P.maxTvDist πCond) atTop (𝓝 0) ∧
      leakageMetropolisMatrix p q r ℱ = P := by
  intro G F L p q r ℱ P πCond
  have hp0 : ∀ g : G, 0 < p g := fun _ ↦ by norm_num [p]
  have hp1 : ∀ g : G, p g < 1 := fun _ ↦ by norm_num [p]
  have hp_half : ∀ g : G, p g ≤ 1 / 2 := fun _ ↦ by norm_num [p]
  have hq0 : ∀ (g : G) (f : F g), 0 < q g f := fun _ _ ↦ by norm_num [q]
  have hq1 : ∀ (g : G) (f : F g), q g f ≤ 1 := fun _ _ ↦ by norm_num [q]
  have hq_sum : ∀ g : G, ∑ f : F g, q g f = 1 := fun g ↦ by
    dsimp only [F, q]; rw [Fintype.sum_bool]; norm_num
  have hr0 : ∀ (g : G) (f : F g) (ρ : L g f), 0 < r g f ρ := fun g _ _ ↦ by
    dsimp only [r]; positivity
  have hr1 : ∀ (g : G) (f : F g) (ρ : L g f), r g f ρ ≤ 1 := fun g _ _ ↦ by
    dsimp only [r]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos g.1)
  have hr_sum : ∀ (g : G) (f : F g), ∑ ρ : L g f, r g f ρ = 1 := fun g _ ↦ by
    dsimp only [L, r]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (by positivity)]
  have hcase1 : ∀ (g : G) (f : F g) (ρ : L g f), p g / (1 - p g) * (q g f * r g f ρ) ≤ 1 :=
    fun g f ρ ↦ by
      have hp1g : 0 < 1 - p g := sub_pos.mpr (hp1 g)
      have hfrac : p g / (1 - p g) ≤ 1 := (div_le_one hp1g).mpr (by dsimp only [p]; norm_num)
      have hqr : q g f * r g f ρ ≤ 1 :=
        (mul_le_of_le_one_right (hq0 g f).le (hr1 g f ρ)).trans (hq1 g f)
      exact (mul_le_of_le_one_right (div_nonneg (hp0 g).le hp1g.le) hqr).trans hfrac
  have hcard_pairs : Fintype.card (Σ g : G, F g) = 4 := by
    rw [Fintype.card_sigma, Fin.sum_univ_two]
    dsimp only [F]; simp
  have hcard_L0 : Fintype.card (LeakageFault F L 0) = 2 := by
    rw [Fintype.card_sigma]; dsimp only [LeakageFault, F, L]
    rw [Fintype.sum_bool, Fintype.card_fin]; simp
  have hcard_L1 : Fintype.card (LeakageFault F L 1) = 4 := by
    rw [Fintype.card_sigma]; dsimp only [LeakageFault, F, L]
    rw [Fintype.sum_bool, Fintype.card_fin]; simp
  have hcard_triples : Fintype.card (Σ g : G, LeakageFault F L g) = 6 := by
    rw [Fintype.card_sigma, Fin.sum_univ_two, hcard_L0, hcard_L1]
  let fl0 (g : G) : LeakageFault F L g := ⟨false, (0 : Fin (g.1 + 1))⟩
  let E₀_raw : LeakageEvent G F L :=
    optionToCircuitEvent (fun g ↦ if g = (1 : G) then some (fl0 g) else none)
  let E₁_raw : LeakageEvent G F L :=
    optionToCircuitEvent (fun g ↦ if g = (0 : G) then some (fl0 g) else none)
  have hE₀_mem_pair : (⟨1, fl0 1⟩ : Σ g : G, LeakageFault F L g) ∈ E₀_raw.pairs :=
    (mem_optionToCircuitEvent _ _).mpr (by simp)
  have hE₁_mem_pair : (⟨0, fl0 0⟩ : Σ g : G, LeakageFault F L g) ∈ E₁_raw.pairs :=
    (mem_optionToCircuitEvent _ _).mpr (by simp)
  have hE₀_mem : E₀_raw ∈ ℱ :=
    (mem_thresholdEvents_iff 1 E₀_raw).mpr (Finset.card_pos.mpr ⟨_, hE₀_mem_pair⟩)
  have hE₁_mem : E₁_raw ∈ ℱ :=
    (mem_thresholdEvents_iff 1 E₁_raw).mpr (Finset.card_pos.mpr ⟨_, hE₁_mem_pair⟩)
  let E₀ : ℱ := ⟨E₀_raw, hE₀_mem⟩
  let E₁ : ℱ := ⟨E₁_raw, hE₁_mem⟩
  have hg0 : (0 : G) ∉ E₀.1.activeGates := by
    rw [mem_activeGates]
    rintro ⟨fl, hfl⟩
    have hopt := (mem_optionToCircuitEvent _ _).mp hfl
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (by decide : (0 : G) ≠ 1))] at hopt
    exact nomatch hopt
  have hg1 : (1 : G) ∉ E₁.1.activeGates := by
    rw [mem_activeGates]
    rintro ⟨fl, hfl⟩
    have hopt := (mem_optionToCircuitEvent _ _).mp hfl
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (by decide : (1 : G) ≠ 0))] at hopt
    exact nomatch hopt
  have hmem₀ : ∀ fl : LeakageFault F L 0, leakageStep E₀.1 ⟨0, fl⟩ ∈ ℱ := fun fl ↦ by
    rw [mem_thresholdEvents_iff]
    refine Finset.card_pos.mpr ⟨⟨0, fl⟩, ?_⟩
    rw [leakageStep_case1 hg0]
    exact Finset.mem_insert_self _ _
  have hmem₁ : ∀ fl : LeakageFault F L 1, leakageStep E₁.1 ⟨1, fl⟩ ∈ ℱ := fun fl ↦ by
    rw [mem_thresholdEvents_iff]
    refine Finset.card_pos.mpr ⟨⟨1, fl⟩, ?_⟩
    rw [leakageStep_case1 hg1]
    exact Finset.mem_insert_self _ _
  have hadd₀ : (∑ fl : LeakageFault F L 0, P E₀ ⟨leakageStep E₀.1 ⟨0, fl⟩, hmem₀ fl⟩) = 1 / 18 := by
    dsimp only [P]
    rw [leakageMatrix_gateAddProb_eq E₀ 0 hg0 hmem₀ (hq_sum 0) (hr_sum 0), hcard_triples]
    norm_num [p]
  have hadd₁ : (∑ fl : LeakageFault F L 1, P E₁ ⟨leakageStep E₁.1 ⟨1, fl⟩, hmem₁ fl⟩) = 1 / 18 := by
    dsimp only [P]
    rw [leakageMatrix_gateAddProb_eq E₁ 1 hg1 hmem₁ (hq_sum 1) (hr_sum 1), hcard_triples]
    norm_num [p]
  have hratio :
      (∑ fl : LeakageFault F L 0, P E₀ ⟨leakageStep E₀.1 ⟨0, fl⟩, hmem₀ fl⟩) /
      (∑ fl : LeakageFault F L 1, P E₁ ⟨leakageStep E₁.1 ⟨1, fl⟩, hmem₁ fl⟩) = 1 := by
    rw [hadd₀, hadd₁]; norm_num
  have hℱ_ne : ℱ.Nonempty := ⟨E₀_raw, hE₀_mem⟩
  have hnot_empty : emptyCircuitEvent ∉ ℱ := by
    rw [mem_thresholdEvents_iff, emptyCircuitEvent_pairs, Finset.card_empty]
    omega
  have hirr : P.IsIrreducible := by
    refine isIrreducible_leakageMatrix_of_stepConnected ℱ hp0 hp1 hq0 hq1 hr0 hr1 hcase1
      fun A B ↦ ?_
    let rel : ℱ → ℱ → Prop :=
      fun X Y ↦ ∃ e : Σ g : G, LeakageFault F L g, leakageStep X.1 e = Y.1
    have hsymm : ∀ {X Y : ℱ}, Relation.ReflTransGen rel X Y → Relation.ReflTransGen rel Y X := by
      intro X Y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        obtain ⟨e, he⟩ := hbc
        obtain ⟨e', _, hrev⟩ := leakageStep_reverse b.1 e
        exact Relation.ReflTransGen.head ⟨e', he ▸ hrev⟩ ih
    have hto_full : ∀ X : ℱ,
        ∃ M : ℱ, (0 : G) ∈ M.1.activeGates ∧ (1 : G) ∈ M.1.activeGates ∧
          Relation.ReflTransGen rel X M := by
      intro X
      by_cases h0 : (0 : G) ∈ X.1.activeGates <;> by_cases h1 : (1 : G) ∈ X.1.activeGates
      · exact ⟨X, h0, h1, Relation.ReflTransGen.refl⟩
      · let e : Σ g : G, LeakageFault F L g := ⟨1, fl0 1⟩
        let M₀ : LeakageEvent G F L := leakageStep X.1 e
        have hM₀_pairs : M₀.pairs = insert e X.1.pairs := leakageStep_case1 h1
        have hM₀_mem : M₀ ∈ ℱ := (mem_thresholdEvents_iff 1 M₀).mpr
          (Finset.card_pos.mpr ⟨e, hM₀_pairs ▸ Finset.mem_insert_self e X.1.pairs⟩)
        obtain ⟨flX, hflX⟩ := mem_activeGates.mp h0
        have hM₀_0 : (0 : G) ∈ M₀.activeGates :=
          mem_activeGates.mpr ⟨flX, hM₀_pairs ▸ Finset.mem_insert_of_mem hflX⟩
        have hM₀_1 : (1 : G) ∈ M₀.activeGates :=
          mem_activeGates.mpr ⟨fl0 1, hM₀_pairs ▸ Finset.mem_insert_self e X.1.pairs⟩
        exact ⟨⟨M₀, hM₀_mem⟩, hM₀_0, hM₀_1, Relation.ReflTransGen.single ⟨e, rfl⟩⟩
      · let e : Σ g : G, LeakageFault F L g := ⟨0, fl0 0⟩
        let M₀ : LeakageEvent G F L := leakageStep X.1 e
        have hM₀_pairs : M₀.pairs = insert e X.1.pairs := leakageStep_case1 h0
        have hM₀_mem : M₀ ∈ ℱ := (mem_thresholdEvents_iff 1 M₀).mpr
          (Finset.card_pos.mpr ⟨e, hM₀_pairs ▸ Finset.mem_insert_self e X.1.pairs⟩)
        obtain ⟨flX, hflX⟩ := mem_activeGates.mp h1
        have hM₀_0 : (0 : G) ∈ M₀.activeGates :=
          mem_activeGates.mpr ⟨fl0 0, hM₀_pairs ▸ Finset.mem_insert_self e X.1.pairs⟩
        have hM₀_1 : (1 : G) ∈ M₀.activeGates :=
          mem_activeGates.mpr ⟨flX, hM₀_pairs ▸ Finset.mem_insert_of_mem hflX⟩
        exact ⟨⟨M₀, hM₀_mem⟩, hM₀_0, hM₀_1, Relation.ReflTransGen.single ⟨e, rfl⟩⟩
      · exfalso
        have hne : X.1.activeGates.Nonempty := by
          rw [← Finset.card_pos, activeGates_card]
          exact (mem_thresholdEvents_iff 1 X.1).mp X.2
        obtain ⟨g, hg⟩ := hne
        fin_cases g
        · exact h0 hg
        · exact h1 hg
    have hfull_conn : ∀ M₁ M₂ : ℱ,
        (0 : G) ∈ M₁.1.activeGates → (1 : G) ∈ M₁.1.activeGates →
        (0 : G) ∈ M₂.1.activeGates → (1 : G) ∈ M₂.1.activeGates →
        Relation.ReflTransGen rel M₁ M₂ := by
      intro M₁ M₂ h10 h11 h20 h21
      obtain ⟨a₀, ha₀⟩ := mem_activeGates.mp h10
      obtain ⟨b₀, hb₀⟩ := mem_activeGates.mp h20
      obtain ⟨a₁, ha₁⟩ := mem_activeGates.mp h11
      obtain ⟨b₁, hb₁⟩ := mem_activeGates.mp h21
      have hreach_mid : ∃ Mmid : ℱ,
          ((⟨0, b₀⟩ : Σ g : G, LeakageFault F L g) ∈ Mmid.1.pairs) ∧
          ((⟨1, a₁⟩ : Σ g : G, LeakageFault F L g) ∈ Mmid.1.pairs) ∧
          Relation.ReflTransGen rel M₁ Mmid := by
        by_cases hab0 : a₀ = b₀
        · exact ⟨M₁, hab0 ▸ ha₀, ha₁, Relation.ReflTransGen.refl⟩
        · have hnot0 : circuitEventToOption M₁.1 0 ≠ some b₀ := by
            rw [(circuitEventToOption_eq_some_iff M₁.1 0 a₀).mpr ha₀]
            exact fun hs ↦ hab0 (Option.some.inj hs)
          let Mmid_raw : LeakageEvent G F L := leakageStep M₁.1 ⟨0, b₀⟩
          have hm0_opt : circuitEventToOption Mmid_raw 0 = some b₀ := by
            dsimp only [Mmid_raw]
            rw [leakageStep_apply, circuitEventToOption_circuitStep]
            dsimp only
            rw [Function.update_self, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot0)]
          have hm1_opt : circuitEventToOption Mmid_raw 1 = some a₁ := by
            dsimp only [Mmid_raw]
            rw [leakageStep_apply, circuitEventToOption_circuitStep]
            dsimp only
            rw [Function.update_of_ne (by decide : (1 : G) ≠ 0),
              (circuitEventToOption_eq_some_iff M₁.1 1 a₁).mpr ha₁]
          have hm0 : (⟨0, b₀⟩ : Σ g : G, LeakageFault F L g) ∈ Mmid_raw.pairs :=
            (circuitEventToOption_eq_some_iff Mmid_raw 0 b₀).mp hm0_opt
          have hm1 : (⟨1, a₁⟩ : Σ g : G, LeakageFault F L g) ∈ Mmid_raw.pairs :=
            (circuitEventToOption_eq_some_iff Mmid_raw 1 a₁).mp hm1_opt
          have hmem : Mmid_raw ∈ ℱ :=
            (mem_thresholdEvents_iff 1 Mmid_raw).mpr (Finset.card_pos.mpr ⟨_, hm0⟩)
          exact ⟨⟨Mmid_raw, hmem⟩, hm0, hm1, Relation.ReflTransGen.single ⟨⟨0, b₀⟩, rfl⟩⟩
      obtain ⟨Mmid, hm0, hm1, hM1_mid⟩ := hreach_mid
      refine hM1_mid.trans ?_
      by_cases hab1 : a₁ = b₁
      · have hEq : Mmid = M₂ := Subtype.ext (circuitEventEquivPiOption.injective (funext fun g ↦ by
          rcases (show g = 0 ∨ g = 1 by fin_cases g <;> decide) with rfl | rfl
          · rw [circuitEventEquivPiOption_apply, circuitEventEquivPiOption_apply,
              (circuitEventToOption_eq_some_iff Mmid.1 0 b₀).mpr hm0,
              (circuitEventToOption_eq_some_iff M₂.1 0 b₀).mpr hb₀]
          · rw [circuitEventEquivPiOption_apply, circuitEventEquivPiOption_apply,
              (circuitEventToOption_eq_some_iff Mmid.1 1 a₁).mpr hm1,
              (circuitEventToOption_eq_some_iff M₂.1 1 b₁).mpr hb₁, hab1]))
        subst hEq; exact Relation.ReflTransGen.refl
      · have hstep : leakageStep Mmid.1 ⟨1, b₁⟩ = M₂.1 := by
          apply circuitEventEquivPiOption.injective
          funext g
          rcases (show g = 0 ∨ g = 1 by fin_cases g <;> decide) with rfl | rfl
          · rw [circuitEventEquivPiOption_apply, circuitEventEquivPiOption_apply,
              leakageStep_apply, circuitEventToOption_circuitStep]
            dsimp only
            rw [Function.update_of_ne (by decide : (0 : G) ≠ 1),
              (circuitEventToOption_eq_some_iff Mmid.1 0 b₀).mpr hm0,
              (circuitEventToOption_eq_some_iff M₂.1 0 b₀).mpr hb₀]
          · have hnot1 : circuitEventToOption Mmid.1 1 ≠ some b₁ := by
              rw [(circuitEventToOption_eq_some_iff Mmid.1 1 a₁).mpr hm1]
              exact fun hs ↦ hab1 (Option.some.inj hs)
            rw [circuitEventEquivPiOption_apply, circuitEventEquivPiOption_apply,
              leakageStep_apply, circuitEventToOption_circuitStep]
            dsimp only
            rw [Function.update_self, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot1),
              (circuitEventToOption_eq_some_iff M₂.1 1 b₁).mpr hb₁]
        exact Relation.ReflTransGen.single ⟨⟨1, b₁⟩, hstep⟩
    obtain ⟨MA, hMA0, hMA1, hAMA⟩ := hto_full A
    obtain ⟨MB, hMB0, hMB1, hBMB⟩ := hto_full B
    exact (hAMA.trans (hfull_conn MA MB hMA0 hMA1 hMB0 hMB1)).trans (hsymm hBMB)
  have hap_prim := isAperiodic_leakageMatrix_of_notMem_empty ℱ (fun g ↦ (hp0 g).le) hp1
    (fun g f ↦ (hq0 g f).le) hq1 (fun g f ρ ↦ (hr0 g f ρ).le) hr1 hcase1
    hirr hℱ_ne hnot_empty
  have htend := tendsto_maxTvDist_leakageMatrix_of_notMem_empty ℱ hp0 hp1 hq0 hq1 hr0 hr1 hcase1
    hirr hℱ_ne hnot_empty
  exact ⟨hcard_pairs, hcard_triples, hcard_L0, hcard_L1,
    ⟨E₀, E₁, hmem₀, hmem₁, hg0, hg1, hadd₀, hadd₁, hratio⟩,
    isStochasticMatrix_leakageMatrix ℱ (fun g ↦ (hp0 g).le) hp1
      (fun g f ↦ (hq0 g f).le) hq1 (fun g f ρ ↦ (hr0 g f ρ).le) hr1 hcase1,
    isReversibleMeasure_leakageMatrix p q r ℱ hp1,
    isStationaryMeasure_leakageMatrix ℱ hp0 hp1 hq0 hq1 hr0 hr1 hcase1,
    hirr, hap_prim.1, hap_prim.2, htend,
    leakageMetropolisMatrix_eq_leakageMatrix_of_le_half ℱ hp0 hp_half hq0 hq1 hr0 hr1⟩

end LeakageInvariance

attribute [nolint defsWithUnderscore]
  LeakageFault LeakageEvent leakageFaultProb leakageProb leakageStep leakageAccept
  leakageMetropolisAccept leakageMatrix leakageMetropolisMatrix

end Papers.arxiv_2509_13678
