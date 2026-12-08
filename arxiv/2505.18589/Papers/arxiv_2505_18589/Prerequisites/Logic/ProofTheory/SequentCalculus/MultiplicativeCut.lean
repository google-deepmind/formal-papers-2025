/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Ekaterina
   Piotrovskaya, Elaine Pimentel, "A Sequent Calculus Perspective on Base-Extension Semantics
   (Technical Report)", arXiv:2505.18589 (v1), https://arxiv.org/abs/2505.18589. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18589.Prerequisites.Logic.ProofTheory.SequentCalculus.MultiplicativeClassical

/-!
# Constructive Cut Elimination for Multiplicative Classical Sequent Calculus

Constructive admissibility of the cut rule in the set-based multiplicative classical propositional
sequent calculus $\mathrm{CLp}$, Gentzen's cut elimination theorem from $\mathrm{CLp} +
\mathrm{Cut}$ to cut-free $\mathrm{CLp}$, provability-level structural weakening, cut-free
derivability of the law of excluded middle, and Boolean-valuation consistency, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `IntFormula.CLpDeriv.cut`: constructive admissibility of the cut rule in cut-free
  $\mathrm{CLp}$.
- `IntFormula.CLpCutDeriv.elimCut`: constructive Gentzen cut elimination transforming every
  $(\mathrm{CLp} + \mathrm{Cut})$-derivation into a cut-free $\mathrm{CLp}$-derivation.

## Main results

- `IntFormula.clpCutProves_iff_clpProves`: provability equivalence between
  $\mathrm{CLp} + \mathrm{Cut}$ and cut-free $\mathrm{CLp}$.
- `IntFormula.CLpProves.weaken`, `IntFormula.CLpCutProves.weaken`: admissibility of structural
  weakening for `IntFormula.CLpProves` and `IntFormula.CLpCutProves`.
- `IntFormula.clpProves_em`, `IntFormula.not_clpProves_empty`,
  `IntFormula.not_clpProves_empty_var`: cut-free provability of excluded middle, syntactic
  consistency of $\mathrm{CLp}$, and unprovability of unassumed atomic variables.

## References

- G. Gentzen, *Untersuchungen über das logische Schließen. I*, Mathematische Zeitschrift **39**
  (1935), 176–210, `doi:10.1007/bf01201353`.
- A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, 2nd ed., Cambridge Tracts in
  Theoretical Computer Science **43**, Cambridge University Press, 2000,
  ISBN 978-0-521-77911-1, Zbl 0957.03053.

## Tags

sequent calculus, cut elimination, multiplicative classical logic, consistency
-/

public section

universe u

namespace IntFormula

section CutAdmissibility

open Finset (erase_insert_subset insert_comm insert_subset insert_subset_insert mem_insert
  mem_insert_of_mem mem_insert_self mem_of_mem_insert_of_ne subset_insert subset_union_left
  subset_union_right union_subset)

variable {α : Type u} [DecidableEq α]

private lemma insert_comm_subset {β : Type*} [DecidableEq β] (a b : β) {s t : Finset β}
    (h : s ⊆ insert a t) : insert b s ⊆ insert a (insert b t) :=
  insert_comm b a t ▸ insert_subset_insert b h

private lemma insert_comm2_subset {β : Type*} [DecidableEq β] (a b₁ b₂ : β) {s t : Finset β}
    (h : s ⊆ insert a t) : insert b₁ (insert b₂ s) ⊆ insert a (insert b₁ (insert b₂ t)) :=
  insert_comm_subset a b₁ (insert_comm_subset a b₂ h)

/-- Atomic cut elimination by structural recursion on the left derivation `d₁` with generalized
sequent indices `Γ₁ ⊆ Γ` and `Δ₁ ⊆ insert (var a) Δ`. -/
private def cutAtomic (a : α) {Γ Δ Γ₁ Δ₁ : Finset (IntFormula α)}
    (d₁ : CLpDeriv Γ₁ Δ₁) (hΓ₁ : Γ₁ ⊆ Γ) (hΔ₁ : Δ₁ ⊆ insert (var a) Δ)
    (d₂ : CLpDeriv (insert (var a) Γ) Δ) : CLpDeriv Γ Δ :=
  match d₁ with
  -- Step 1: Axiom and falsum base/weakening cases.
  | .init Γ₀ Δ₀ χ =>
    have hχΓ : χ ∈ Γ := hΓ₁ (mem_insert_self χ Γ₀)
    if h : χ = var a then
      d₂.weaken (insert_subset (h ▸ hχΓ) le_rfl) le_rfl
    else
      have hχΔ : χ ∈ Δ := mem_of_mem_insert_of_ne (hΔ₁ (mem_insert_self χ Δ₀)) h
      (CLpDeriv.init Γ Δ χ).weaken (insert_subset hχΓ le_rfl) (insert_subset hχΔ le_rfl)
  | .botL Γ₀ _ =>
    (CLpDeriv.botL Γ Δ).weaken (insert_subset (hΓ₁ (mem_insert_self bot Γ₀)) le_rfl) le_rfl
  | .botR d₁' =>
    cutAtomic a d₁' hΓ₁ ((subset_insert bot _).trans hΔ₁) d₂
  -- Step 2: Conjunction rules (`andL`, `andR`), commuting cut into the premises.
  | @CLpDeriv.andL _ _ Γ₀ _ α₁ β₁ d₁' =>
    have hmem : α₁.and β₁ ∈ Γ := hΓ₁ (mem_insert_self _ _)
    have hΓ₀ : Γ₀ ⊆ Γ := (subset_insert _ _).trans hΓ₁
    have d' : CLpDeriv (insert α₁ (insert β₁ Γ)) Δ :=
      cutAtomic a d₁'
        (insert_subset_insert α₁ (insert_subset_insert β₁ hΓ₀))
        hΔ₁
        (d₂.weaken
          (insert_subset_insert (var a) ((subset_insert β₁ Γ).trans (subset_insert α₁ _)))
          le_rfl)
    (CLpDeriv.andL α₁ β₁ d').weaken (insert_subset hmem le_rfl) le_rfl
  | @CLpDeriv.andR _ _ _ Δ₀ _ Δ₀' α₁ β₁ d₁' d₂' =>
    have hmem : α₁.and β₁ ∈ Δ :=
      mem_of_mem_insert_of_ne (hΔ₁ (mem_insert_self _ _)) nofun
    have hΔu : Δ₀ ∪ Δ₀' ⊆ insert (var a) Δ := (subset_insert _ _).trans hΔ₁
    have dL : CLpDeriv Γ (insert α₁ Δ) :=
      cutAtomic a d₁' (subset_union_left.trans hΓ₁)
        (insert_comm_subset (var a) α₁ (subset_union_left.trans hΔu))
        (d₂.weaken le_rfl (subset_insert α₁ Δ))
    have dR : CLpDeriv Γ (insert β₁ Δ) :=
      cutAtomic a d₂' (subset_union_right.trans hΓ₁)
        (insert_comm_subset (var a) β₁ (subset_union_right.trans hΔu))
        (d₂.weaken le_rfl (subset_insert β₁ Δ))
    (CLpDeriv.andR α₁ β₁ dL dR).weaken (union_subset le_rfl le_rfl)
      (insert_subset hmem (union_subset le_rfl le_rfl))
  -- Step 3: Disjunction rules (`orL`, `orR`).
  | @CLpDeriv.orL _ _ Γ₀ _ Γ₀' _ α₁ β₁ d₁' d₂' =>
    have hmem : α₁.or β₁ ∈ Γ := hΓ₁ (mem_insert_self _ _)
    have hΓu : Γ₀ ∪ Γ₀' ⊆ Γ := (subset_insert _ _).trans hΓ₁
    have dL : CLpDeriv (insert α₁ Γ) Δ :=
      cutAtomic a d₁' (insert_subset_insert α₁ (subset_union_left.trans hΓu))
        (subset_union_left.trans hΔ₁)
        (d₂.weaken (insert_subset_insert (var a) (subset_insert α₁ Γ)) le_rfl)
    have dR : CLpDeriv (insert β₁ Γ) Δ :=
      cutAtomic a d₂' (insert_subset_insert β₁ (subset_union_right.trans hΓu))
        (subset_union_right.trans hΔ₁)
        (d₂.weaken (insert_subset_insert (var a) (subset_insert β₁ Γ)) le_rfl)
    (CLpDeriv.orL α₁ β₁ dL dR).weaken (insert_subset hmem (union_subset le_rfl le_rfl))
      (union_subset le_rfl le_rfl)
  | @CLpDeriv.orR _ _ _ Δ₀ α₁ β₁ d₁' =>
    have hmem : α₁.or β₁ ∈ Δ :=
      mem_of_mem_insert_of_ne (hΔ₁ (mem_insert_self _ _)) nofun
    have hΔ₀ : Δ₀ ⊆ insert (var a) Δ := (subset_insert _ _).trans hΔ₁
    have d' : CLpDeriv Γ (insert α₁ (insert β₁ Δ)) :=
      cutAtomic a d₁' hΓ₁ (insert_comm2_subset (var a) α₁ β₁ hΔ₀)
        (d₂.weaken le_rfl ((subset_insert β₁ Δ).trans (subset_insert α₁ _)))
    (CLpDeriv.orR α₁ β₁ d').weaken le_rfl (insert_subset hmem le_rfl)
  -- Step 4: Implication rules (`impL`, `impR`).
  | @CLpDeriv.impL _ _ Γ₀ _ Γ₀' _ α₁ β₁ d₁' d₂' =>
    have hmem : α₁.imp β₁ ∈ Γ := hΓ₁ (mem_insert_self _ _)
    have hΓu : Γ₀ ∪ Γ₀' ⊆ Γ := (subset_insert _ _).trans hΓ₁
    have dL : CLpDeriv Γ (insert α₁ Δ) :=
      cutAtomic a d₁' (subset_union_left.trans hΓu)
        (insert_comm_subset (var a) α₁ (subset_union_left.trans hΔ₁))
        (d₂.weaken le_rfl (subset_insert α₁ Δ))
    have dR : CLpDeriv (insert β₁ Γ) Δ :=
      cutAtomic a d₂' (insert_subset_insert β₁ (subset_union_right.trans hΓu))
        (subset_union_right.trans hΔ₁)
        (d₂.weaken (insert_subset_insert (var a) (subset_insert β₁ Γ)) le_rfl)
    (CLpDeriv.impL α₁ β₁ dL dR).weaken (insert_subset hmem (union_subset le_rfl le_rfl))
      (union_subset le_rfl le_rfl)
  | @CLpDeriv.impR _ _ _ Δ₀ α₁ β₁ d₁' =>
    have hmem : α₁.imp β₁ ∈ Δ :=
      mem_of_mem_insert_of_ne (hΔ₁ (mem_insert_self _ _)) nofun
    have hΔ₀ : Δ₀ ⊆ insert (var a) Δ := (subset_insert _ _).trans hΔ₁
    have d' : CLpDeriv (insert α₁ Γ) (insert β₁ Δ) :=
      cutAtomic a d₁' (insert_subset_insert α₁ hΓ₁) (insert_comm_subset (var a) β₁ hΔ₀)
        (d₂.weaken (insert_subset_insert (var a) (subset_insert α₁ Γ)) (subset_insert β₁ Δ))
    (CLpDeriv.impR α₁ β₁ d').weaken le_rfl (insert_subset hmem le_rfl)

private lemma swap_insert_erase_subset {β : Type*} [DecidableEq β] (a b c : β) (s : Finset β) :
    insert a (insert b ((insert c s).erase c)) ⊆ insert b (insert a s) :=
  insert_comm a b s ▸
    insert_subset_insert a (insert_subset_insert b (erase_insert_subset c s))

/-- Bounded-size cut elimination by recursion on an upper bound `n` for `χ.size`. -/
private def cutAux (n : ℕ) :
    ∀ (χ : IntFormula α), χ.size ≤ n →
    ∀ {Γ Δ : Finset (IntFormula α)},
      CLpDeriv Γ (insert χ Δ) → CLpDeriv (insert χ Γ) Δ → CLpDeriv Γ Δ :=
  match n with
  | 0 => fun χ hsz ↦ absurd (size_pos χ) (by omega)
  | k + 1 => fun χ hsz {Γ Δ} d₁ d₂ ↦
    match χ with
    | .var a => cutAtomic a d₁ le_rfl le_rfl d₂
    | .bot => d₁.invBotR.weaken le_rfl (erase_insert_subset bot Δ)
    | .and φ ψ =>
      have hφ : φ.size ≤ k := by rw [size_and] at hsz; omega
      have hψ : ψ.size ≤ k := by rw [size_and] at hsz; omega
      have d1L : CLpDeriv Γ (insert φ Δ) :=
        (d₁.invAndRLeft φ ψ).weaken le_rfl
          (insert_subset_insert φ (erase_insert_subset (φ.and ψ) Δ))
      have d1R : CLpDeriv (insert φ Γ) (insert ψ Δ) :=
        (d₁.invAndRRight φ ψ).weaken (subset_insert φ Γ)
          (insert_subset_insert ψ (erase_insert_subset (φ.and ψ) Δ))
      have d2LR : CLpDeriv (insert ψ (insert φ Γ)) Δ :=
        (d₂.invAndL φ ψ).weaken (swap_insert_erase_subset φ ψ (φ.and ψ) Γ) le_rfl
      cutAux k φ hφ d1L (cutAux k ψ hψ d1R d2LR)
    | .or φ ψ =>
      have hφ : φ.size ≤ k := by rw [size_or] at hsz; omega
      have hψ : ψ.size ≤ k := by rw [size_or] at hsz; omega
      have d1LR : CLpDeriv Γ (insert φ (insert ψ Δ)) :=
        (d₁.invOrR φ ψ).weaken le_rfl
          (insert_subset_insert φ (insert_subset_insert ψ (erase_insert_subset (φ.or ψ) Δ)))
      have d2L : CLpDeriv (insert φ Γ) (insert ψ Δ) :=
        (d₂.invOrLLeft φ ψ).weaken
          (insert_subset_insert φ (erase_insert_subset (φ.or ψ) Γ)) (subset_insert ψ Δ)
      have d2R : CLpDeriv (insert ψ Γ) Δ :=
        (d₂.invOrLRight φ ψ).weaken
          (insert_subset_insert ψ (erase_insert_subset (φ.or ψ) Γ)) le_rfl
      cutAux k ψ hψ (cutAux k φ hφ d1LR d2L) d2R
    | .imp φ ψ =>
      have hφ : φ.size ≤ k := by rw [size_imp] at hsz; omega
      have hψ : ψ.size ≤ k := by rw [size_imp] at hsz; omega
      have d2L : CLpDeriv Γ (insert φ (insert ψ Δ)) :=
        (d₂.invImpLLeft φ ψ).weaken (erase_insert_subset (φ.imp ψ) Γ)
          (insert_subset_insert φ (subset_insert ψ Δ))
      have d1R : CLpDeriv (insert φ Γ) (insert ψ Δ) :=
        (d₁.invImpR φ ψ).weaken le_rfl
          (insert_subset_insert ψ (erase_insert_subset (φ.imp ψ) Δ))
      have d2R : CLpDeriv (insert ψ Γ) Δ :=
        (d₂.invImpLRight φ ψ).weaken
          (insert_subset_insert ψ (erase_insert_subset (φ.imp ψ) Γ)) le_rfl
      cutAux k ψ hψ (cutAux k φ hφ d2L d1R) d2R

/-- Constructive admissibility of the cut rule in cut-free $\mathrm{CLp}$. -/
def CLpDeriv.cut {Γ Δ : Finset (IntFormula α)} (χ : IntFormula α)
    (d₁ : CLpDeriv Γ (insert χ Δ)) (d₂ : CLpDeriv (insert χ Γ) Δ) : CLpDeriv Γ Δ :=
  cutAux χ.size χ le_rfl d₁ d₂

/-- Constructive Gentzen cut elimination: every $(\mathrm{CLp} + \mathrm{Cut})$-derivation
transforms into a cut-free $\mathrm{CLp}$-derivation of the same sequent. -/
def CLpCutDeriv.elimCut {Γ Δ : Finset (IntFormula α)} :
    CLpCutDeriv Γ Δ → CLpDeriv Γ Δ
  | .init Γ₀ Δ₀ φ => .init Γ₀ Δ₀ φ
  | .botL Γ₀ Δ₀ => .botL Γ₀ Δ₀
  | .botR d => .botR d.elimCut
  | .andL φ ψ d => .andL φ ψ d.elimCut
  | .andR φ ψ d₁ d₂ => .andR φ ψ d₁.elimCut d₂.elimCut
  | .orL φ ψ d₁ d₂ => .orL φ ψ d₁.elimCut d₂.elimCut
  | .orR φ ψ d => .orR φ ψ d.elimCut
  | .impL φ ψ d₁ d₂ => .impL φ ψ d₁.elimCut d₂.elimCut
  | .impR φ ψ d => .impR φ ψ d.elimCut
  | .cut χ d₁ d₂ =>
    CLpDeriv.cut χ
      (d₁.elimCut.weaken subset_union_left (insert_subset_insert χ subset_union_left))
      (d₂.elimCut.weaken (insert_subset_insert χ subset_union_right) subset_union_right)

end CutAdmissibility

section ProvabilityAndConsistency

variable {α : Type u}

/-- Cut elimination equivalence: a sequent is provable in $\mathrm{CLp} + \mathrm{Cut}$ if and
only if it is provable in cut-free $\mathrm{CLp}$. -/
theorem clpCutProves_iff_clpProves {Γ Δ : Finset (IntFormula α)} :
    CLpCutProves Γ Δ ↔ CLpProves Γ Δ := by
  classical
  rw [clpCutProves_iff, clpProves_iff]
  exact ⟨fun ⟨d⟩ ↦ ⟨d.elimCut⟩, fun ⟨d⟩ ↦ ⟨d.toCLpCutDeriv⟩⟩

/-- Admissibility of structural weakening for `IntFormula.CLpProves`. -/
theorem CLpProves.weaken {Γ Γ' Δ Δ' : Finset (IntFormula α)}
    (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') (h : CLpProves Γ Δ) : CLpProves Γ' Δ' := by
  classical
  rw [clpProves_iff] at h ⊢
  exact h.map fun d ↦ d.weaken hΓ hΔ

/-- Admissibility of structural weakening for `IntFormula.CLpCutProves`. -/
theorem CLpCutProves.weaken {Γ Γ' Δ Δ' : Finset (IntFormula α)}
    (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') (h : CLpCutProves Γ Δ) : CLpCutProves Γ' Δ' := by
  classical
  rw [clpCutProves_iff] at h ⊢
  exact h.map fun d ↦ d.weaken hΓ hΔ

private lemma bool_himp_eq_true_iff (a b : Bool) : (a ⇨ b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

/-- Soundness of cut-free $\mathrm{CLp}$-derivations with respect to Boolean valuations
`IntFormula.eval (H := Bool)`. -/
private lemma clpDeriv_bool_sound [DecidableEq α] {Γ Δ : Finset (IntFormula α)}
    (d : CLpDeriv Γ Δ) (v : α → Bool) (hΓ : ∀ φ ∈ Γ, φ.eval v = true) :
    ∃ ψ ∈ Δ, ψ.eval v = true := by
  induction d with
  | init Γ₀ Δ₀ φ =>
    exact ⟨φ, Finset.mem_insert_self φ Δ₀, hΓ φ (Finset.mem_insert_self φ Γ₀)⟩
  | botL Γ₀ _ =>
    have hbot := hΓ bot (Finset.mem_insert_self bot Γ₀)
    rw [eval_bot] at hbot
    exact absurd hbot Bool.false_ne_true
  | botR _ ih =>
    obtain ⟨ψ, hψ, hv⟩ := ih hΓ
    exact ⟨ψ, Finset.mem_insert_of_mem hψ, hv⟩
  | andL φ ψ _ ih =>
    have hconj := hΓ (φ.and ψ) (Finset.mem_insert_self _ _)
    rw [eval_and] at hconj
    obtain ⟨hφ, hψ⟩ := Bool.and_eq_true _ _ ▸ hconj
    refine ih fun χ hχ ↦ ?_
    rcases Finset.mem_insert.mp hχ with rfl | hχ
    · exact hφ
    · rcases Finset.mem_insert.mp hχ with rfl | hχ
      · exact hψ
      · exact hΓ χ (Finset.mem_insert_of_mem hχ)
  | andR φ ψ _ _ ih₁ ih₂ =>
    obtain ⟨χ₁, hχ₁, hv₁⟩ := ih₁ fun χ hχ ↦ hΓ χ (Finset.mem_union_left _ hχ)
    obtain ⟨χ₂, hχ₂, hv₂⟩ := ih₂ fun χ hχ ↦ hΓ χ (Finset.mem_union_right _ hχ)
    rcases Finset.mem_insert.mp hχ₁ with rfl | hχ₁
    · rcases Finset.mem_insert.mp hχ₂ with rfl | hχ₂
      · refine ⟨χ₁.and χ₂, Finset.mem_insert_self _ _, ?_⟩
        rw [eval_and]
        exact (Bool.and_eq_true _ _).mpr ⟨hv₁, hv₂⟩
      · exact ⟨χ₂, Finset.mem_insert_of_mem (Finset.mem_union_right _ hχ₂), hv₂⟩
    · exact ⟨χ₁, Finset.mem_insert_of_mem (Finset.mem_union_left _ hχ₁), hv₁⟩
  | orL φ ψ _ _ ih₁ ih₂ =>
    have hdisj := hΓ (φ.or ψ) (Finset.mem_insert_self _ _)
    rw [eval_or] at hdisj
    rcases (Bool.or_eq_true _ _).mp hdisj with hφ | hψ
    · obtain ⟨χ, hχ, hv⟩ := ih₁ fun χ hχ ↦
        (Finset.mem_insert.mp hχ).elim (fun h ↦ h ▸ hφ)
          fun h ↦ hΓ χ (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      exact ⟨χ, Finset.mem_union_left _ hχ, hv⟩
    · obtain ⟨χ, hχ, hv⟩ := ih₂ fun χ hχ ↦
        (Finset.mem_insert.mp hχ).elim (fun h ↦ h ▸ hψ)
          fun h ↦ hΓ χ (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      exact ⟨χ, Finset.mem_union_right _ hχ, hv⟩
  | orR φ ψ _ ih =>
    obtain ⟨χ, hχ, hv⟩ := ih hΓ
    rcases Finset.mem_insert.mp hχ with rfl | hχ
    · refine ⟨χ.or ψ, Finset.mem_insert_self _ _, ?_⟩
      rw [eval_or]
      exact (Bool.or_eq_true _ _).mpr (Or.inl hv)
    · rcases Finset.mem_insert.mp hχ with rfl | hχ
      · refine ⟨φ.or χ, Finset.mem_insert_self _ _, ?_⟩
        rw [eval_or]
        exact (Bool.or_eq_true _ _).mpr (Or.inr hv)
      · exact ⟨χ, Finset.mem_insert_of_mem hχ, hv⟩
  | impL φ ψ _ _ ih₁ ih₂ =>
    have himp := hΓ (φ.imp ψ) (Finset.mem_insert_self _ _)
    rw [eval_imp, bool_himp_eq_true_iff] at himp
    obtain ⟨χ₁, hχ₁, hv₁⟩ :=
      ih₁ fun χ hχ ↦ hΓ χ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hχ))
    rcases Finset.mem_insert.mp hχ₁ with rfl | hχ₁
    · obtain ⟨χ₂, hχ₂, hv₂⟩ := ih₂ fun χ hχ ↦
        (Finset.mem_insert.mp hχ).elim (fun h ↦ h ▸ himp hv₁)
          fun h ↦ hΓ χ (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      exact ⟨χ₂, Finset.mem_union_right _ hχ₂, hv₂⟩
    · exact ⟨χ₁, Finset.mem_union_left _ hχ₁, hv₁⟩
  | impR φ ψ _ ih =>
    by_cases hφ : φ.eval v = true
    · obtain ⟨χ, hχ, hv⟩ := ih fun χ hχ ↦
        (Finset.mem_insert.mp hχ).elim (fun h ↦ h ▸ hφ) (hΓ χ)
      rcases Finset.mem_insert.mp hχ with rfl | hχ
      · refine ⟨φ.imp χ, Finset.mem_insert_self _ _, ?_⟩
        rw [eval_imp, bool_himp_eq_true_iff]
        exact fun _ ↦ hv
      · exact ⟨χ, Finset.mem_insert_of_mem hχ, hv⟩
    · refine ⟨φ.imp ψ, Finset.mem_insert_self _ _, ?_⟩
      rw [eval_imp, bool_himp_eq_true_iff]
      exact fun h ↦ absurd h hφ

/-- The law of excluded middle `∅ ⇒ a ∨ ¬a` is provable in cut-free $\mathrm{CLp}$. -/
theorem clpProves_em (a : α) : CLpProves ∅ {(var a).or (var a).neg} := by
  classical
  rw [clpProves_iff]
  have d₀ : CLpDeriv (insert (var a) ∅) (insert bot (insert (var a) ∅)) :=
    (CLpDeriv.init ∅ {bot} (var a)).weaken
      (Finset.insert_subset_insert (var a) (Finset.empty_subset _))
      (Finset.insert_comm (var a) bot ∅).subset
  have d₁ : CLpDeriv ∅ (insert (var a) (insert (var a).neg ∅)) :=
    (CLpDeriv.impR (var a) bot d₀).weaken le_rfl
      (Finset.insert_comm (var a).neg (var a) ∅).subset
  exact ⟨CLpDeriv.orR (var a) (var a).neg d₁⟩

/-- Syntactic consistency of $\mathrm{CLp}$: the empty sequent `∅ ⇒ ∅` is unprovable. -/
theorem not_clpProves_empty : ¬ CLpProves (∅ : Finset (IntFormula α)) ∅ := by
  classical
  rw [clpProves_iff]
  rintro ⟨d⟩
  obtain ⟨ψ, hψ, _⟩ :=
    clpDeriv_bool_sound d (fun _ ↦ false) (fun _ h ↦ absurd h (Finset.notMem_empty _))
  exact Finset.notMem_empty ψ hψ

/-- Unprovability of an unassumed atomic formula: `∅ ⇒ a` is not provable in $\mathrm{CLp}$. -/
theorem not_clpProves_empty_var (a : α) : ¬ CLpProves (∅ : Finset (IntFormula α)) {var a} := by
  classical
  rw [clpProves_iff]
  rintro ⟨d⟩
  obtain ⟨ψ, hψ, hv⟩ :=
    clpDeriv_bool_sound d (fun _ ↦ false) (fun _ h ↦ absurd h (Finset.notMem_empty _))
  rw [Finset.mem_singleton] at hψ
  subst hψ
  rw [eval_var] at hv
  exact Bool.false_ne_true hv

end ProvabilityAndConsistency

end IntFormula

end
