module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurenţiu Leuştean, Dafina Trufaş,
   "Matching logic -- a new axiomatization", arXiv:2506.13801 (v3),
   https://arxiv.org/abs/2506.13801v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13801.Defs

/-!
# Basic Positive Propositional Theorems and Derived Rules in `𝒢ᶜ` (`arXiv:2506.13801v3`)

Formalizes Lemmas 1–5 of Section 1.1.1 (*Propositional connectives*,
`appML-theorems-derived-rules.tex:1-721`) in Laurenţiu Leuştean
and Dafina Trufaş, *"Matching logic -- a new axiomatization"* (`arXiv:2506.13801v3`).

Every theorem and derived rule is first proved in the shared propositional Hilbert subcalculus
`propGcCalculus` (`prop_*`) following the paper's tabular Hilbert derivations, and immediately
exported to the Chapter 1 proof system `gcCalculus` (`gc_*`) via `liftThm`, `liftRule1`, and
`liftRule2` so that Chapter 2 modules over `tdefCalculus` and `tdefSingletonCalculus` can reuse
all propositional derivations directly.

## Main declarations

- `prop_weak_sau_2` .. `prop_weak_sau_3_r2`, `gc_weak_sau_2` .. `gc_weak_sau_3_r2`: the 16
  positive propositional theorems of Lemma 1 (`appML-theorems-derived-rules.tex:8-27`).
- `prop_vp_implies_psi_to_vp` .. `prop_vp_tto_psi_to_chi_and_chi_togamma_imp_vp_tto_psi_to_gamma`,
  `gc_vp_implies_psi_to_vp` .. `gc_vp_tto_psi_to_chi_and_chi_togamma_imp_vp_tto_psi_to_gamma`: the
  18 positive propositional derived rules of Lemma 2 (`appML-theorems-derived-rules.tex:140-184`).
- `prop_vp_to_psi_to_chi_to_psi_to_vp_to_chi` .. `prop_expansion_thm`,
  `gc_vp_to_psi_to_chi_to_psi_to_vp_to_chi` .. `gc_expansion_thm`: the 8 implicational and
  expansion theorems of Lemma 3 (`appML-theorems-derived-rules.tex:402-414`).
- `prop_si_associativity_1` .. `prop_distrib_sau_si_2`, `gc_si_associativity_1` ..
  `gc_distrib_sau_si_2`: the 8 associativity and distributivity theorems of Lemma 4
  (`appML-theorems-derived-rules.tex:498-509`).
- `prop_gamma_vp_to_psi_vp_to_chi_tto_vp_to_psi_to_chi` .. `prop_expansion_extra_premise`,
  `gc_gamma_vp_to_psi_vp_to_chi_tto_vp_to_psi_to_chi` .. `gc_expansion_extra_premise`: the 6
  contextual implicational derived rules of Lemma 5 (`appML-theorems-derived-rules.tex:628-644`),
  including the repaired contravariant implication rule `prop_imp_mono_imp` /
  `gc_psi_to_vp_chi_to_gamma_vp_to_chi_to_psi_to_gamma`.

## Formalization Notes

- At `appML-theorems-derived-rules.tex:634-636`, the displayed hypothesis writes
  covariant `Γ ⊢ φ → ψ` instead of contravariant `Γ ⊢ ψ → φ`, whereas both the equation label and
  Proof Step (1) at `line 670` use `Γ ⊢ ψ → φ`. We formalize the repaired contravariant rule
  following the 10-step proof at `lines 670-680` (see `README.md#formalization-notes` Item 1).
-/

public section

universe u v

namespace Papers.arxiv_2506_13801

open MatchingLogic

section PropositionalBasic

variable {Sym : Type v} {V : Type u}

private theorem propThm {Γ : Set (Pattern Sym V)} {β : Pattern Sym V}
    (h : propGcCalculus.Provable ∅ β) : propGcCalculus.Provable Γ β :=
  h.mono (Set.empty_subset Γ)

private theorem propRule1 {Γ : Set (Pattern Sym V)} {α β : Pattern Sym V}
    (hr : propGcCalculus.Provable {α} β) (hα : propGcCalculus.Provable Γ α) :
    propGcCalculus.Provable Γ β :=
  liftRule1 (.refl _) hr hα

private theorem propRule2 {Γ : Set (Pattern Sym V)} {α₁ α₂ β : Pattern Sym V}
    (hr : propGcCalculus.Provable {α₁, α₂} β) (h₁ : propGcCalculus.Provable Γ α₁)
    (h₂ : propGcCalculus.Provable Γ α₂) : propGcCalculus.Provable Γ β :=
  liftRule2 (.refl _) hr h₁ h₂

private theorem hyp_single (α : Pattern Sym V) : propGcCalculus.Provable {α} α :=
  .hyp (Set.mem_singleton α)

private theorem hyp_pair_left (α₁ α₂ : Pattern Sym V) : propGcCalculus.Provable {α₁, α₂} α₁ :=
  .hyp (Set.mem_insert α₁ {α₂})

private theorem hyp_pair_right (α₁ α₂ : Pattern Sym V) : propGcCalculus.Provable {α₁, α₂} α₂ :=
  .hyp (Set.mem_insert_of_mem α₁ (Set.mem_singleton α₂))

/-! ### Lemma 1 (`appML-theorems-derived-rules.tex:8-27`) -/

/-- Propositional `∅`-theorem for `\label{weak-sau-2}` (`appML-theorems-derived-rules.tex:10`). -/
theorem prop_weak_sau_2 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp ψ (.or φ ψ)) :=
  propGc_syllogism (propGc_ax (.weakening_or ψ φ)) (propGc_ax (.permutation_or ψ φ))

/-- `appML-theorems-derived-rules.tex:10`: `⊢ ψ → φ ∨ ψ`. -/
theorem gc_weak_sau_2 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp ψ (.or φ ψ)) :=
  liftThm propGc_weaker_gc (prop_weak_sau_2 φ ψ)

/-- Propositional `∅`-theorem for `\label{weak-si-2}` (`appML-theorems-derived-rules.tex:11`). -/
theorem prop_weak_si_2 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and φ ψ) ψ) :=
  propGc_syllogism (propGc_ax (.permutation_and φ ψ)) (propGc_ax (.weakening_and ψ φ))

/-- `appML-theorems-derived-rules.tex:11`: `⊢ φ ∧ ψ → ψ`. -/
theorem gc_weak_si_2 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and φ ψ) ψ) :=
  liftThm propGc_weaker_gc (prop_weak_si_2 φ ψ)

/-- Propositional `∅`-theorem for `\label{vp-to-psi-to-vp}`
(`appML-theorems-derived-rules.tex:12`). -/
theorem prop_vp_to_psi_to_vp (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp φ (.imp ψ φ)) :=
  propGc_exportation (propGc_ax (.weakening_and φ ψ))

/-- `appML-theorems-derived-rules.tex:12`: `⊢ φ → (ψ → φ)`. -/
theorem gc_vp_to_psi_to_vp (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp φ (.imp ψ φ)) :=
  liftThm propGc_weaker_gc (prop_vp_to_psi_to_vp φ ψ)

/-- Propositional `∅`-theorem for `\label{vp-to-vp}` (`appML-theorems-derived-rules.tex:13`). -/
theorem prop_vp_to_vp (φ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp φ φ) :=
  propGc_syllogism (propGc_ax (.contraction_and φ)) (propGc_ax (.weakening_and φ φ))

/-- `appML-theorems-derived-rules.tex:13`: `⊢ φ → φ`. -/
theorem gc_vp_to_vp (φ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp φ φ) :=
  liftThm propGc_weaker_gc (prop_vp_to_vp φ)

/-- Propositional `∅`-theorem for `\label{vp-to-psi-to-vpsipsi}`
(`appML-theorems-derived-rules.tex:14`). -/
theorem prop_vp_to_psi_to_vpsipsi (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp φ (.imp ψ (.and φ ψ))) :=
  propGc_exportation (prop_vp_to_vp (.and φ ψ))

/-- `appML-theorems-derived-rules.tex:14`:
`⊢ φ → (ψ → φ ∧ ψ)`. -/
theorem gc_vp_to_psi_to_vpsipsi (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp φ (.imp ψ (.and φ ψ))) :=
  liftThm propGc_weaker_gc (prop_vp_to_psi_to_vpsipsi φ ψ)

/-- Propositional `∅`-theorem for `\label{MP-axiom-1}` (`appML-theorems-derived-rules.tex:15`). -/
theorem prop_mp_axiom_1 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and (.imp φ ψ) φ) ψ) :=
  propGc_importation (prop_vp_to_vp (.imp φ ψ))

/-- `appML-theorems-derived-rules.tex:15`: `⊢ (φ → ψ) ∧ φ → ψ`. -/
theorem gc_mp_axiom_1 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and (.imp φ ψ) φ) ψ) :=
  liftThm propGc_weaker_gc (prop_mp_axiom_1 φ ψ)

/-- Propositional `∅`-theorem for `\label{MP-axiom-2}` (`appML-theorems-derived-rules.tex:16`). -/
theorem prop_mp_axiom_2 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and φ (.imp φ ψ)) ψ) :=
  propGc_syllogism (propGc_ax (.permutation_and φ (.imp φ ψ))) (prop_mp_axiom_1 φ ψ)

/-- `appML-theorems-derived-rules.tex:16`: `⊢ φ ∧ (φ → ψ) → ψ`. -/
theorem gc_mp_axiom_2 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and φ (.imp φ ψ)) ψ) :=
  liftThm propGc_weaker_gc (prop_mp_axiom_2 φ ψ)

/-- Propositional `∅`-theorem for `\label{MP-axiom-3}` (`appML-theorems-derived-rules.tex:17`). -/
theorem prop_mp_axiom_3 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp φ (.imp (.imp φ ψ) ψ)) :=
  propGc_exportation (prop_mp_axiom_2 φ ψ)

/-- `appML-theorems-derived-rules.tex:17`: `⊢ φ → ((φ → ψ) → ψ)`. -/
theorem gc_mp_axiom_3 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp φ (.imp (.imp φ ψ) ψ)) :=
  liftThm propGc_weaker_gc (prop_mp_axiom_3 φ ψ)

/-- Propositional `∅`-theorem for `\label{weak-si-3-l}` (`appML-theorems-derived-rules.tex:18`). -/
theorem prop_weak_si_3_l (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and (.and φ ψ) χ) φ) :=
  propGc_syllogism (propGc_ax (.weakening_and (.and φ ψ) χ)) (propGc_ax (.weakening_and φ ψ))

/-- `appML-theorems-derived-rules.tex:18`: `⊢ (φ ∧ ψ) ∧ χ → φ`. -/
theorem gc_weak_si_3_l (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and (.and φ ψ) χ) φ) :=
  liftThm propGc_weaker_gc (prop_weak_si_3_l φ ψ χ)

/-- Propositional `∅`-theorem for `\label{weak-si-3-l1}` (`appML-theorems-derived-rules.tex:19`). -/
theorem prop_weak_si_3_l1 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and φ (.and ψ χ)) ψ) :=
  propGc_syllogism (prop_weak_si_2 φ (.and ψ χ)) (propGc_ax (.weakening_and ψ χ))

/-- `appML-theorems-derived-rules.tex:19`: `⊢ φ ∧ (ψ ∧ χ) → ψ`. -/
theorem gc_weak_si_3_l1 (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and φ (.and ψ χ)) ψ) :=
  liftThm propGc_weaker_gc (prop_weak_si_3_l1 φ ψ χ)

/-- Propositional `∅`-theorem for `\label{weak-si-3-r}` (`appML-theorems-derived-rules.tex:20`). -/
theorem prop_weak_si_3_r (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and (.and φ ψ) χ) ψ) :=
  propGc_syllogism (propGc_ax (.weakening_and (.and φ ψ) χ)) (prop_weak_si_2 φ ψ)

/-- `appML-theorems-derived-rules.tex:20`: `⊢ (φ ∧ ψ) ∧ χ → ψ`. -/
theorem gc_weak_si_3_r (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and (.and φ ψ) χ) ψ) :=
  liftThm propGc_weaker_gc (prop_weak_si_3_r φ ψ χ)

/-- Propositional `∅`-theorem for `\label{weak-si-3-r1}` (`appML-theorems-derived-rules.tex:21`). -/
theorem prop_weak_si_3_r1 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and φ (.and ψ χ)) χ) :=
  propGc_syllogism (prop_weak_si_2 φ (.and ψ χ)) (prop_weak_si_2 ψ χ)

/-- `appML-theorems-derived-rules.tex:21`: `⊢ φ ∧ (ψ ∧ χ) → χ`. -/
theorem gc_weak_si_3_r1 (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and φ (.and ψ χ)) χ) :=
  liftThm propGc_weaker_gc (prop_weak_si_3_r1 φ ψ χ)

/-- Propositional `∅`-theorem for `\label{weak-sau-3-l1}`
(`appML-theorems-derived-rules.tex:22`). -/
theorem prop_weak_sau_3_l1 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp ψ (.or φ (.or ψ χ))) :=
  propGc_syllogism (propGc_ax (.weakening_or ψ χ)) (prop_weak_sau_2 φ (.or ψ χ))

/-- `appML-theorems-derived-rules.tex:22`: `⊢ ψ → φ ∨ (ψ ∨ χ)`. -/
theorem gc_weak_sau_3_l1 (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp ψ (.or φ (.or ψ χ))) :=
  liftThm propGc_weaker_gc (prop_weak_sau_3_l1 φ ψ χ)

/-- Propositional `∅`-theorem for `\label{weak-sau-3-r1}`
(`appML-theorems-derived-rules.tex:23`). -/
theorem prop_weak_sau_3_r1 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp χ (.or φ (.or ψ χ))) :=
  propGc_syllogism (prop_weak_sau_2 ψ χ) (prop_weak_sau_2 φ (.or ψ χ))

/-- `appML-theorems-derived-rules.tex:23`: `⊢ χ → φ ∨ (ψ ∨ χ)`. -/
theorem gc_weak_sau_3_r1 (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp χ (.or φ (.or ψ χ))) :=
  liftThm propGc_weaker_gc (prop_weak_sau_3_r1 φ ψ χ)

/-- Propositional `∅`-theorem for `\label{weak-sau-3-l2}`
(`appML-theorems-derived-rules.tex:24`). -/
theorem prop_weak_sau_3_l2 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp φ (.or (.or φ ψ) χ)) :=
  propGc_syllogism (propGc_ax (.weakening_or φ ψ)) (propGc_ax (.weakening_or (.or φ ψ) χ))

/-- `appML-theorems-derived-rules.tex:24`: `⊢ φ → (φ ∨ ψ) ∨ χ`. -/
theorem gc_weak_sau_3_l2 (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp φ (.or (.or φ ψ) χ)) :=
  liftThm propGc_weaker_gc (prop_weak_sau_3_l2 φ ψ χ)

/-- Propositional `∅`-theorem for `\label{weak-sau-3-r2}`
(`appML-theorems-derived-rules.tex:25`). -/
theorem prop_weak_sau_3_r2 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp ψ (.or (.or φ ψ) χ)) :=
  propGc_syllogism (prop_weak_sau_2 φ ψ) (propGc_ax (.weakening_or (.or φ ψ) χ))

/-- `appML-theorems-derived-rules.tex:25`: `⊢ ψ → (φ ∨ ψ) ∨ χ`. -/
theorem gc_weak_sau_3_r2 (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp ψ (.or (.or φ ψ) χ)) :=
  liftThm propGc_weaker_gc (prop_weak_sau_3_r2 φ ψ χ)

/-! ### Lemma 2 (`appML-theorems-derived-rules.tex:140-184`) -/

/-- Propositional derivation for `\label{vp-implies-psi-to-vp}`
(`appML-theorems-derived-rules.tex:142-143`). -/
theorem prop_vp_implies_psi_to_vp (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {φ} (.imp ψ φ) :=
  propGc_mp (hyp_single φ) (propThm (prop_vp_to_psi_to_vp φ ψ))

/-- `appML-theorems-derived-rules.tex:142-143`:
`Γ ⊢ φ` implies `Γ ⊢ ψ → φ`. -/
theorem gc_vp_implies_psi_to_vp {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : gcCalculus.Provable Γ φ) : gcCalculus.Provable Γ (.imp ψ φ) :=
  liftRule1 propGc_weaker_gc (prop_vp_implies_psi_to_vp φ ψ) h

/-- Forward propositional derivation for `\label{Gamma-vp-psi-vp-si-psi}`
(`appML-theorems-derived-rules.tex:144-145`). -/
theorem prop_gamma_vp_psi_vp_si_psi_mp (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {φ, ψ} (.and φ ψ) := by
  have h₁ := hyp_pair_left φ ψ
  have h₂ := hyp_pair_right φ ψ
  have h₃ := propThm (Γ := {φ, ψ}) (prop_vp_to_vp (.and φ ψ))
  have h₄ := propGc_exportation h₃
  have h₅ := propGc_mp h₁ h₄
  exact propGc_mp h₂ h₅

/-- Left converse propositional derivation for `\label{Gamma-vp-psi-vp-si-psi}`
(`appML-theorems-derived-rules.tex:144-145`). -/
theorem prop_gamma_vp_psi_vp_si_psi_mpr_left (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {.and φ ψ} φ :=
  propGc_mp (hyp_single (.and φ ψ)) (propGc_ax (.weakening_and φ ψ))

/-- Right converse propositional derivation for `\label{Gamma-vp-psi-vp-si-psi}`
(`appML-theorems-derived-rules.tex:144-145`). -/
theorem prop_gamma_vp_psi_vp_si_psi_mpr_right (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {.and φ ψ} ψ :=
  propGc_mp (hyp_single (.and φ ψ)) (propThm (prop_weak_si_2 φ ψ))

/-- `appML-theorems-derived-rules.tex:144-145`:
`Γ ⊢ φ` and `Γ ⊢ ψ` iff `Γ ⊢ φ ∧ ψ`. -/
theorem gc_gamma_vp_psi_vp_si_psi {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V} :
    gcCalculus.Provable Γ φ ∧ gcCalculus.Provable Γ ψ ↔ gcCalculus.Provable Γ (.and φ ψ) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ liftRule2 propGc_weaker_gc (prop_gamma_vp_psi_vp_si_psi_mp φ ψ) h₁ h₂,
    fun h ↦ ⟨liftRule1 propGc_weaker_gc (prop_gamma_vp_psi_vp_si_psi_mpr_left φ ψ) h,
      liftRule1 propGc_weaker_gc (prop_gamma_vp_psi_vp_si_psi_mpr_right φ ψ) h⟩⟩

/-- Propositional derivation for `\label{expansion-2}`
(`appML-theorems-derived-rules.tex:146-147`). -/
theorem prop_expansion_2 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ} (.imp (.or φ χ) (.or ψ χ)) := by
  have h₂ := propGc_expansion χ (hyp_single (.imp φ ψ))
  have h₄ := propGc_syllogism (propGc_ax (.permutation_or φ χ)) h₂
  exact propGc_syllogism h₄ (propGc_ax (.permutation_or χ ψ))

/-- `appML-theorems-derived-rules.tex:146-147`:
`Γ ⊢ φ → ψ` implies `Γ ⊢ φ ∨ χ → ψ ∨ χ`. -/
theorem gc_expansion_2 {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp (.or φ χ) (.or ψ χ)) :=
  liftRule1 propGc_weaker_gc (prop_expansion_2 φ ψ χ) h

/-- First propositional derivation for `\label{vp-psi-vp-to-psi-implies two}`
(`appML-theorems-derived-rules.tex:148-149`). -/
theorem prop_vp_psi_vp_to_psi_implies_two_left (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ} (.imp (.or φ ψ) ψ) :=
  propGc_syllogism (propRule1 (prop_expansion_2 φ ψ ψ) (hyp_single (.imp φ ψ)))
    (propGc_ax (.contraction_or ψ))

/-- Second propositional derivation for `\label{vp-psi-vp-to-psi-implies two}`
(`appML-theorems-derived-rules.tex:148-149`). -/
theorem prop_vp_psi_vp_to_psi_implies_two_right (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ} (.imp (.or ψ φ) ψ) :=
  propGc_syllogism (propGc_expansion ψ (hyp_single (.imp φ ψ)))
    (propGc_ax (.contraction_or ψ))

/-- `appML-theorems-derived-rules.tex:148-149`:
`Γ ⊢ φ → ψ` implies `Γ ⊢ φ ∨ ψ → ψ` and `Γ ⊢ ψ ∨ φ → ψ`. -/
theorem gc_vp_psi_vp_to_psi_implies_two {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp (.or φ ψ) ψ) ∧ gcCalculus.Provable Γ (.imp (.or ψ φ) ψ) :=
  ⟨liftRule1 propGc_weaker_gc (prop_vp_psi_vp_to_psi_implies_two_left φ ψ) h,
    liftRule1 propGc_weaker_gc (prop_vp_psi_vp_to_psi_implies_two_right φ ψ) h⟩

/-- First propositional derivation for `\label{vp-to-psi-imp-vp-si-chi-to-psi}`
(`appML-theorems-derived-rules.tex:150-151`). -/
theorem prop_vp_to_psi_imp_vp_si_chi_to_psi_left (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ} (.imp (.and φ χ) ψ) :=
  propGc_syllogism (propGc_ax (.weakening_and φ χ)) (hyp_single (.imp φ ψ))

/-- Second propositional derivation for `\label{vp-to-psi-imp-vp-si-chi-to-psi}`
(`appML-theorems-derived-rules.tex:150-151`). -/
theorem prop_vp_to_psi_imp_vp_si_chi_to_psi_right (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ} (.imp (.and χ φ) ψ) :=
  propGc_syllogism (propThm (prop_weak_si_2 χ φ)) (hyp_single (.imp φ ψ))

/-- `appML-theorems-derived-rules.tex:150-151`:
`Γ ⊢ φ → ψ` implies `Γ ⊢ φ ∧ χ → ψ` and `Γ ⊢ χ ∧ φ → ψ`. -/
theorem gc_vp_to_psi_imp_vp_si_chi_to_psi {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp (.and φ χ) ψ) ∧ gcCalculus.Provable Γ (.imp (.and χ φ) ψ) :=
  ⟨liftRule1 propGc_weaker_gc (prop_vp_to_psi_imp_vp_si_chi_to_psi_left φ ψ χ) h,
    liftRule1 propGc_weaker_gc (prop_vp_to_psi_imp_vp_si_chi_to_psi_right φ ψ χ) h⟩

/-- Forward propositional derivation for `\label{vp-to-psi-si-vp-to-chi-implies-vp-to-psi-si-chi}`
(`appML-theorems-derived-rules.tex:152-153`). -/
theorem prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ, .imp φ χ} (.imp φ (.and ψ χ)) := by
  have h₂ := propGc_exportation
    (propThm (Γ := {.imp φ ψ, .imp φ χ}) (prop_vp_to_vp (.and ψ χ)))
  have h₄ := propGc_syllogism (hyp_pair_left (.imp φ ψ) (.imp φ χ)) h₂
  have h₇ := propGc_syllogism (propGc_ax (.permutation_and χ φ)) (propGc_importation h₄)
  have h₁₀ := propGc_syllogism (hyp_pair_right (.imp φ ψ) (.imp φ χ)) (propGc_exportation h₇)
  exact propGc_syllogism (propGc_ax (.contraction_and φ)) (propGc_importation h₁₀)

/-- Left converse propositional derivation for
`\label{vp-to-psi-si-vp-to-chi-implies-vp-to-psi-si-chi}`
(`appML-theorems-derived-rules.tex:152-153`). -/
theorem prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mpr_left (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ (.and ψ χ)} (.imp φ ψ) :=
  propGc_syllogism (hyp_single (.imp φ (.and ψ χ))) (propGc_ax (.weakening_and ψ χ))

/-- Right converse propositional derivation for
`\label{vp-to-psi-si-vp-to-chi-implies-vp-to-psi-si-chi}`
(`appML-theorems-derived-rules.tex:152-153`). -/
theorem prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mpr_right (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ (.and ψ χ)} (.imp φ χ) :=
  propGc_syllogism (hyp_single (.imp φ (.and ψ χ))) (propThm (prop_weak_si_2 ψ χ))

/-- `appML-theorems-derived-rules.tex:152-153`:
`Γ ⊢ φ → ψ` and `Γ ⊢ φ → χ` iff `Γ ⊢ φ → ψ ∧ χ`. -/
theorem gc_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi
    {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V} :
    gcCalculus.Provable Γ (.imp φ ψ) ∧ gcCalculus.Provable Γ (.imp φ χ) ↔
      gcCalculus.Provable Γ (.imp φ (.and ψ χ)) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ liftRule2 propGc_weaker_gc
      (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp φ ψ χ) h₁ h₂,
    fun h ↦ ⟨liftRule1 propGc_weaker_gc
        (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mpr_left φ ψ χ) h,
      liftRule1 propGc_weaker_gc
        (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mpr_right φ ψ χ) h⟩⟩

/-- Propositional derivation for `\label{vp-to-chi-and-psi-to-chi-implies-vp-sau-psi-to-chi}`
(`appML-theorems-derived-rules.tex:154-155`). -/
theorem prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ χ, .imp ψ χ} (.imp (.or φ ψ) χ) := by
  have h₂ := propRule1 (prop_vp_psi_vp_to_psi_implies_two_left φ χ)
    (hyp_pair_left (.imp φ χ) (.imp ψ χ))
  have h₄ := propGc_expansion φ (hyp_pair_right (.imp φ χ) (.imp ψ χ))
  exact propGc_syllogism h₄ h₂

/-- `appML-theorems-derived-rules.tex:154-155`:
`Γ ⊢ φ → χ` and `Γ ⊢ ψ → χ` imply `Γ ⊢ φ ∨ ψ → χ`. -/
theorem gc_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi
    {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (.imp φ χ)) (h₂ : gcCalculus.Provable Γ (.imp ψ χ)) :
    gcCalculus.Provable Γ (.imp (.or φ ψ) χ) :=
  liftRule2 propGc_weaker_gc (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi φ ψ χ) h₁ h₂

/-- Propositional derivation for `\label{Gamma-vp-to-psi-imp-Gamma-chi-to-vp-chi-to-psi}`
(`appML-theorems-derived-rules.tex:156-157`). -/
theorem prop_gamma_vp_to_psi_imp_gamma_chi_to_vp_chi_to_psi (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ} (.imp (.imp χ φ) (.imp χ ψ)) :=
  propGc_exportation
    (propGc_syllogism (propThm (prop_mp_axiom_1 χ φ)) (hyp_single (.imp φ ψ)))

/-- `appML-theorems-derived-rules.tex:156-157`:
`Γ ⊢ φ → ψ` implies `Γ ⊢ (χ → φ) → (χ → ψ)`. -/
theorem gc_gamma_vp_to_psi_imp_gamma_chi_to_vp_chi_to_psi
    {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp (.imp χ φ) (.imp χ ψ)) :=
  liftRule1 propGc_weaker_gc (prop_gamma_vp_to_psi_imp_gamma_chi_to_vp_chi_to_psi φ ψ χ) h

/-- Propositional derivation for `\label{psi-to-vp-chi-to-gamma-vp-si-chi-to-psi-si-gamma}`
(`appML-theorems-derived-rules.tex:158-160`). -/
theorem prop_psi_to_vp_chi_to_gamma_vp_si_chi_to_psi_si_gamma (φ ψ χ γ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ, .imp χ γ} (.imp (.and φ χ) (.and ψ γ)) := by
  have h₃ := propRule1 (prop_vp_to_psi_imp_vp_si_chi_to_psi_left φ ψ χ)
    (hyp_pair_left (.imp φ ψ) (.imp χ γ))
  have h₄ := propRule1 (prop_vp_to_psi_imp_vp_si_chi_to_psi_right χ γ φ)
    (hyp_pair_right (.imp φ ψ) (.imp χ γ))
  exact propRule2 (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (.and φ χ) ψ γ) h₃ h₄

/-- `appML-theorems-derived-rules.tex:158-160`:
`Γ ⊢ φ → ψ` and `Γ ⊢ χ → γ` imply `Γ ⊢ φ ∧ χ → ψ ∧ γ`. -/
theorem gc_psi_to_vp_chi_to_gamma_vp_si_chi_to_psi_si_gamma
    {Γ : Set (Pattern Sym V)} {φ ψ χ γ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (.imp φ ψ)) (h₂ : gcCalculus.Provable Γ (.imp χ γ)) :
    gcCalculus.Provable Γ (.imp (.and φ χ) (.and ψ γ)) :=
  liftRule2 propGc_weaker_gc
    (prop_psi_to_vp_chi_to_gamma_vp_si_chi_to_psi_si_gamma φ ψ χ γ) h₁ h₂

/-- Propositional derivation for `\label{vp-to-psi-and-chi-to-gamma-implies-sau}`
(`appML-theorems-derived-rules.tex:161-162`). -/
theorem prop_vp_to_psi_and_chi_to_gamma_implies_sau (φ ψ χ γ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ, .imp χ γ} (.imp (.or φ χ) (.or ψ γ)) := by
  have h₄ := propGc_syllogism (hyp_pair_left (.imp φ ψ) (.imp χ γ))
    (propGc_ax (.weakening_or ψ γ))
  have h₆ := propGc_syllogism (hyp_pair_right (.imp φ ψ) (.imp χ γ))
    (propThm (prop_weak_sau_2 ψ γ))
  exact propRule2 (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi φ χ (.or ψ γ)) h₄ h₆

/-- `appML-theorems-derived-rules.tex:161-162`:
`Γ ⊢ φ → ψ` and `Γ ⊢ χ → γ` imply `Γ ⊢ φ ∨ χ → ψ ∨ γ`. -/
theorem gc_vp_to_psi_and_chi_to_gamma_implies_sau
    {Γ : Set (Pattern Sym V)} {φ ψ χ γ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (.imp φ ψ)) (h₂ : gcCalculus.Provable Γ (.imp χ γ)) :
    gcCalculus.Provable Γ (.imp (.or φ χ) (.or ψ γ)) :=
  liftRule2 propGc_weaker_gc (prop_vp_to_psi_and_chi_to_gamma_implies_sau φ ψ χ γ) h₁ h₂

/-- Propositional derivation for `\label{vp-si-psi-implies-chi-perm}`
(`appML-theorems-derived-rules.tex:163-164`). -/
theorem prop_vp_si_psi_implies_chi_perm (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp (.and φ ψ) χ} (.imp (.and ψ φ) χ) :=
  propGc_syllogism (propGc_ax (.permutation_and ψ φ)) (hyp_single (.imp (.and φ ψ) χ))

/-- `appML-theorems-derived-rules.tex:163-164`:
`Γ ⊢ φ ∧ ψ → χ` implies `Γ ⊢ ψ ∧ φ → χ`. -/
theorem gc_vp_si_psi_implies_chi_perm {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp (.and φ ψ) χ)) :
    gcCalculus.Provable Γ (.imp (.and ψ φ) χ) :=
  liftRule1 propGc_weaker_gc (prop_vp_si_psi_implies_chi_perm φ ψ χ) h

/-- Propositional derivation for `\label{vp-implies-psi-implies-chi-perm}`
(`appML-theorems-derived-rules.tex:165-166`). -/
theorem prop_vp_implies_psi_implies_chi_perm (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ (.imp ψ χ)} (.imp (.and ψ φ) χ) :=
  propRule1 (prop_vp_si_psi_implies_chi_perm φ ψ χ)
    (propGc_importation (hyp_single (.imp φ (.imp ψ χ))))

/-- `appML-theorems-derived-rules.tex:165-166`:
`Γ ⊢ φ → (ψ → χ)` implies `Γ ⊢ ψ ∧ φ → χ`. -/
theorem gc_vp_implies_psi_implies_chi_perm {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp φ (.imp ψ χ))) :
    gcCalculus.Provable Γ (.imp (.and ψ φ) χ) :=
  liftRule1 propGc_weaker_gc (prop_vp_implies_psi_implies_chi_perm φ ψ χ) h

/-- Propositional derivation for `\label{vp-to-psi-to-chi--psi-to-vp-to-chi}`
(`appML-theorems-derived-rules.tex:167-168`). -/
theorem prop_vp_to_psi_to_chi_psi_to_vp_to_chi (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ (.imp ψ χ)} (.imp ψ (.imp φ χ)) :=
  propGc_exportation
    (propRule1 (prop_vp_implies_psi_implies_chi_perm φ ψ χ) (hyp_single (.imp φ (.imp ψ χ))))

/-- `appML-theorems-derived-rules.tex:167-168`:
`Γ ⊢ φ → (ψ → χ)` implies `Γ ⊢ ψ → (φ → χ)`. -/
theorem gc_vp_to_psi_to_chi_psi_to_vp_to_chi {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp φ (.imp ψ χ))) :
    gcCalculus.Provable Γ (.imp ψ (.imp φ χ)) :=
  liftRule1 propGc_weaker_gc (prop_vp_to_psi_to_chi_psi_to_vp_to_chi φ ψ χ) h

/-- First propositional derivation for
`\label{Gamma-vp-to-psi-imp-Gamma-vp-si-chi-to-psi-si-chi}`
(`appML-theorems-derived-rules.tex:169-171`). -/
theorem prop_gamma_vp_to_psi_imp_gamma_vp_si_chi_to_psi_si_chi_left (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ} (.imp (.and φ χ) (.and ψ χ)) := by
  have h₃ := propGc_syllogism (propGc_ax (.weakening_and φ χ)) (hyp_single (.imp φ ψ))
  have h₄ := propThm (Γ := {.imp φ ψ}) (prop_weak_si_2 φ χ)
  exact propRule2 (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (.and φ χ) ψ χ) h₃ h₄

/-- Second propositional derivation for
`\label{Gamma-vp-to-psi-imp-Gamma-vp-si-chi-to-psi-si-chi}`
(`appML-theorems-derived-rules.tex:169-171`). -/
theorem prop_gamma_vp_to_psi_imp_gamma_vp_si_chi_to_psi_si_chi_right (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ} (.imp (.and χ φ) (.and χ ψ)) := by
  have h₃ := propGc_syllogism (propThm (prop_weak_si_2 χ φ)) (hyp_single (.imp φ ψ))
  have h₄ := propGc_ax (Γ := {.imp φ ψ}) (.weakening_and χ φ)
  exact propRule2 (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (.and χ φ) χ ψ) h₄ h₃

/-- `appML-theorems-derived-rules.tex:169-171`:
`Γ ⊢ φ → ψ` implies `Γ ⊢ φ ∧ χ → ψ ∧ χ` and `Γ ⊢ χ ∧ φ → χ ∧ ψ`. -/
theorem gc_gamma_vp_to_psi_imp_gamma_vp_si_chi_to_psi_si_chi
    {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp (.and φ χ) (.and ψ χ)) ∧
      gcCalculus.Provable Γ (.imp (.and χ φ) (.and χ ψ)) :=
  ⟨liftRule1 propGc_weaker_gc
      (prop_gamma_vp_to_psi_imp_gamma_vp_si_chi_to_psi_si_chi_left φ ψ χ) h,
    liftRule1 propGc_weaker_gc
      (prop_gamma_vp_to_psi_imp_gamma_vp_si_chi_to_psi_si_chi_right φ ψ χ) h⟩

/-- Propositional derivation for `\label{vp-to-psi-imp-psi-to-chi-tto-vp-to-chi}`
(`appML-theorems-derived-rules.tex:172-173`). -/
theorem prop_vp_to_psi_imp_psi_to_chi_tto_vp_to_chi (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ} (.imp (.imp ψ χ) (.imp φ χ)) := by
  have h₃ := propRule2
    (prop_psi_to_vp_chi_to_gamma_vp_si_chi_to_psi_si_gamma φ ψ (.imp ψ χ) (.imp ψ χ))
    (hyp_single (.imp φ ψ)) (propThm (prop_vp_to_vp (.imp ψ χ)))
  have h₅ := propGc_syllogism h₃ (propThm (prop_mp_axiom_2 ψ χ))
  exact propGc_exportation (propRule1 (prop_vp_si_psi_implies_chi_perm φ (.imp ψ χ) χ) h₅)

/-- `appML-theorems-derived-rules.tex:172-173`:
`Γ ⊢ φ → ψ` implies `Γ ⊢ (ψ → χ) → (φ → χ)`. -/
theorem gc_vp_to_psi_imp_psi_to_chi_tto_vp_to_chi
    {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp (.imp ψ χ) (.imp φ χ)) :=
  liftRule1 propGc_weaker_gc (prop_vp_to_psi_imp_psi_to_chi_tto_vp_to_chi φ ψ χ) h

/-- First propositional derivation for `\label{vp-vp-si-psi-implies-two}`
(`appML-theorems-derived-rules.tex:174-176`). -/
theorem prop_vp_vp_si_psi_implies_two_left (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ} (.imp φ (.and φ ψ)) :=
  propRule2 (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp φ φ ψ)
    (propThm (prop_vp_to_vp φ)) (hyp_single (.imp φ ψ))

/-- Second propositional derivation for `\label{vp-vp-si-psi-implies-two}`
(`appML-theorems-derived-rules.tex:174-176`). -/
theorem prop_vp_vp_si_psi_implies_two_right (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ} (.imp φ (.and ψ φ)) :=
  propRule2 (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp φ ψ φ)
    (hyp_single (.imp φ ψ)) (propThm (prop_vp_to_vp φ))

/-- `appML-theorems-derived-rules.tex:174-176`:
`Γ ⊢ φ → ψ` implies `Γ ⊢ φ → φ ∧ ψ` and `Γ ⊢ φ → ψ ∧ φ`. -/
theorem gc_vp_vp_si_psi_implies_two {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp φ (.and φ ψ)) ∧ gcCalculus.Provable Γ (.imp φ (.and ψ φ)) :=
  ⟨liftRule1 propGc_weaker_gc (prop_vp_vp_si_psi_implies_two_left φ ψ) h,
    liftRule1 propGc_weaker_gc (prop_vp_vp_si_psi_implies_two_right φ ψ) h⟩

/-- Propositional derivation for `\label{vp-to-psi-and-vp-to-psi-to-chi-implies-vp-to-chi}`
(`appML-theorems-derived-rules.tex:177-179`). -/
theorem prop_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ, .imp φ (.imp ψ χ)} (.imp φ χ) := by
  have h₂ := propRule1 (prop_vp_vp_si_psi_implies_two_left φ ψ)
    (hyp_pair_left (.imp φ ψ) (.imp φ (.imp ψ χ)))
  have h₄ := propGc_importation (hyp_pair_right (.imp φ ψ) (.imp φ (.imp ψ χ)))
  exact propGc_syllogism h₂ h₄

/-- `appML-theorems-derived-rules.tex:177-179`:
`Γ ⊢ φ → ψ` and `Γ ⊢ φ → (ψ → χ)` imply `Γ ⊢ φ → χ`. -/
theorem gc_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi
    {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (.imp φ ψ))
    (h₂ : gcCalculus.Provable Γ (.imp φ (.imp ψ χ))) :
    gcCalculus.Provable Γ (.imp φ χ) :=
  liftRule2 propGc_weaker_gc
    (prop_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi φ ψ χ) h₁ h₂

/-- Propositional derivation for `\label{vp-tto-psi-to-chi-and-chi-togamma-imp-vp-tto-psi-to-gamma}`
(`appML-theorems-derived-rules.tex:180-182`). -/
theorem prop_vp_tto_psi_to_chi_and_chi_togamma_imp_vp_tto_psi_to_gamma (φ ψ χ γ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ (.imp ψ χ), .imp χ γ} (.imp φ (.imp ψ γ)) := by
  have h₃ := propGc_importation (hyp_pair_left (.imp φ (.imp ψ χ)) (.imp χ γ))
  have h₄ := propGc_syllogism h₃ (hyp_pair_right (.imp φ (.imp ψ χ)) (.imp χ γ))
  exact propGc_exportation h₄

/-- `appML-theorems-derived-rules.tex:180-182`:
`Γ ⊢ φ → (ψ → χ)` and `Γ ⊢ χ → γ` imply `Γ ⊢ φ → (ψ → γ)`. -/
theorem gc_vp_tto_psi_to_chi_and_chi_togamma_imp_vp_tto_psi_to_gamma
    {Γ : Set (Pattern Sym V)} {φ ψ χ γ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (.imp φ (.imp ψ χ)))
    (h₂ : gcCalculus.Provable Γ (.imp χ γ)) :
    gcCalculus.Provable Γ (.imp φ (.imp ψ γ)) :=
  liftRule2 propGc_weaker_gc
    (prop_vp_tto_psi_to_chi_and_chi_togamma_imp_vp_tto_psi_to_gamma φ ψ χ γ) h₁ h₂

/-! ### Lemma 3 (`appML-theorems-derived-rules.tex:402-414`) -/

/-- Propositional `∅`-theorem for `\label{vp-to-psi-to-chi-to-psi-to-vp-to-chi}`
(`appML-theorems-derived-rules.tex:404`). -/
theorem prop_vp_to_psi_to_chi_to_psi_to_vp_to_chi (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.imp φ (.imp ψ χ)) (.imp ψ (.imp φ χ))) := by
  let γ : Pattern Sym V := .and (.and (.imp φ (.imp ψ χ)) ψ) φ
  have h₁ := prop_weak_si_3_l (.imp φ (.imp ψ χ)) ψ φ
  have h₂ := prop_weak_si_2 (.and (.imp φ (.imp ψ χ)) ψ) φ
  have h₃ := propRule2
    (prop_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi γ φ (.imp ψ χ)) h₂ h₁
  have h₄ := prop_weak_si_3_r (.imp φ (.imp ψ χ)) ψ φ
  have h₅ := propRule2 (prop_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi γ ψ χ) h₄ h₃
  exact propGc_exportation (propGc_exportation h₅)

/-- `appML-theorems-derived-rules.tex:404`:
`⊢ (φ → (ψ → χ)) → (ψ → (φ → χ))`. -/
theorem gc_vp_to_psi_to_chi_to_psi_to_vp_to_chi (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.imp φ (.imp ψ χ)) (.imp ψ (.imp φ χ))) :=
  liftThm propGc_weaker_gc (prop_vp_to_psi_to_chi_to_psi_to_vp_to_chi φ ψ χ)

/-- Propositional `∅`-theorem for `\label{vp-si-vp-to-psi-chi-implies}`
(`appML-theorems-derived-rules.tex:405-406`). -/
theorem prop_vp_si_vp_to_psi_chi_implies (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.imp (.and φ (.imp φ ψ)) χ) (.imp (.and φ ψ) χ)) := by
  have h₃ := propRule2
    (prop_psi_to_vp_chi_to_gamma_vp_si_chi_to_psi_si_gamma φ φ ψ (.imp φ ψ))
    (prop_vp_to_vp φ) (prop_vp_to_psi_to_vp ψ φ)
  exact propRule1 (prop_vp_to_psi_imp_psi_to_chi_tto_vp_to_chi (.and φ ψ) (.and φ (.imp φ ψ)) χ) h₃

/-- `appML-theorems-derived-rules.tex:405-406`:
`⊢ (φ ∧ (φ → ψ) → χ) → (φ ∧ ψ → χ)`. -/
theorem gc_vp_si_vp_to_psi_chi_implies (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.imp (.and φ (.imp φ ψ)) χ) (.imp (.and φ ψ) χ)) :=
  liftThm propGc_weaker_gc (prop_vp_si_vp_to_psi_chi_implies φ ψ χ)

/-- Propositional `∅`-theorem for `\label{vp-si-psi-to-chi-to-vp-to-psi-to-chi}`
(`appML-theorems-derived-rules.tex:407`). -/
theorem prop_vp_si_psi_to_chi_to_vp_to_psi_to_chi (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.imp (.and φ ψ) χ) (.imp φ (.imp ψ χ))) := by
  let γ : Pattern Sym V := .and (.and (.imp (.and φ ψ) χ) φ) ψ
  have h₁ := prop_weak_si_3_l (.imp (.and φ ψ) χ) φ ψ
  have h₂ := prop_weak_si_3_r (.imp (.and φ ψ) χ) φ ψ
  have h₃ := prop_weak_si_2 (.and (.imp (.and φ ψ) χ) φ) ψ
  have h₄ := propRule2 (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp γ φ ψ) h₂ h₃
  have h₅ := propRule2
    (prop_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi γ (.and φ ψ) χ) h₄ h₁
  exact propGc_exportation (propGc_exportation h₅)

/-- `appML-theorems-derived-rules.tex:407`:
`⊢ (φ ∧ ψ → χ) → (φ → (ψ → χ))`. -/
theorem gc_vp_si_psi_to_chi_to_vp_to_psi_to_chi (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.imp (.and φ ψ) χ) (.imp φ (.imp ψ χ))) :=
  liftThm propGc_weaker_gc (prop_vp_si_psi_to_chi_to_vp_to_psi_to_chi φ ψ χ)

/-- Propositional `∅`-theorem for `\label{vp-to-psi-to-chi-si-vp-to-psi-si-vp-to-chi}`
(`appML-theorems-derived-rules.tex:408`). -/
theorem prop_vp_to_psi_to_chi_si_vp_to_psi_si_vp_to_chi (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and (.and (.imp φ (.imp ψ χ)) (.imp φ ψ)) φ) χ) := by
  let π : Pattern Sym V := .and (.and (.imp φ (.imp ψ χ)) (.imp φ ψ)) φ
  have h₁ := prop_weak_si_2 (.and (.imp φ (.imp ψ χ)) (.imp φ ψ)) φ
  have h₂ := prop_weak_si_3_r (.imp φ (.imp ψ χ)) (.imp φ ψ) φ
  have h₃ := prop_weak_si_3_l (.imp φ (.imp ψ χ)) (.imp φ ψ) φ
  have h₄ := propRule2 (prop_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi π φ ψ) h₁ h₂
  have h₅ := propRule2
    (prop_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi π φ (.imp ψ χ)) h₁ h₃
  exact propRule2 (prop_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi π ψ χ) h₄ h₅

/-- `appML-theorems-derived-rules.tex:408`:
`⊢ ((φ → (ψ → χ)) ∧ (φ → ψ)) ∧ φ → χ`. -/
theorem gc_vp_to_psi_to_chi_si_vp_to_psi_si_vp_to_chi (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and (.and (.imp φ (.imp ψ χ)) (.imp φ ψ)) φ) χ) :=
  liftThm propGc_weaker_gc (prop_vp_to_psi_to_chi_si_vp_to_psi_si_vp_to_chi φ ψ χ)

/-- Propositional `∅`-theorem for `\label{vp-to-psi-to-chi-to-vp-to-psi-to-vp-to-chi}`
(`appML-theorems-derived-rules.tex:409`). -/
theorem prop_vp_to_psi_to_chi_to_vp_to_psi_to_vp_to_chi (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))) :=
  propGc_exportation
    (propGc_exportation (prop_vp_to_psi_to_chi_si_vp_to_psi_si_vp_to_chi φ ψ χ))

/-- `appML-theorems-derived-rules.tex:409`:
`⊢ (φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
theorem gc_vp_to_psi_to_chi_to_vp_to_psi_to_vp_to_chi (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))) :=
  liftThm propGc_weaker_gc (prop_vp_to_psi_to_chi_to_vp_to_psi_to_vp_to_chi φ ψ χ)

/-- Propositional `∅`-theorem for `\label{vp-psi-chi-tranzitivity-ra}`
(`appML-theorems-derived-rules.tex:410`). -/
theorem prop_vp_psi_chi_tranzitivity_ra (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.imp φ ψ) (.imp (.imp ψ χ) (.imp φ χ))) := by
  let γ : Pattern Sym V := .and (.and (.imp φ ψ) (.imp ψ χ)) φ
  have h₁ := prop_weak_si_3_l (.imp φ ψ) (.imp ψ χ) φ
  have h₂ := prop_weak_si_2 (.and (.imp φ ψ) (.imp ψ χ)) φ
  have h₃ := propRule2 (prop_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi γ φ ψ) h₂ h₁
  have h₄ := prop_weak_si_3_r (.imp φ ψ) (.imp ψ χ) φ
  have h₅ := propRule2 (prop_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi γ ψ χ) h₃ h₄
  exact propGc_exportation (propGc_exportation h₅)

/-- `appML-theorems-derived-rules.tex:410`:
`⊢ (φ → ψ) → ((ψ → χ) → (φ → χ))`. -/
theorem gc_vp_psi_chi_tranzitivity_ra (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.imp φ ψ) (.imp (.imp ψ χ) (.imp φ χ))) :=
  liftThm propGc_weaker_gc (prop_vp_psi_chi_tranzitivity_ra φ ψ χ)

/-- Propositional `∅`-theorem for `\label{vp-to-psi-tto-chi-to-vp-chi-to-psi}`
(`appML-theorems-derived-rules.tex:411`). -/
theorem prop_vp_to_psi_tto_chi_to_vp_chi_to_psi (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.imp φ ψ) (.imp (.imp χ φ) (.imp χ ψ))) :=
  propRule1 (prop_vp_to_psi_to_chi_psi_to_vp_to_chi (.imp χ φ) (.imp φ ψ) (.imp χ ψ))
    (prop_vp_psi_chi_tranzitivity_ra χ φ ψ)

/-- `appML-theorems-derived-rules.tex:411`:
`⊢ (φ → ψ) → ((χ → φ) → (χ → ψ))`. -/
theorem gc_vp_to_psi_tto_chi_to_vp_chi_to_psi (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.imp φ ψ) (.imp (.imp χ φ) (.imp χ ψ))) :=
  liftThm propGc_weaker_gc (prop_vp_to_psi_tto_chi_to_vp_chi_to_psi φ ψ χ)

/-- Propositional `∅`-theorem for `\label{expansion-thm}`
(`appML-theorems-derived-rules.tex:412`). -/
theorem prop_expansion_thm (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.imp φ ψ) (.imp (.or χ φ) (.or χ ψ))) := by
  have h₃ := propRule2
    (prop_vp_tto_psi_to_chi_and_chi_togamma_imp_vp_tto_psi_to_gamma φ (.imp φ ψ) ψ (.or χ ψ))
    (prop_mp_axiom_3 φ ψ) (prop_weak_sau_2 χ ψ)
  have h₆ := propGc_syllogism (propGc_ax (.weakening_or χ ψ))
    (prop_vp_to_psi_to_vp (.or χ ψ) (.imp φ ψ))
  have h₇ := propRule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi χ φ (.imp (.imp φ ψ) (.or χ ψ)))
    h₆ h₃
  exact propRule1 (prop_vp_to_psi_to_chi_psi_to_vp_to_chi (.or χ φ) (.imp φ ψ) (.or χ ψ)) h₇

/-- `appML-theorems-derived-rules.tex:412`:
`⊢ (φ → ψ) → (χ ∨ φ → χ ∨ ψ)`. -/
theorem gc_expansion_thm (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.imp φ ψ) (.imp (.or χ φ) (.or χ ψ))) :=
  liftThm propGc_weaker_gc (prop_expansion_thm φ ψ χ)

/-! ### Lemma 4 (`appML-theorems-derived-rules.tex:498-509`) -/

/-- Propositional `∅`-theorem for `\label{si-associativity-1}`
(`appML-theorems-derived-rules.tex:500`). -/
theorem prop_si_associativity_1 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and (.and φ ψ) χ) (.and φ (.and ψ χ))) := by
  have h₄ := propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (.and (.and φ ψ) χ) ψ χ)
    (prop_weak_si_3_r φ ψ χ) (prop_weak_si_2 (.and φ ψ) χ)
  exact propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (.and (.and φ ψ) χ) φ (.and ψ χ))
    (prop_weak_si_3_l φ ψ χ) h₄

/-- `appML-theorems-derived-rules.tex:500`:
`⊢ (φ ∧ ψ) ∧ χ → φ ∧ (ψ ∧ χ)`. -/
theorem gc_si_associativity_1 (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and (.and φ ψ) χ) (.and φ (.and ψ χ))) :=
  liftThm propGc_weaker_gc (prop_si_associativity_1 φ ψ χ)

/-- Propositional `∅`-theorem for `\label{si-associativity-2}`
(`appML-theorems-derived-rules.tex:501`). -/
theorem prop_si_associativity_2 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and φ (.and ψ χ)) (.and (.and φ ψ) χ)) := by
  have h₄ := propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (.and φ (.and ψ χ)) φ ψ)
    (propGc_ax (.weakening_and φ (.and ψ χ))) (prop_weak_si_3_l1 φ ψ χ)
  exact propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (.and φ (.and ψ χ)) (.and φ ψ) χ)
    h₄ (prop_weak_si_3_r1 φ ψ χ)

/-- `appML-theorems-derived-rules.tex:501`:
`⊢ φ ∧ (ψ ∧ χ) → (φ ∧ ψ) ∧ χ`. -/
theorem gc_si_associativity_2 (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and φ (.and ψ χ)) (.and (.and φ ψ) χ)) :=
  liftThm propGc_weaker_gc (prop_si_associativity_2 φ ψ χ)

/-- Propositional `∅`-theorem for `\label{sau-associativity-1}`
(`appML-theorems-derived-rules.tex:502`). -/
theorem prop_sau_associativity_1 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.or (.or φ ψ) χ) (.or φ (.or ψ χ))) := by
  have h₄ := propRule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi φ ψ (.or φ (.or ψ χ)))
    (propGc_ax (.weakening_or φ (.or ψ χ))) (prop_weak_sau_3_l1 φ ψ χ)
  exact propRule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi (.or φ ψ) χ (.or φ (.or ψ χ)))
    h₄ (prop_weak_sau_3_r1 φ ψ χ)

/-- `appML-theorems-derived-rules.tex:502`:
`⊢ (φ ∨ ψ) ∨ χ → φ ∨ (ψ ∨ χ)`. -/
theorem gc_sau_associativity_1 (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.or (.or φ ψ) χ) (.or φ (.or ψ χ))) :=
  liftThm propGc_weaker_gc (prop_sau_associativity_1 φ ψ χ)

/-- Propositional `∅`-theorem for `\label{sau-associativity-2}`
(`appML-theorems-derived-rules.tex:503`). -/
theorem prop_sau_associativity_2 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.or φ (.or ψ χ)) (.or (.or φ ψ) χ)) := by
  have h₄ := propRule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi ψ χ (.or (.or φ ψ) χ))
    (prop_weak_sau_3_r2 φ ψ χ) (prop_weak_sau_2 (.or φ ψ) χ)
  exact propRule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi φ (.or ψ χ) (.or (.or φ ψ) χ))
    (prop_weak_sau_3_l2 φ ψ χ) h₄

/-- `appML-theorems-derived-rules.tex:503`:
`⊢ φ ∨ (ψ ∨ χ) → (φ ∨ ψ) ∨ χ`. -/
theorem gc_sau_associativity_2 (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.or φ (.or ψ χ)) (.or (.or φ ψ) χ)) :=
  liftThm propGc_weaker_gc (prop_sau_associativity_2 φ ψ χ)

/-- Propositional `∅`-theorem for `\label{distrib-si-sau-1}`
(`appML-theorems-derived-rules.tex:504`). -/
theorem prop_distrib_si_sau_1 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.or (.and φ ψ) (.and φ χ)) (.and φ (.or ψ χ))) := by
  have h₄ := propGc_syllogism (prop_weak_si_2 φ ψ) (propGc_ax (.weakening_or ψ χ))
  have h₅ := propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (.and φ ψ) φ (.or ψ χ))
    (propGc_ax (.weakening_and φ ψ)) h₄
  have h₉ := propGc_syllogism (prop_weak_si_2 φ χ) (prop_weak_sau_2 ψ χ)
  have h₁₀ := propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (.and φ χ) φ (.or ψ χ))
    (propGc_ax (.weakening_and φ χ)) h₉
  exact propRule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi (.and φ ψ) (.and φ χ)
      (.and φ (.or ψ χ)))
    h₅ h₁₀

/-- `appML-theorems-derived-rules.tex:504`:
`⊢ (φ ∧ ψ) ∨ (φ ∧ χ) → φ ∧ (ψ ∨ χ)`. -/
theorem gc_distrib_si_sau_1 (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.or (.and φ ψ) (.and φ χ)) (.and φ (.or ψ χ))) :=
  liftThm propGc_weaker_gc (prop_distrib_si_sau_1 φ ψ χ)

/-- Propositional `∅`-theorem for `\label{distrib-si-sau-2}`
(`appML-theorems-derived-rules.tex:505`). -/
theorem prop_distrib_si_sau_2 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and φ (.or ψ χ)) (.or (.and φ ψ) (.and φ χ))) := by
  let θ : Pattern Sym V := .or (.and φ ψ) (.and φ χ)
  have h₃ := propGc_exportation
    (propRule1 (prop_vp_si_psi_implies_chi_perm φ ψ θ)
      (propGc_ax (Γ := ∅) (.weakening_or (.and φ ψ) (.and φ χ))))
  have h₆ := propGc_exportation
    (propRule1 (prop_vp_si_psi_implies_chi_perm φ χ θ)
      (prop_weak_sau_2 (.and φ ψ) (.and φ χ)))
  have h₇ := propRule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi ψ χ (.imp φ θ)) h₃ h₆
  exact propRule1 (prop_vp_si_psi_implies_chi_perm (.or ψ χ) φ θ) (propGc_importation h₇)

/-- `appML-theorems-derived-rules.tex:505`:
`⊢ φ ∧ (ψ ∨ χ) → (φ ∧ ψ) ∨ (φ ∧ χ)`. -/
theorem gc_distrib_si_sau_2 (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and φ (.or ψ χ)) (.or (.and φ ψ) (.and φ χ))) :=
  liftThm propGc_weaker_gc (prop_distrib_si_sau_2 φ ψ χ)

/-- Propositional `∅`-theorem for `\label{distrib-sau-si-1}`
(`appML-theorems-derived-rules.tex:506`). -/
theorem prop_distrib_sau_si_1 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.or φ (.and ψ χ)) (.and (.or φ ψ) (.or φ χ))) := by
  have h₃ := propRule2 (Γ := ∅)
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp φ (.or φ ψ) (.or φ χ))
    (propGc_ax (.weakening_or φ ψ)) (propGc_ax (.weakening_or φ χ))
  have h₆ := propGc_syllogism (propGc_ax (.weakening_and ψ χ)) (prop_weak_sau_2 φ ψ)
  have h₉ := propGc_syllogism (prop_weak_si_2 ψ χ) (prop_weak_sau_2 φ χ)
  have h₁₀ := propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (.and ψ χ) (.or φ ψ) (.or φ χ))
    h₆ h₉
  exact propRule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi φ (.and ψ χ)
      (.and (.or φ ψ) (.or φ χ)))
    h₃ h₁₀

/-- `appML-theorems-derived-rules.tex:506`:
`⊢ φ ∨ (ψ ∧ χ) → (φ ∨ ψ) ∧ (φ ∨ χ)`. -/
theorem gc_distrib_sau_si_1 (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.or φ (.and ψ χ)) (.and (.or φ ψ) (.or φ χ))) :=
  liftThm propGc_weaker_gc (prop_distrib_sau_si_1 φ ψ χ)

/-- Propositional `∅`-theorem for `\label{distrib-sau-si-2}`
(`appML-theorems-derived-rules.tex:507`). -/
theorem prop_distrib_sau_si_2 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and (.or φ ψ) (.or φ χ)) (.or φ (.and ψ χ))) := by
  let δ : Pattern Sym V := .and (.or φ ψ) (.or φ χ)
  let θ : Pattern Sym V := .or φ (.and ψ χ)
  have h₁ := propGc_ax (Γ := ∅) (.weakening_and (.or φ ψ) (.or φ χ))
  have h₂ := prop_weak_si_2 (.or φ ψ) (.or φ χ)
  have h₃ := propGc_ax (Γ := ∅) (.weakening_or φ (.and ψ χ))
  have h₆ := propGc_exportation (propGc_syllogism (propGc_ax (.weakening_and φ ψ)) h₃)
  have h₉ := propGc_exportation
    (propRule1 (prop_vp_si_psi_implies_chi_perm ψ χ θ) (prop_weak_sau_2 φ (.and ψ χ)))
  have h₁₀ := propRule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi φ χ (.imp ψ θ)) h₆ h₉
  have h₁₂ := propRule1 (prop_vp_to_psi_to_chi_psi_to_vp_to_chi δ ψ θ) (propGc_syllogism h₂ h₁₀)
  have h₁₆ := propGc_exportation (propGc_syllogism (propGc_ax (.weakening_and φ δ)) h₃)
  have h₁₇ := propRule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi φ ψ (.imp δ θ)) h₁₆ h₁₂
  have h₁₉ := propGc_importation (propGc_syllogism h₁ h₁₇)
  exact propGc_syllogism (propGc_ax (.contraction_and δ)) h₁₉

/-- `appML-theorems-derived-rules.tex:507`:
`⊢ (φ ∨ ψ) ∧ (φ ∨ χ) → φ ∨ (ψ ∧ χ)`. -/
theorem gc_distrib_sau_si_2 (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and (.or φ ψ) (.or φ χ)) (.or φ (.and ψ χ))) :=
  liftThm propGc_weaker_gc (prop_distrib_sau_si_2 φ ψ χ)

/-! ### Lemma 5 (`appML-theorems-derived-rules.tex:628-644`) -/

/-- Propositional derivation for `\label{Gamma-vp-to-psi-vp-to-chi-tto-vp-to-psi-to-chi}`
(`appML-theorems-derived-rules.tex:630-631`). -/
theorem prop_gamma_vp_to_psi_vp_to_chi_tto_vp_to_psi_to_chi (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp (.imp φ ψ) (.imp φ χ)} (.imp φ (.imp ψ χ)) := by
  have h₃ := propRule1 (prop_vp_si_psi_implies_chi_perm (.imp φ ψ) φ χ)
    (propGc_importation (hyp_single (.imp (.imp φ ψ) (.imp φ χ))))
  have h₅ := propGc_mp h₃ (propThm (prop_vp_si_vp_to_psi_chi_implies φ ψ χ))
  exact propGc_exportation h₅

/-- `appML-theorems-derived-rules.tex:630-631`:
`Γ ⊢ (φ → ψ) → (φ → χ)` implies `Γ ⊢ φ → (ψ → χ)`. -/
theorem gc_gamma_vp_to_psi_vp_to_chi_tto_vp_to_psi_to_chi
    {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp (.imp φ ψ) (.imp φ χ))) :
    gcCalculus.Provable Γ (.imp φ (.imp ψ χ)) :=
  liftRule1 propGc_weaker_gc (prop_gamma_vp_to_psi_vp_to_chi_tto_vp_to_psi_to_chi φ ψ χ) h

/-- Propositional derivation for
`\label{vp-to-psi-to-chi-vp-to-chi-to-gamma-implies-vp-to-psi-to-gamma}`
(`appML-theorems-derived-rules.tex:632-633`). -/
theorem prop_vp_to_psi_to_chi_vp_to_chi_to_gamma_implies_vp_to_psi_to_gamma
    (φ ψ χ γ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ (.imp ψ χ), .imp φ (.imp χ γ)} (.imp φ (.imp ψ γ)) := by
  have h₃ := propGc_mp (hyp_pair_left (.imp φ (.imp ψ χ)) (.imp φ (.imp χ γ)))
    (propThm (prop_vp_to_psi_to_chi_to_vp_to_psi_to_vp_to_chi φ ψ χ))
  have h₆ := propGc_mp (hyp_pair_right (.imp φ (.imp ψ χ)) (.imp φ (.imp χ γ)))
    (propThm (prop_vp_to_psi_to_chi_to_vp_to_psi_to_vp_to_chi φ χ γ))
  exact propRule1 (prop_gamma_vp_to_psi_vp_to_chi_tto_vp_to_psi_to_chi φ ψ γ)
    (propGc_syllogism h₃ h₆)

/-- `appML-theorems-derived-rules.tex:632-633`:
`Γ ⊢ φ → (ψ → χ)` and `Γ ⊢ φ → (χ → γ)` imply `Γ ⊢ φ → (ψ → γ)`. -/
theorem gc_vp_to_psi_to_chi_vp_to_chi_to_gamma_implies_vp_to_psi_to_gamma
    {Γ : Set (Pattern Sym V)} {φ ψ χ γ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (.imp φ (.imp ψ χ)))
    (h₂ : gcCalculus.Provable Γ (.imp φ (.imp χ γ))) :
    gcCalculus.Provable Γ (.imp φ (.imp ψ γ)) :=
  liftRule2 propGc_weaker_gc
    (prop_vp_to_psi_to_chi_vp_to_chi_to_gamma_implies_vp_to_psi_to_gamma φ ψ χ γ) h₁ h₂

/-- Repaired contravariant propositional derivation for
`\label{psi-to-vp-chi-to-gamma-vp-to-chi-to-psi-to-gamma}`
(`appML-theorems-derived-rules.tex:634-636, 670-680`; see `README.md#formalization-notes` Item
1). -/
theorem prop_imp_mono_imp (φ ψ χ γ : Pattern Sym V) :
    propGcCalculus.Provable {.imp ψ φ, .imp χ γ} (.imp (.imp φ χ) (.imp ψ γ)) := by
  let α : Pattern Sym V := .and (.imp φ χ) ψ
  have h₂ := propRule1 (prop_vp_implies_psi_to_vp (.imp ψ φ) α)
    (hyp_pair_left (.imp ψ φ) (.imp χ γ))
  have h₃ := propGc_ax (Γ := {.imp ψ φ, .imp χ γ}) (.weakening_and (.imp φ χ) ψ)
  have h₄ := propRule2
    (prop_vp_to_psi_to_chi_vp_to_chi_to_gamma_implies_vp_to_psi_to_gamma α ψ φ χ) h₂ h₃
  have h₅ := propThm (Γ := {.imp ψ φ, .imp χ γ}) (prop_weak_si_2 (.imp φ χ) ψ)
  have h₆ := propRule2 (prop_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi α ψ χ) h₅ h₄
  have h₈ := propRule1 (prop_vp_implies_psi_to_vp (.imp χ γ) α)
    (hyp_pair_right (.imp ψ φ) (.imp χ γ))
  have h₉ := propRule2 (prop_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi α χ γ) h₆ h₈
  exact propGc_exportation h₉

/-- `appML-theorems-derived-rules.tex:634-636, 670-680`
(`\label{psi-to-vp-chi-to-gamma-vp-to-chi-to-psi-to-gamma}`, repaired contravariant first premise
matching Proof Step (1); see `README.md#formalization-notes` Item 1):
`Γ ⊢ ψ → φ` and `Γ ⊢ χ → γ` imply `Γ ⊢ (φ → χ) → (ψ → γ)`. -/
theorem gc_psi_to_vp_chi_to_gamma_vp_to_chi_to_psi_to_gamma
    {Γ : Set (Pattern Sym V)} {φ ψ χ γ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (.imp ψ φ)) (h₂ : gcCalculus.Provable Γ (.imp χ γ)) :
    gcCalculus.Provable Γ (.imp (.imp φ χ) (.imp ψ γ)) :=
  liftRule2 propGc_weaker_gc (prop_imp_mono_imp φ ψ χ γ) h₁ h₂

/-- Propositional derivation for
`\label{vp-to-psi-to-chi-si-vp-to-gamma-to-chi-to-vp-to-psi-sau-gamma-to-chi}`
(`appML-theorems-derived-rules.tex:637-638`). -/
theorem prop_vp_to_psi_to_chi_si_vp_to_gamma_to_chi_to_vp_to_psi_sau_gamma_to_chi
    (φ ψ χ γ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ (.imp ψ χ), .imp φ (.imp γ χ)}
      (.imp φ (.imp (.or ψ γ) χ)) := by
  have h₂ := propRule1 (prop_vp_to_psi_to_chi_psi_to_vp_to_chi φ ψ χ)
    (hyp_pair_left (.imp φ (.imp ψ χ)) (.imp φ (.imp γ χ)))
  have h₄ := propRule1 (prop_vp_to_psi_to_chi_psi_to_vp_to_chi φ γ χ)
    (hyp_pair_right (.imp φ (.imp ψ χ)) (.imp φ (.imp γ χ)))
  have h₅ := propRule2 (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi ψ γ (.imp φ χ))
    h₂ h₄
  exact propRule1 (prop_vp_to_psi_to_chi_psi_to_vp_to_chi (.or ψ γ) φ χ) h₅

/-- `appML-theorems-derived-rules.tex:637-638`:
`Γ ⊢ φ → (ψ → χ)` and `Γ ⊢ φ → (γ → χ)` imply `Γ ⊢ φ → (ψ ∨ γ → χ)`. -/
theorem gc_vp_to_psi_to_chi_si_vp_to_gamma_to_chi_to_vp_to_psi_sau_gamma_to_chi
    {Γ : Set (Pattern Sym V)} {φ ψ χ γ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (.imp φ (.imp ψ χ)))
    (h₂ : gcCalculus.Provable Γ (.imp φ (.imp γ χ))) :
    gcCalculus.Provable Γ (.imp φ (.imp (.or ψ γ) χ)) :=
  liftRule2 propGc_weaker_gc
    (prop_vp_to_psi_to_chi_si_vp_to_gamma_to_chi_to_vp_to_psi_sau_gamma_to_chi φ ψ χ γ) h₁ h₂

/-- Forward propositional derivation for
`\label{vp-to-psi-si-chi-to-gamma-iff-vp-to-psi-to-chi-to-gamma}`
(`appML-theorems-derived-rules.tex:639-641`). -/
theorem prop_vp_to_psi_si_chi_to_gamma_iff_vp_to_psi_to_chi_to_gamma_mp
    (φ ψ χ γ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ (.imp (.and ψ χ) γ)} (.imp φ (.imp ψ (.imp χ γ))) := by
  have h₂ := propGc_importation (hyp_single (.imp φ (.imp (.and ψ χ) γ)))
  have h₄ := propGc_syllogism (propThm (prop_si_associativity_1 φ ψ χ)) h₂
  exact propGc_exportation (propGc_exportation h₄)

/-- Converse propositional derivation for
`\label{vp-to-psi-si-chi-to-gamma-iff-vp-to-psi-to-chi-to-gamma}`
(`appML-theorems-derived-rules.tex:639-641`). -/
theorem prop_vp_to_psi_si_chi_to_gamma_iff_vp_to_psi_to_chi_to_gamma_mpr
    (φ ψ χ γ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ (.imp ψ (.imp χ γ))} (.imp φ (.imp (.and ψ χ) γ)) := by
  have h₃ := propGc_importation (propGc_importation (hyp_single (.imp φ (.imp ψ (.imp χ γ)))))
  have h₅ := propGc_syllogism (propThm (prop_si_associativity_2 φ ψ χ)) h₃
  exact propGc_exportation h₅

/-- `appML-theorems-derived-rules.tex:639-641`:
`Γ ⊢ φ → (ψ ∧ χ → γ)` iff `Γ ⊢ φ → (ψ → (χ → γ))`. -/
theorem gc_vp_to_psi_si_chi_to_gamma_iff_vp_to_psi_to_chi_to_gamma
    {Γ : Set (Pattern Sym V)} {φ ψ χ γ : Pattern Sym V} :
    gcCalculus.Provable Γ (.imp φ (.imp (.and ψ χ) γ)) ↔
      gcCalculus.Provable Γ (.imp φ (.imp ψ (.imp χ γ))) :=
  ⟨liftRule1 propGc_weaker_gc
      (prop_vp_to_psi_si_chi_to_gamma_iff_vp_to_psi_to_chi_to_gamma_mp φ ψ χ γ),
    liftRule1 propGc_weaker_gc
      (prop_vp_to_psi_si_chi_to_gamma_iff_vp_to_psi_to_chi_to_gamma_mpr φ ψ χ γ)⟩

/-- Propositional derivation for `\label{expansion-extra-premise}`
(`appML-theorems-derived-rules.tex:642`). -/
theorem prop_expansion_extra_premise (φ ψ χ γ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ (.imp ψ χ)} (.imp φ (.imp (.or γ ψ) (.or γ χ))) :=
  propGc_syllogism (hyp_single (.imp φ (.imp ψ χ))) (propThm (prop_expansion_thm ψ χ γ))

/-- `appML-theorems-derived-rules.tex:642`:
`Γ ⊢ φ → (ψ → χ)` implies `Γ ⊢ φ → (γ ∨ ψ → γ ∨ χ)`. -/
theorem gc_expansion_extra_premise {Γ : Set (Pattern Sym V)} {φ ψ χ γ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp φ (.imp ψ χ))) :
    gcCalculus.Provable Γ (.imp φ (.imp (.or γ ψ) (.or γ χ))) :=
  liftRule1 propGc_weaker_gc (prop_expansion_extra_premise φ ψ χ γ) h

end PropositionalBasic

end Papers.arxiv_2506_13801
