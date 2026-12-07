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
# Theorems and Derived Rules in `ℋ` and Deductive Inclusion `𝒢ᶜ ≲ ℋ` (`arXiv:2506.13801v3`)

Formalizes all propositional and first-order theorems and derived rules of the standard Hilbert
proof system `ℋ` (`hCalculus`) for applicative matching logic from Laurenţiu Leuştean and Dafina
Trufaş, *"Matching logic -- a new axiomatization"* (`arXiv:2506.13801v3`, Section 1.2), together
with the deductive inclusion `gcCalculus.IsWeakerThan hCalculus`, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2506_13801.h_syllogism`, `Papers.arxiv_2506_13801.h_expansion`,
  `Papers.arxiv_2506_13801.h_ax2_rule`, `Papers.arxiv_2506_13801.h_premise_comm`,
  `Papers.arxiv_2506_13801.h_extra_premise_alt`, `Papers.arxiv_2506_13801.h_imp_trans_alt`:
  initial propositional derived rules in `ℋ`.
- `Papers.arxiv_2506_13801.h_imp_refl`, `Papers.arxiv_2506_13801.h_lem`,
  `Papers.arxiv_2506_13801.h_imp_trans`, `Papers.arxiv_2506_13801.h_extra_premise`,
  `Papers.arxiv_2506_13801.h_rec_ax3`, `Papers.arxiv_2506_13801.h_rec_ax3_rule`:
  implication reflexivity, excluded middle, transitivity, and contraposition in `ℋ`.
- `Papers.arxiv_2506_13801.h_exfalso`, `Papers.arxiv_2506_13801.h_vp_to_vp_to_psi_to_psi`,
  `Papers.arxiv_2506_13801.h_dni`, `Papers.arxiv_2506_13801.h_ax3_conv`,
  `Papers.arxiv_2506_13801.h_weak_disj_1`, `Papers.arxiv_2506_13801.h_weak_disj_2`,
  `Papers.arxiv_2506_13801.h_weak_conj_1`, `Papers.arxiv_2506_13801.h_weak_conj_2`,
  `Papers.arxiv_2506_13801.h_perm_disj`, `Papers.arxiv_2506_13801.h_perm_conj`:
  explosion, double negation, converse contraposition, weakening, and permutation in `ℋ`.
- `Papers.arxiv_2506_13801.h_rule_negneg_premise`, `Papers.arxiv_2506_13801.h_contra`,
  `Papers.arxiv_2506_13801.h_importation`, `Papers.arxiv_2506_13801.h_ex_falso_impl`,
  `Papers.arxiv_2506_13801.h_contr_disj`, `Papers.arxiv_2506_13801.h_contr_conj`,
  `Papers.arxiv_2506_13801.h_and_intro`, `Papers.arxiv_2506_13801.h_exportation`:
  contradiction, importation, contraction, conjunction introduction, and exportation in `ℋ`.
- `Papers.arxiv_2506_13801.h_forall_subf`, `Papers.arxiv_2506_13801.h_forall_rule`:
  universal instantiation under `FreeFor` and the universal quantifier rule in `ℋ`.
- `Papers.arxiv_2506_13801.gc_weaker_h`: deductive inclusion `𝒢ᶜ ≲ ℋ`.

## Source correspondence

- `appML-H-theorems-derived-rules.tex:10-106`: `h_syllogism`, `h_expansion`, `h_ax2_rule`,
  `h_premise_comm`,
  `h_extra_premise_alt`, `h_imp_trans_alt`.
- `appML-H-theorems-derived-rules.tex:108-198`:
  `h_imp_refl`, `h_lem`, `h_imp_trans`, `h_extra_premise`, `h_rec_ax3`, `h_rec_ax3_rule`.
- `appML-H-theorems-derived-rules.tex:201-319`: `h_exfalso`, `h_vp_to_vp_to_psi_to_psi`,
  `h_dni`, `h_ax3_conv`,
  `h_weak_disj_1`, `h_weak_disj_2`, `h_weak_conj_1`, `h_weak_conj_2`, `h_perm_disj`,
  `h_perm_conj`.
- `appML-H-theorems-derived-rules.tex:321-465`:
  `h_rule_negneg_premise`, `h_contra`, `h_importation`, `h_ex_falso_impl`, `h_contr_disj`,
  `h_contr_conj`, `h_and_intro`, `h_exportation`.
- `appML-H-theorems-derived-rules.tex:470-512`: `h_forall_subf`, `h_forall_rule`.
- `Gc-equiv-H.tex:56-101`: `gc_weaker_h`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2506_13801

open MatchingLogic

section HDerivedRules

variable {Sym : Type v} {V : Type u}

private theorem h_of_empty (Γ : Set (Pattern Sym V)) {φ : Pattern Sym V}
    (h : hCalculus.Provable ∅ φ) : hCalculus.Provable Γ φ :=
  h.mono (Set.empty_subset Γ)

/-- Hypothetical syllogism rule in `ℋ`: `Γ ⊢ φ → ψ` and `Γ ⊢ ψ → χ` imply `Γ ⊢ φ → χ`
(`appML-H-theorems-derived-rules.tex:10-36`). -/
theorem h_syllogism {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h₁ : hCalculus.Provable Γ (.imp φ ψ)) (h₂ : hCalculus.Provable Γ (.imp ψ χ)) :
    hCalculus.Provable Γ (.imp φ χ) := by
  have s1 := h_ax (Γ := Γ) (.axiom_2 φ ψ χ)
  have s2 := h_ax (Γ := Γ) (.axiom_1 (.imp ψ χ) φ)
  have s4 := h_mp h₂ s2
  have s5 := h_mp s4 s1
  exact h_mp h₁ s5

/-- Left disjunction expansion rule in `ℋ`: `Γ ⊢ φ → ψ` implies `Γ ⊢ (χ ∨ φ) → (χ ∨ ψ)`
(`appML-H-theorems-derived-rules.tex:15-49`). -/
theorem h_expansion {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V} (χ : Pattern Sym V)
    (h : hCalculus.Provable Γ (.imp φ ψ)) :
    hCalculus.Provable Γ (.imp (.or χ φ) (.or χ ψ)) := by
  have s2 := h_ax (Γ := Γ) (.axiom_1 (.imp φ ψ) (.neg χ))
  have s3 := h_mp h s2
  have s4 := h_ax (Γ := Γ) (.axiom_2 (.neg χ) φ ψ)
  have s5 := h_mp s3 s4
  have s6 := h_ax (Γ := Γ) (.axiom_or_1 χ φ)
  have s7 := h_syllogism s6 s5
  have s8 := h_ax (Γ := Γ) (.axiom_or_2 χ ψ)
  exact h_syllogism s7 s8

/-- Frege distribution rule in `ℋ`: `Γ ⊢ φ → (ψ → χ)` and `Γ ⊢ φ → ψ` imply `Γ ⊢ φ → χ`
(`appML-H-theorems-derived-rules.tex:17-58`). -/
theorem h_ax2_rule {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h₁ : hCalculus.Provable Γ (.imp φ (.imp ψ χ))) (h₂ : hCalculus.Provable Γ (.imp φ ψ)) :
    hCalculus.Provable Γ (.imp φ χ) := by
  have s1 := h_ax (Γ := Γ) (.axiom_2 φ ψ χ)
  have s3 := h_mp h₁ s1
  exact h_mp h₂ s3

/-- Premise permutation rule in `ℋ`: `Γ ⊢ φ → (ψ → χ)` implies `Γ ⊢ ψ → (φ → χ)`
(`appML-H-theorems-derived-rules.tex:19-73`). -/
theorem h_premise_comm {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : hCalculus.Provable Γ (.imp φ (.imp ψ χ))) :
    hCalculus.Provable Γ (.imp ψ (.imp φ χ)) := by
  have s1 := h_ax (Γ := Γ) (.axiom_2 φ ψ χ)
  have s3 := h_mp h s1
  have s4 := h_ax (Γ := Γ) (.axiom_2 ψ (.imp φ ψ) (.imp φ χ))
  have s5 := h_ax (Γ := Γ) (.axiom_1 (.imp (.imp φ ψ) (.imp φ χ)) ψ)
  have s6 := h_mp s3 s5
  have s7 := h_mp s6 s4
  have s8 := h_ax (Γ := Γ) (.axiom_1 ψ φ)
  exact h_mp s8 s7

/-- Post-composition rule for implication in `ℋ`: `Γ ⊢ φ → ψ` implies
`Γ ⊢ (χ → φ) → (χ → ψ)` (`appML-H-theorems-derived-rules.tex:21-82`). -/
theorem h_extra_premise_alt {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V} (χ : Pattern Sym V)
    (h : hCalculus.Provable Γ (.imp φ ψ)) :
    hCalculus.Provable Γ (.imp (.imp χ φ) (.imp χ ψ)) := by
  have s2 := h_ax (Γ := Γ) (.axiom_1 (.imp φ ψ) χ)
  have s3 := h_mp h s2
  have s4 := h_ax (Γ := Γ) (.axiom_2 χ φ ψ)
  exact h_mp s3 s4

/-- Nested conclusion replacement rule in `ℋ`: `Γ ⊢ φ → (ψ → χ)` and `Γ ⊢ χ → γ` imply
`Γ ⊢ φ → (ψ → γ)` (`appML-H-theorems-derived-rules.tex:22-104`). -/
theorem h_imp_trans_alt {Γ : Set (Pattern Sym V)} {φ ψ χ γ : Pattern Sym V}
    (h₁ : hCalculus.Provable Γ (.imp φ (.imp ψ χ))) (h₂ : hCalculus.Provable Γ (.imp χ γ)) :
    hCalculus.Provable Γ (.imp φ (.imp ψ γ)) := by
  have s2 := h_ax (Γ := Γ) (.axiom_2 φ ψ χ)
  have s3 := h_mp h₁ s2
  have s5 := h_ax (Γ := Γ) (.axiom_1 (.imp χ γ) φ)
  have s6 := h_mp h₂ s5
  have s7 := h_ax (Γ := Γ) (.axiom_2 φ χ γ)
  have s8 := h_mp s6 s7
  have s9 := h_syllogism s3 s8
  have s10 := h_ax (Γ := Γ) (.axiom_2 ψ (.imp φ ψ) (.imp φ γ))
  have s11 := h_ax (Γ := Γ) (.axiom_1 (.imp (.imp φ ψ) (.imp φ γ)) ψ)
  have s12 := h_mp (h_mp s9 s11) s10
  have s13 := h_ax (Γ := Γ) (.axiom_1 ψ φ)
  have s14 := h_mp s13 s12
  exact h_premise_comm s14

/-- Reflexivity of implication in `ℋ`: `⊢ φ → φ`
(`appML-H-theorems-derived-rules.tex:108-122`). -/
theorem h_imp_refl (φ : Pattern Sym V) : hCalculus.Provable ∅ (.imp φ φ) := by
  have s1 := h_ax (Γ := ∅) (.axiom_2 φ (.imp φ φ) φ)
  have s2 := h_ax (Γ := ∅) (.axiom_1 φ (.imp φ φ))
  have s3 := h_mp s2 s1
  have s4 := h_ax (Γ := ∅) (.axiom_1 φ φ)
  exact h_mp s4 s3

/-- Law of excluded middle in `ℋ`: `⊢ φ ∨ ¬φ`
(`appML-H-theorems-derived-rules.tex:108-130`). -/
theorem h_lem (φ : Pattern Sym V) : hCalculus.Provable ∅ (.or φ (.neg φ)) := by
  have s1 := h_imp_refl (.neg φ)
  have s2 := h_ax (Γ := ∅) (.axiom_or_2 φ (.neg φ))
  exact h_mp s1 s2

/-- Internalized implication transitivity theorem in `ℋ`:
`⊢ (φ → ψ) → ((ψ → χ) → (φ → χ))`
(`appML-H-theorems-derived-rules.tex:134-146`). -/
theorem h_imp_trans (φ ψ χ : Pattern Sym V) :
    hCalculus.Provable ∅ (.imp (.imp φ ψ) (.imp (.imp ψ χ) (.imp φ χ))) := by
  have s1 := h_ax (Γ := ∅) (.axiom_2 φ ψ χ)
  have s2 := h_ax (Γ := ∅) (.axiom_1 (.imp ψ χ) φ)
  have s3 := h_syllogism s2 s1
  exact h_premise_comm s3

/-- Pre-composition rule for implication in `ℋ`: `Γ ⊢ φ → ψ` implies
`Γ ⊢ (ψ → χ) → (φ → χ)` (`appML-H-theorems-derived-rules.tex:150-162`). -/
theorem h_extra_premise {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V} (χ : Pattern Sym V)
    (h : hCalculus.Provable Γ (.imp φ ψ)) :
    hCalculus.Provable Γ (.imp (.imp ψ χ) (.imp φ χ)) := by
  have s1 := h_of_empty Γ (h_imp_trans φ ψ χ)
  exact h_mp h s1

/-- Contraposition theorem in `ℋ`: `⊢ (φ → ψ) → (¬ψ → ¬φ)`
(`appML-H-theorems-derived-rules.tex:166-180`). -/
theorem h_rec_ax3 (φ ψ : Pattern Sym V) :
    hCalculus.Provable ∅ (.imp (.imp φ ψ) (.imp (.neg ψ) (.neg φ))) := by
  have s1 := h_imp_trans φ ψ .bot
  have s2 := h_ax (Γ := ∅) (.axiom_not_2 φ)
  have s3 := h_imp_trans_alt s1 s2
  have s4 := h_ax (Γ := ∅) (.axiom_not_1 ψ)
  have s5 := h_extra_premise (.neg φ) s4
  exact h_syllogism s3 s5

/-- Contraposition rule in `ℋ`: `Γ ⊢ φ → ψ` implies `Γ ⊢ ¬ψ → ¬φ`
(`appML-H-theorems-derived-rules.tex:184-196`). -/
theorem h_rec_ax3_rule {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : hCalculus.Provable Γ (.imp φ ψ)) :
    hCalculus.Provable Γ (.imp (.neg ψ) (.neg φ)) := by
  have s2 := h_of_empty Γ (h_rec_ax3 φ ψ)
  exact h_mp h s2

/-- Principle of explosion (ex falso quodlibet) in `ℋ`: `⊢ ⊥ → φ`
(`appML-H-theorems-derived-rules.tex:201-227`). -/
theorem h_exfalso (φ : Pattern Sym V) : hCalculus.Provable ∅ (.imp .bot φ) := by
  have s1 := h_ax (Γ := ∅) (.axiom_3 φ)
  have s2 := h_extra_premise_alt .bot s1
  have s3 := h_ax (Γ := ∅) (.axiom_1 .bot (.imp φ .bot))
  have s4 := h_ax (Γ := ∅) (.axiom_not_2 (.imp φ .bot))
  have s5 := h_syllogism s3 s4
  have s6 := h_ax (Γ := ∅) (.axiom_not_1 φ)
  have s7 := h_rec_ax3_rule s6
  have s8 := h_syllogism s5 s7
  exact h_mp s8 s2

/-- Assertion / evaluation theorem in `ℋ`: `⊢ φ → ((φ → ψ) → ψ)`
(`appML-H-theorems-derived-rules.tex:204-233`). -/
theorem h_vp_to_vp_to_psi_to_psi (φ ψ : Pattern Sym V) :
    hCalculus.Provable ∅ (.imp φ (.imp (.imp φ ψ) ψ)) := by
  have s1 := h_imp_refl (.imp φ ψ)
  exact h_premise_comm s1

/-- Double negation introduction in `ℋ`: `⊢ φ → ¬¬φ`
(`appML-H-theorems-derived-rules.tex:205-243`). -/
theorem h_dni (φ : Pattern Sym V) : hCalculus.Provable ∅ (.imp φ (.neg (.neg φ))) := by
  have s1 := h_vp_to_vp_to_psi_to_psi φ .bot
  have s2 := h_ax (Γ := ∅) (.axiom_not_2 (.imp φ .bot))
  have s3 := h_syllogism s1 s2
  have s4 := h_ax (Γ := ∅) (.axiom_not_1 φ)
  have s5 := h_rec_ax3_rule s4
  exact h_syllogism s3 s5

/-- Converse contraposition theorem in `ℋ`: `⊢ (¬φ → ¬ψ) → (ψ → φ)`
(`appML-H-theorems-derived-rules.tex:206-253`). -/
theorem h_ax3_conv (φ ψ : Pattern Sym V) :
    hCalculus.Provable ∅ (.imp (.imp (.neg φ) (.neg ψ)) (.imp ψ φ)) := by
  have s1 := h_rec_ax3 (.neg φ) (.neg ψ)
  have s2 := h_dni ψ
  have s3 := h_extra_premise (.neg (.neg φ)) s2
  have s4 := h_syllogism s1 s3
  have s5 := h_ax (Γ := ∅) (.axiom_3 φ)
  exact h_imp_trans_alt s4 s5

/-- Left disjunction introduction (weakening) in `ℋ`: `⊢ φ → (φ ∨ ψ)`
(`appML-H-theorems-derived-rules.tex:207-264`). -/
theorem h_weak_disj_1 (φ ψ : Pattern Sym V) : hCalculus.Provable ∅ (.imp φ (.or φ ψ)) := by
  have s1 := h_dni φ
  have s2 := h_ax (Γ := ∅) (.axiom_not_1 (.neg φ))
  have s3 := h_syllogism s1 s2
  have s4 := h_exfalso ψ
  have s5 := h_imp_trans_alt s3 s4
  have s6 := h_ax (Γ := ∅) (.axiom_or_2 φ ψ)
  exact h_syllogism s5 s6

/-- Right disjunction introduction (weakening) in `ℋ`: `⊢ ψ → (φ ∨ ψ)`
(`appML-H-theorems-derived-rules.tex:208-271`). -/
theorem h_weak_disj_2 (φ ψ : Pattern Sym V) : hCalculus.Provable ∅ (.imp ψ (.or φ ψ)) := by
  have s1 := h_ax (Γ := ∅) (.axiom_1 ψ (.neg φ))
  have s2 := h_ax (Γ := ∅) (.axiom_or_2 φ ψ)
  exact h_syllogism s1 s2

/-- Left conjunction elimination (weakening) in `ℋ`: `⊢ (φ ∧ ψ) → φ`
(`appML-H-theorems-derived-rules.tex:209-282`). -/
theorem h_weak_conj_1 (φ ψ : Pattern Sym V) : hCalculus.Provable ∅ (.imp (.and φ ψ) φ) := by
  have s1 := h_weak_disj_1 (.neg φ) (.neg ψ)
  have s2 := h_rec_ax3 (.neg φ) (.or (.neg φ) (.neg ψ))
  have s3 := h_mp s1 s2
  have s4 := h_ax (Γ := ∅) (.axiom_3 φ)
  have s5 := h_syllogism s3 s4
  have s6 := h_ax (Γ := ∅) (.axiom_and_1 φ ψ)
  exact h_syllogism s6 s5

/-- Right conjunction elimination (weakening) in `ℋ`: `⊢ (φ ∧ ψ) → ψ`
(`appML-H-theorems-derived-rules.tex:210-293`). -/
theorem h_weak_conj_2 (φ ψ : Pattern Sym V) : hCalculus.Provable ∅ (.imp (.and φ ψ) ψ) := by
  have s1 := h_weak_disj_2 (.neg φ) (.neg ψ)
  have s2 := h_rec_ax3 (.neg ψ) (.or (.neg φ) (.neg ψ))
  have s3 := h_mp s1 s2
  have s4 := h_ax (Γ := ∅) (.axiom_3 ψ)
  have s5 := h_syllogism s3 s4
  have s6 := h_ax (Γ := ∅) (.axiom_and_1 φ ψ)
  exact h_syllogism s6 s5

/-- Commutativity (permutation) of disjunction in `ℋ`: `⊢ (φ ∨ ψ) → (ψ ∨ φ)`
(`appML-H-theorems-derived-rules.tex:211-304`). -/
theorem h_perm_disj (φ ψ : Pattern Sym V) :
    hCalculus.Provable ∅ (.imp (.or φ ψ) (.or ψ φ)) := by
  have s1 := h_rec_ax3 (.neg φ) ψ
  have s2 := h_ax (Γ := ∅) (.axiom_3 φ)
  have s3 := h_imp_trans_alt s1 s2
  have s4 := h_ax (Γ := ∅) (.axiom_or_1 φ ψ)
  have s5 := h_syllogism s4 s3
  have s6 := h_ax (Γ := ∅) (.axiom_or_2 ψ φ)
  exact h_syllogism s5 s6

/-- Commutativity (permutation) of conjunction in `ℋ`: `⊢ (φ ∧ ψ) → (ψ ∧ φ)`
(`appML-H-theorems-derived-rules.tex:212-316`). -/
theorem h_perm_conj (φ ψ : Pattern Sym V) :
    hCalculus.Provable ∅ (.imp (.and φ ψ) (.and ψ φ)) := by
  have s1 := h_rec_ax3 (.or (.neg ψ) (.neg φ)) (.or (.neg φ) (.neg ψ))
  have s2 := h_perm_disj (.neg ψ) (.neg φ)
  have s3 := h_mp s2 s1
  have s4 := h_ax (Γ := ∅) (.axiom_and_1 φ ψ)
  have s5 := h_syllogism s4 s3
  have s6 := h_ax (Γ := ∅) (.axiom_and_2 ψ φ)
  exact h_syllogism s5 s6

/-- Double-negated premise elimination rule in `ℋ`: `Γ ⊢ ¬¬φ → ψ` implies `Γ ⊢ φ → ψ`
(`appML-H-theorems-derived-rules.tex:321-336`). -/
theorem h_rule_negneg_premise {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : hCalculus.Provable Γ (.imp (.neg (.neg φ)) ψ)) :
    hCalculus.Provable Γ (.imp φ ψ) := by
  have s2 := h_of_empty Γ (h_dni φ)
  exact h_syllogism s2 h

/-- Proof by contradiction rule in `ℋ`: `Γ ⊢ ¬ψ → ¬(φ → φ)` implies `Γ ⊢ ψ`
(`appML-H-theorems-derived-rules.tex:325-345`). -/
theorem h_contra {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : hCalculus.Provable Γ (.imp (.neg ψ) (.neg (.imp φ φ)))) :
    hCalculus.Provable Γ ψ := by
  have s2 := h_of_empty Γ (h_ax3_conv ψ (.imp φ φ))
  have s3 := h_mp h s2
  have s4 := h_of_empty Γ (h_imp_refl φ)
  exact h_mp s4 s3

/-- Importation rule in `ℋ`: `Γ ⊢ φ → (ψ → χ)` implies `Γ ⊢ (φ ∧ ψ) → χ`
(`appML-H-theorems-derived-rules.tex:327-355`). -/
theorem h_importation {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : hCalculus.Provable Γ (.imp φ (.imp ψ χ))) :
    hCalculus.Provable Γ (.imp (.and φ ψ) χ) := by
  have s2 := h_of_empty Γ (h_weak_conj_1 φ ψ)
  have s3 := h_syllogism s2 h
  have s4 := h_of_empty Γ (h_weak_conj_2 φ ψ)
  exact h_ax2_rule s3 s4

/-- Implicative explosion theorem in `ℋ`: `⊢ φ → (¬φ → ψ)`
(`appML-H-theorems-derived-rules.tex:359-376`). -/
theorem h_ex_falso_impl (φ ψ : Pattern Sym V) :
    hCalculus.Provable ∅ (.imp φ (.imp (.neg φ) ψ)) := by
  have s1 := h_ax (Γ := ∅) (.axiom_not_1 φ)
  have s2 := h_extra_premise ψ s1
  have s3 := h_extra_premise_alt φ s2
  have s4 := h_exfalso ψ
  have s5 := h_extra_premise_alt (.imp φ .bot) s4
  have s6 := h_extra_premise_alt φ s5
  have s7 := h_vp_to_vp_to_psi_to_psi φ .bot
  have s8 := h_mp s7 s6
  exact h_mp s8 s3

/-- Contraction (idempotence) of disjunction in `ℋ`: `⊢ (φ ∨ φ) → φ`
(`appML-H-theorems-derived-rules.tex:380-409`). -/
theorem h_contr_disj (φ : Pattern Sym V) : hCalculus.Provable ∅ (.imp (.or φ φ) φ) := by
  let α : Pattern Sym V := .and (.imp (.neg φ) φ) (.neg φ)
  have s1 : hCalculus.Provable ∅ (.imp α (.neg φ)) := h_weak_conj_2 (.imp (.neg φ) φ) (.neg φ)
  have s2 : hCalculus.Provable ∅ (.imp α (.imp (.neg φ) φ)) :=
    h_weak_conj_1 (.imp (.neg φ) φ) (.neg φ)
  have s3 := h_ax2_rule s2 s1
  have s4 := h_ex_falso_impl φ (.neg (.imp φ φ))
  have s5 := h_ax (Γ := ∅) (.axiom_1 (.imp φ (.imp (.neg φ) (.neg (.imp φ φ)))) α)
  have s6 := h_mp s4 s5
  have s7 := h_ax2_rule s6 s3
  have s8 := h_ax2_rule s7 s1
  have s9 := h_ax (Γ := ∅) (.axiom_and_2 (.imp (.neg φ) φ) (.neg φ))
  have s10 := h_syllogism s9 s8
  have s11 := h_contra s10
  have s12 := h_ax (Γ := ∅) (.axiom_or_1 (.neg (.imp (.neg φ) φ)) (.neg (.neg φ)))
  have s13 := h_mp s11 s12
  have s14 := h_dni (.imp (.neg φ) φ)
  have s15 := h_syllogism s14 s13
  have s16 := h_ax (Γ := ∅) (.axiom_3 φ)
  have s17 := h_syllogism s15 s16
  have s18 := h_ax (Γ := ∅) (.axiom_or_1 φ φ)
  exact h_syllogism s18 s17

/-- Contraction (idempotence) of conjunction in `ℋ`: `⊢ φ → (φ ∧ φ)`
(`appML-H-theorems-derived-rules.tex:383-420`). -/
theorem h_contr_conj (φ : Pattern Sym V) : hCalculus.Provable ∅ (.imp φ (.and φ φ)) := by
  have s1 := h_contr_disj (.neg φ)
  have s2 := h_rec_ax3 (.or (.neg φ) (.neg φ)) (.neg φ)
  have s3 := h_mp s1 s2
  have s4 := h_dni φ
  have s5 := h_syllogism s4 s3
  have s6 := h_ax (Γ := ∅) (.axiom_and_2 φ φ)
  exact h_syllogism s5 s6

/-- Conjunction introduction theorem in `ℋ`: `⊢ φ → (ψ → (φ ∧ ψ))`
(`appML-H-theorems-derived-rules.tex:425-447`). -/
theorem h_and_intro (φ ψ : Pattern Sym V) :
    hCalculus.Provable ∅ (.imp φ (.imp ψ (.and φ ψ))) := by
  have s1 := h_ax (Γ := ∅) (.axiom_or_1 (.neg φ) (.neg ψ))
  have s2 := h_dni φ
  have s3 := h_extra_premise (.neg ψ) s2
  have s4 := h_syllogism s1 s3
  have s5 := h_premise_comm s4
  have s6 := h_rec_ax3 (.or (.neg φ) (.neg ψ)) (.neg ψ)
  have s7 := h_syllogism s5 s6
  have s8 := h_dni ψ
  have s9 := h_extra_premise (.neg (.or (.neg φ) (.neg ψ))) s8
  have s10 := h_syllogism s7 s9
  have s11 := h_ax (Γ := ∅) (.axiom_and_2 φ ψ)
  exact h_imp_trans_alt s10 s11

/-- Exportation rule in `ℋ`: `Γ ⊢ (φ ∧ ψ) → χ` implies `Γ ⊢ φ → (ψ → χ)`
(`appML-H-theorems-derived-rules.tex:451-463`). -/
theorem h_exportation {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : hCalculus.Provable Γ (.imp (.and φ ψ) χ)) :
    hCalculus.Provable Γ (.imp φ (.imp ψ χ)) := by
  have s2 := h_of_empty Γ (h_and_intro φ ψ)
  exact h_imp_trans_alt s2 h

/-- Universal instantiation in `ℋ`: whenever `φ.FreeFor x y`, `⊢ (∀ x, φ) → φ.subf x y`
(`appML-H-theorems-derived-rules.tex:470-488`). -/
theorem h_forall_subf {x y : V} {φ : Pattern Sym V} (hff : φ.FreeFor x y) :
    hCalculus.Provable ∅ (.imp (.all x φ) (φ.subf x y)) := by
  have hff_neg : (Pattern.neg φ).FreeFor x y := (Pattern.freeFor_neg x y φ).mpr hff
  have s1 := h_ax (Γ := ∅) (.ex_quantifier x y (.neg φ) hff_neg)
  have s2 := h_rec_ax3_rule s1
  have s3 := h_ax (Γ := ∅) (.axiom_forall_1 x φ)
  have s4 := h_syllogism s3 s2
  rw [Pattern.subf_neg] at s4
  have s7 := h_ax (Γ := ∅) (.axiom_3 (φ.subf x y))
  exact h_syllogism s4 s7

/-- Universal quantifier rule in `ℋ`: whenever `x ∉ φ.freeVars`, `Γ ⊢ φ → ψ` implies
`Γ ⊢ φ → ∀ x, ψ` (`appML-H-theorems-derived-rules.tex:492-510`). -/
theorem h_forall_rule {Γ : Set (Pattern Sym V)} {x : V} {φ ψ : Pattern Sym V}
    (hx : x ∉ φ.freeVars) (h : hCalculus.Provable Γ (.imp φ ψ)) :
    hCalculus.Provable Γ (.imp φ (.all x ψ)) := by
  have s2 := h_rec_ax3_rule h
  have hx_neg : x ∉ (Pattern.neg φ).freeVars := by rwa [Pattern.freeVars_neg]
  have s3 := h_ex_rule hx_neg s2
  have s4 := h_rec_ax3_rule s3
  have s5 := h_rule_negneg_premise s4
  have s6 := h_ax (Γ := Γ) (.axiom_forall_2 x ψ)
  exact h_syllogism s5 s6

private theorem h_closed_gcRule {Γ : Set (Pattern Sym V)} {r : DeductionRule Sym V}
    (hr : IsGcRule r) (hprem : ∀ p ∈ r.premises, hCalculus.Provable Γ p) :
    hCalculus.Provable Γ r.conclusion := by
  cases hr with
  | prop hp =>
    cases hp with
    | modus_ponens φ ψ =>
      exact h_mp (hprem φ (by simp)) (hprem (.imp φ ψ) (by simp))
    | syllogism φ ψ χ =>
      exact h_syllogism (hprem (.imp φ ψ) (by simp)) (hprem (.imp ψ χ) (by simp))
    | exportation φ ψ χ =>
      exact h_exportation (hprem (.imp (.and φ ψ) χ) (by simp))
    | importation φ ψ χ =>
      exact h_importation (hprem (.imp φ (.imp ψ χ)) (by simp))
    | expansion φ ψ χ =>
      exact h_expansion χ (hprem (.imp φ ψ) (by simp))
  | ex_rule x φ ψ hx =>
    exact h_ex_rule hx (hprem (.imp φ ψ) (by simp))
  | all_rule x φ ψ hx =>
    exact h_forall_rule hx (hprem (.imp φ ψ) (by simp))
  | app ha =>
    cases ha with
    | framing_left φ ψ χ =>
      exact h_framing_left χ (hprem (.imp φ ψ) (by simp))
    | framing_right φ ψ χ =>
      exact h_framing_right χ (hprem (.imp φ ψ) (by simp))

private def hThmsWithGcRules (Γ : Set (Pattern Sym V)) : HilbertCalculus Sym V where
  axioms := {φ | hCalculus.Provable Γ φ}
  rules := gcCalculus.rules

private theorem isClosedUnderRules_h_gc (Γ : Set (Pattern Sym V)) :
    IsClosedUnderRules {φ | hCalculus.Provable Γ φ} gcCalculus.rules := by
  have heq : {φ | (hThmsWithGcRules Γ).Provable ∅ φ} = {φ | hCalculus.Provable Γ φ} := by
    ext φ
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      induction h with
      | hyp hmem => exact False.elim (Set.notMem_empty _ hmem)
      | ax hax => exact hax
      | rule hr _ ih =>
        rw [hThmsWithGcRules, rules_gcCalculus] at hr
        exact h_closed_gcRule hr ih
    · intro h
      exact .ax h
  have hcl := HilbertCalculus.isClosedUnderRules_provable (hThmsWithGcRules Γ) ∅
  rwa [heq] at hcl

/-- Deductive inclusion `𝒢ᶜ ≲ ℋ`: every `Γ`-theorem of `gcCalculus` is a `Γ`-theorem of
`hCalculus` (`Gc-equiv-H.tex:56-101`). -/
theorem gc_weaker_h : (gcCalculus (Sym := Sym) (V := V)).IsWeakerThan hCalculus := by
  refine prelim_weaker_of_axioms_and_rules ?_ isClosedUnderRules_h_gc
  intro φ hφ
  rw [axioms_gcCalculus] at hφ
  cases hφ with
  | prop hp =>
    cases hp with
    | contraction_or α => exact h_contr_disj α
    | contraction_and α => exact h_contr_conj α
    | weakening_or α β => exact h_weak_disj_1 α β
    | weakening_and α β => exact h_weak_conj_1 α β
    | permutation_or α β => exact h_perm_disj α β
    | permutation_and α β => exact h_perm_conj α β
    | ex_falso α => exact h_exfalso α
    | lem α => exact h_lem α
    | axiom_not_1 α => exact h_ax (.axiom_not_1 α)
    | axiom_not_2 α => exact h_ax (.axiom_not_2 α)
  | ex_quantifier x y α hff => exact h_ax (.ex_quantifier x y α hff)
  | all_quantifier x y α hff => exact h_forall_subf hff
  | prop_bot_right α => exact h_ax (.prop_bot_right α)
  | prop_bot_left α => exact h_ax (.prop_bot_left α)
  | prop_or_left α β γ => exact h_ax (.prop_or_left α β γ)
  | prop_or_right α β γ => exact h_ax (.prop_or_right α β γ)
  | prop_ex_left x α β hx =>
    exact h_ax (.prop_ex_star_left x α β (Pattern.notMem_freeVars_of_notMem_vars hx))
  | prop_ex_right x α β hx =>
    exact h_ax (.prop_ex_star_right x α β (Pattern.notMem_freeVars_of_notMem_vars hx))

end HDerivedRules

end Papers.arxiv_2506_13801
