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

public import Papers.arxiv_2506_13801.GcPropositionalBasic

/-!
# Negation and Equivalence Propositional Theorems and Derived Rules in `𝒢ᶜ` (`arXiv:2506.13801v3`)

Formalizes Lemmas 6–18 of Section 1.1.1 (*Propositional connectives*,
`appML-theorems-derived-rules.tex:723-1438`) in Laurenţiu Leuştean
and Dafina Trufaş, *"Matching logic -- a new axiomatization"* (`arXiv:2506.13801v3`), under
standard Lean axioms.

Every theorem and derived rule for negation (`¬`) and equivalence (`↔`) is first proved in the
shared propositional Hilbert subcalculus `propGcCalculus` (`prop_*`) following the paper's tabular
Hilbert derivations, and immediately exported to the Chapter 1 proof system `gcCalculus` (`gc_*`)
via `liftThm`, `liftRule1`, `liftRule2`, and `liftRule3` so that Chapter 2 modules over
`tdefCalculus` and `tdefSingletonCalculus` can reuse all propositional derivations directly.

## Main declarations

- `liftRule3`: lifts a 3-premise `S₁` derivation `{α₁, α₂, α₃} ⊢_{S₁} β` along `S₁ ≲ S₂`.
- `prop_ex_falso_and` .. `prop_contraposition`, `gc_ex_falso_and` .. `gc_contraposition`: the 9
  negation, ex-falso, double-negation elimination, disjunction-implication, and contraposition
  theorems of Lemma 6 (`appML-theorems-derived-rules.tex:723-735`).
- `prop_rec_ax3_rule`, `prop_gamma_vptonegpsi_implies_gamma_psitonegvp`, `gc_rec_ax3_rule`,
  `gc_gamma_vptonegpsi_implies_gamma_psitonegvp`: the 2 contraposition derived rules of Lemma 7
  (`appML-theorems-derived-rules.tex:817-823`).
- `prop_dni` .. `prop_useful_mem_neg_1`, `gc_dni` .. `gc_useful_mem_neg_1`: the 9 double-negation
  introduction and De Morgan theorems of Lemma 8 (`appML-theorems-derived-rules.tex:842-854`).
- `prop_rule_proof_by_cases` .. `prop_proof_by_cases_extra_premise_1`,
  `gc_rule_proof_by_cases` .. `gc_proof_by_cases_extra_premise_1`: the 3 proof-by-cases derived
  rules of Lemma 9 (`appML-theorems-derived-rules.tex:954-963`).
- `prop_vpdndpsi_imp_vp_to_psi` .. `prop_iff_to_imp_right`, `gc_vpdndpsi_imp_vp_iff_psi`,
  `gc_gamma_vptopsi_psitovp_iff_vpdndpsi`: the 2 equivalence Elimination/Introduction rules of
  Lemma 10 (`appML-theorems-derived-rules.tex:995-1002`).
- `prop_sim_symm` .. `prop_sim_pairs_to_left_right_1`, `gc_sim_symm` ..
  `gc_sim_pairs_to_left_right_1`: symmetry, transitivity, and binary connective congruence rules
  for `↔` in Lemma 11 (`appML-theorems-derived-rules.tex:1010-1037`).
- `prop_sim_refl` .. `prop_distrib_sau_si`, `gc_sim_refl` .. `gc_distrib_sau_si`, plus `sau_idemp`,
  `si_idemp`, `dnd_tranz`, `sim_trans_2`, and contextual `↔`-transitivity rules: Lemmas 12–16
  (`appML-theorems-derived-rules.tex:1141-1294`).
- `prop_vpdndpsi_neg` .. `prop_vpdndpsi_si_l`, `gc_vpdndpsi_neg` .. `gc_vpdndpsi_si_l`, and
  `prop_gamma_dnd_cong_neg` .. `prop_sim_pairs_and_right`, `gc_gamma_dnd_cong_neg` ..
  `gc_sim_pairs_and_right`: internal and rule forms of unary/one-sided `↔`-congruence in
  Lemmas 17–18 (`appML-theorems-derived-rules.tex:1296-1438`).
-/

public section

universe u v

namespace Papers.arxiv_2506_13801

open MatchingLogic

section PropositionalNegIff

variable {Sym : Type v} {V : Type u}

/-- Lift a 3-premise `S₁` derivation `{α₁, α₂, α₃} ⊢_{S₁} β` along `S₁ ≲ S₂`. -/
theorem liftRule3 {S₁ S₂ : HilbertCalculus Sym V} (hW : S₁.IsWeakerThan S₂)
    {Γ : Set (Pattern Sym V)} {α₁ α₂ α₃ β : Pattern Sym V}
    (hr : S₁.Provable {α₁, α₂, α₃} β) (h₁ : S₂.Provable Γ α₁) (h₂ : S₂.Provable Γ α₂)
    (h₃ : S₂.Provable Γ α₃) : S₂.Provable Γ β :=
  ((HilbertCalculus.isWeakerThan_def S₁ S₂ ▸ hW) {α₁, α₂, α₃} β hr).cut (by
    rintro δ (rfl | rfl | rfl)
    · exact h₁
    · exact h₂
    · exact h₃)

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

private theorem hyp_triple_1 (α₁ α₂ α₃ : Pattern Sym V) :
    propGcCalculus.Provable {α₁, α₂, α₃} α₁ :=
  .hyp (Set.mem_insert α₁ {α₂, α₃})

private theorem hyp_triple_2 (α₁ α₂ α₃ : Pattern Sym V) :
    propGcCalculus.Provable {α₁, α₂, α₃} α₂ :=
  .hyp (Set.mem_insert_of_mem α₁ (Set.mem_insert α₂ {α₃}))

private theorem hyp_triple_3 (α₁ α₂ α₃ : Pattern Sym V) :
    propGcCalculus.Provable {α₁, α₂, α₃} α₃ :=
  .hyp (Set.mem_insert_of_mem α₁ (Set.mem_insert_of_mem α₂ (Set.mem_singleton α₃)))

private theorem iff_imp_left (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (φ.iff ψ) (.imp φ ψ)) :=
  Pattern.iff_def φ ψ ▸ propGc_ax (.weakening_and (.imp φ ψ) (.imp ψ φ))

private theorem iff_imp_right (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (φ.iff ψ) (.imp ψ φ)) :=
  Pattern.iff_def φ ψ ▸ prop_weak_si_2 (.imp φ ψ) (.imp ψ φ)

/-! ### Lemma 6 (`appML-theorems-derived-rules.tex:723-735`) -/

/-- Propositional `∅`-theorem for `\label{ex-falso-and}`
(`appML-theorems-derived-rules.tex:725`). -/
theorem prop_ex_falso_and (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and φ (.neg φ)) ψ) := by
  have h₃ := propGc_syllogism (prop_mp_axiom_2 φ .bot) (propGc_ax (.ex_falso ψ))
  have h₅ := propRule1
    (prop_gamma_vp_to_psi_imp_gamma_vp_si_chi_to_psi_si_chi_right (.neg φ) (.imp φ .bot) φ)
    (propGc_ax (Γ := ∅) (.axiom_not_1 φ))
  exact propGc_syllogism h₅ h₃

/-- `appML-theorems-derived-rules.tex:725`: `⊢ φ ∧ ¬φ → ψ`. -/
theorem gc_ex_falso_and (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and φ (.neg φ)) ψ) :=
  liftThm propGc_weaker_gc (prop_ex_falso_and φ ψ)

/-- Propositional `∅`-theorem for `\label{ex-falso-impl}`
(`appML-theorems-derived-rules.tex:726`). -/
theorem prop_ex_falso_impl (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp φ (.imp (.neg φ) ψ)) :=
  propGc_exportation (prop_ex_falso_and φ ψ)

/-- `appML-theorems-derived-rules.tex:726`: `⊢ φ → (¬φ → ψ)`. -/
theorem gc_ex_falso_impl (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp φ (.imp (.neg φ) ψ)) :=
  liftThm propGc_weaker_gc (prop_ex_falso_impl φ ψ)

/-- Propositional `∅`-theorem for `\label{ex-falso-impl-1}`
(`appML-theorems-derived-rules.tex:727`). -/
theorem prop_ex_falso_impl_1 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.neg φ) (.imp φ ψ)) :=
  propRule1 (prop_vp_to_psi_to_chi_psi_to_vp_to_chi φ (.neg φ) ψ) (prop_ex_falso_impl φ ψ)

/-- `appML-theorems-derived-rules.tex:727`: `⊢ ¬φ → (φ → ψ)`. -/
theorem gc_ex_falso_impl_1 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.neg φ) (.imp φ ψ)) :=
  liftThm propGc_weaker_gc (prop_ex_falso_impl_1 φ ψ)

/-- Propositional `∅`-theorem for `\label{negnegvp-vp}`
(`appML-theorems-derived-rules.tex:728`). -/
theorem prop_negnegvp_vp (φ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.neg (.neg φ)) φ) := by
  have h₂ := prop_vp_to_psi_to_vp φ (.neg (.neg φ))
  have h₄ := propGc_exportation (prop_ex_falso_and (.neg φ) φ)
  have h₅ := propRule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi φ (.neg φ) (.imp (.neg (.neg φ)) φ))
    h₂ h₄
  exact propGc_mp (propGc_ax (.lem φ)) h₅

/-- `appML-theorems-derived-rules.tex:728`: `⊢ ¬¬φ → φ`. -/
theorem gc_negnegvp_vp (φ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.neg (.neg φ)) φ) :=
  liftThm propGc_weaker_gc (prop_negnegvp_vp φ)

/-- Propositional `∅`-theorem for `\label{axiom-or-2}`
(`appML-theorems-derived-rules.tex:729`). -/
theorem prop_axiom_or_2 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.imp (.neg φ) ψ) (.or φ ψ)) := by
  have h₂ := propRule1 (prop_vp_implies_psi_to_vp (.imp φ (.or φ ψ)) (.imp (.neg φ) ψ))
    (propGc_ax (Γ := ∅) (.weakening_or φ ψ))
  have h₃ := propRule1 (prop_vp_to_psi_to_chi_psi_to_vp_to_chi (.imp (.neg φ) ψ) φ (.or φ ψ)) h₂
  have h₇ := propGc_exportation
    (propGc_syllogism (prop_mp_axiom_2 (.neg φ) ψ) (prop_weak_sau_2 φ ψ))
  have h₈ := propRule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi φ (.neg φ)
      (.imp (.imp (.neg φ) ψ) (.or φ ψ)))
    h₃ h₇
  exact propGc_mp (propGc_ax (.lem φ)) h₈

/-- `appML-theorems-derived-rules.tex:729`: `⊢ (¬φ → ψ) → φ ∨ ψ`. -/
theorem gc_axiom_or_2 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.imp (.neg φ) ψ) (.or φ ψ)) :=
  liftThm propGc_weaker_gc (prop_axiom_or_2 φ ψ)

/-- Propositional `∅`-theorem for `\label{disj-impl-1}`
(`appML-theorems-derived-rules.tex:730`). -/
theorem prop_disj_impl_1 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.imp φ ψ) (.or (.neg φ) ψ)) := by
  have h₃ := propRule1 (prop_vp_to_psi_imp_psi_to_chi_tto_vp_to_chi (.neg (.neg φ)) φ ψ)
    (prop_negnegvp_vp φ)
  exact propGc_syllogism h₃ (prop_axiom_or_2 (.neg φ) ψ)

/-- `appML-theorems-derived-rules.tex:730`: `⊢ (φ → ψ) → ¬φ ∨ ψ`. -/
theorem gc_disj_impl_1 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.imp φ ψ) (.or (.neg φ) ψ)) :=
  liftThm propGc_weaker_gc (prop_disj_impl_1 φ ψ)

/-- Propositional `∅`-theorem for `\label{vptonegpsi-to-psitonegvp}`
(`appML-theorems-derived-rules.tex:731`). -/
theorem prop_vptonegpsi_to_psitonegvp (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.imp φ (.neg ψ)) (.imp ψ (.neg φ))) := by
  have h₂ := propRule1
    (prop_gamma_vp_to_psi_imp_gamma_chi_to_vp_chi_to_psi (.neg ψ) (.imp ψ .bot) φ)
    (propGc_ax (Γ := ∅) (.axiom_not_1 ψ))
  have h₄ := propGc_syllogism h₂ (prop_vp_to_psi_to_chi_to_psi_to_vp_to_chi φ ψ .bot)
  have h₆ := propRule1
    (prop_gamma_vp_to_psi_imp_gamma_chi_to_vp_chi_to_psi (.imp φ .bot) (.neg φ) ψ)
    (propGc_ax (Γ := ∅) (.axiom_not_2 φ))
  exact propGc_syllogism h₄ h₆

/-- `appML-theorems-derived-rules.tex:731`:
`⊢ (φ → ¬ψ) → (ψ → ¬φ)`. -/
theorem gc_vptonegpsi_to_psitonegvp (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.imp φ (.neg ψ)) (.imp ψ (.neg φ))) :=
  liftThm propGc_weaker_gc (prop_vptonegpsi_to_psitonegvp φ ψ)

/-- Propositional `∅`-theorem for `\label{axiom-or-1}`
(`appML-theorems-derived-rules.tex:732`). -/
theorem prop_axiom_or_1 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.or φ ψ) (.imp (.neg φ) ψ)) :=
  propRule2 (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi φ ψ (.imp (.neg φ) ψ))
    (prop_ex_falso_impl φ ψ) (prop_vp_to_psi_to_vp ψ (.neg φ))

/-- `appML-theorems-derived-rules.tex:732`: `⊢ φ ∨ ψ → (¬φ → ψ)`. -/
theorem gc_axiom_or_1 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.or φ ψ) (.imp (.neg φ) ψ)) :=
  liftThm propGc_weaker_gc (prop_axiom_or_1 φ ψ)

/-- Propositional `∅`-theorem for `\label{contraposition}`
(`appML-theorems-derived-rules.tex:733`). -/
theorem prop_contraposition (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.imp φ ψ) (.imp (.neg ψ) (.neg φ))) := by
  let γ : Pattern Sym V := .and (.and (.imp φ ψ) (.neg ψ)) φ
  have h₁ := prop_weak_si_3_l (.imp φ ψ) (.neg ψ) φ
  have h₂ := prop_weak_si_3_r (.imp φ ψ) (.neg ψ) φ
  have h₃ := prop_weak_si_2 (.and (.imp φ ψ) (.neg ψ)) φ
  have h₄ := propRule2 (prop_vp_to_psi_and_vp_to_psi_to_chi_implies_vp_to_chi γ φ ψ) h₃ h₁
  have h₅ := propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp γ ψ (.neg ψ)) h₄ h₂
  have h₈ := propGc_exportation (propGc_syllogism h₅ (prop_ex_falso_and ψ .bot))
  exact propGc_exportation (propGc_syllogism h₈ (propGc_ax (.axiom_not_2 φ)))

/-- `appML-theorems-derived-rules.tex:733`:
`⊢ (φ → ψ) → (¬ψ → ¬φ)`. -/
theorem gc_contraposition (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.imp φ ψ) (.imp (.neg ψ) (.neg φ))) :=
  liftThm propGc_weaker_gc (prop_contraposition φ ψ)

/-! ### Lemma 7 (`appML-theorems-derived-rules.tex:817-823`) -/

/-- Propositional derivation for `\label{rec-ax3-rule}`
(`appML-theorems-derived-rules.tex:819`). -/
theorem prop_rec_ax3_rule (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ} (.imp (.neg ψ) (.neg φ)) :=
  propGc_mp (hyp_single (.imp φ ψ)) (propThm (prop_contraposition φ ψ))

/-- `appML-theorems-derived-rules.tex:819`:
`Γ ⊢ φ → ψ` implies `Γ ⊢ ¬ψ → ¬φ`. -/
theorem gc_rec_ax3_rule {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp (.neg ψ) (.neg φ)) :=
  liftRule1 propGc_weaker_gc (prop_rec_ax3_rule φ ψ) h

/-- Propositional derivation for `\label{Gamma-vptonegpsi-implies-Gamma-psitonegvp}`
(`appML-theorems-derived-rules.tex:820-821`). -/
theorem prop_gamma_vptonegpsi_implies_gamma_psitonegvp (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ (.neg ψ)} (.imp ψ (.neg φ)) :=
  propGc_mp (hyp_single (.imp φ (.neg ψ))) (propThm (prop_vptonegpsi_to_psitonegvp φ ψ))

/-- `appML-theorems-derived-rules.tex:820-821`:
`Γ ⊢ φ → ¬ψ` implies `Γ ⊢ ψ → ¬φ`. -/
theorem gc_gamma_vptonegpsi_implies_gamma_psitonegvp
    {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (.imp φ (.neg ψ))) :
    gcCalculus.Provable Γ (.imp ψ (.neg φ)) :=
  liftRule1 propGc_weaker_gc (prop_gamma_vptonegpsi_implies_gamma_psitonegvp φ ψ) h

/-! ### Lemma 8 (`appML-theorems-derived-rules.tex:842-854`) -/

/-- Propositional `∅`-theorem for `\label{dni}` (`appML-theorems-derived-rules.tex:844`). -/
theorem prop_dni (φ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp φ (.neg (.neg φ))) := by
  have h₃ := propGc_syllogism (prop_mp_axiom_3 φ .bot) (propGc_ax (.axiom_not_2 (.imp φ .bot)))
  have h₅ := propRule1 (prop_rec_ax3_rule (.neg φ) (.imp φ .bot))
    (propGc_ax (Γ := ∅) (.axiom_not_1 φ))
  exact propGc_syllogism h₃ h₅

/-- `appML-theorems-derived-rules.tex:844`: `⊢ φ → ¬¬φ`. -/
theorem gc_dni (φ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp φ (.neg (.neg φ))) :=
  liftThm propGc_weaker_gc (prop_dni φ)

/-- Propositional `∅`-theorem for `\label{axiom-and-1}`
(`appML-theorems-derived-rules.tex:845`). -/
theorem prop_axiom_and_1 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and φ ψ) (.neg (.or (.neg φ) (.neg ψ)))) := by
  have h₂ := propRule1 (prop_rec_ax3_rule (.and φ ψ) φ) (propGc_ax (Γ := ∅) (.weakening_and φ ψ))
  have h₄ := propRule1 (prop_rec_ax3_rule (.and φ ψ) ψ) (prop_weak_si_2 φ ψ)
  have h₅ := propRule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi (.neg φ) (.neg ψ) (.neg (.and φ ψ)))
    h₂ h₄
  have h₆ := propRule1 (prop_rec_ax3_rule (.or (.neg φ) (.neg ψ)) (.neg (.and φ ψ))) h₅
  exact propGc_syllogism (prop_dni (.and φ ψ)) h₆

/-- `appML-theorems-derived-rules.tex:845`:
`⊢ φ ∧ ψ → ¬(¬φ ∨ ¬ψ)`. -/
theorem gc_axiom_and_1 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and φ ψ) (.neg (.or (.neg φ) (.neg ψ)))) :=
  liftThm propGc_weaker_gc (prop_axiom_and_1 φ ψ)

/-- Propositional `∅`-theorem for `\label{axiom-and-2}`
(`appML-theorems-derived-rules.tex:846`). -/
theorem prop_axiom_and_2 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.neg (.or (.neg φ) (.neg ψ))) (.and φ ψ)) := by
  have h₃ := propRule1 (prop_vp_to_psi_imp_psi_to_chi_tto_vp_to_chi (.neg (.neg φ)) φ (.neg ψ))
    (prop_negnegvp_vp φ)
  have h₆ := propGc_syllogism (propGc_ax (.axiom_not_1 (.and φ ψ)))
    (prop_vp_si_psi_to_chi_to_vp_to_psi_to_chi φ ψ .bot)
  have h₈ := propRule1
    (prop_gamma_vp_to_psi_imp_gamma_chi_to_vp_chi_to_psi (.imp ψ .bot) (.neg ψ) φ)
    (propGc_ax (Γ := ∅) (.axiom_not_2 ψ))
  have h₁₀ := propGc_syllogism (propGc_syllogism h₆ h₈) h₃
  have h₁₁ := propGc_syllogism h₁₀ (prop_axiom_or_2 (.neg φ) (.neg ψ))
  have h₁₂ := propRule1 (prop_rec_ax3_rule (.neg (.and φ ψ)) (.or (.neg φ) (.neg ψ))) h₁₁
  exact propGc_syllogism h₁₂ (prop_negnegvp_vp (.and φ ψ))

/-- `appML-theorems-derived-rules.tex:846`:
`⊢ ¬(¬φ ∨ ¬ψ) → φ ∧ ψ`. -/
theorem gc_axiom_and_2 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.neg (.or (.neg φ) (.neg ψ))) (.and φ ψ)) :=
  liftThm propGc_weaker_gc (prop_axiom_and_2 φ ψ)

/-- Propositional `∅`-theorem for `\label{disj-impl-2}`
(`appML-theorems-derived-rules.tex:847`). -/
theorem prop_disj_impl_2 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.or (.neg φ) ψ) (.imp φ ψ)) :=
  propRule2 (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi (.neg φ) ψ (.imp φ ψ))
    (prop_ex_falso_impl_1 φ ψ) (prop_vp_to_psi_to_vp ψ φ)

/-- `appML-theorems-derived-rules.tex:847`: `⊢ ¬φ ∨ ψ → (φ → ψ)`. -/
theorem gc_disj_impl_2 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.or (.neg φ) ψ) (.imp φ ψ)) :=
  liftThm propGc_weaker_gc (prop_disj_impl_2 φ ψ)

/-- Propositional `∅`-theorem for `\label{de-morgan-and-2}`
(`appML-theorems-derived-rules.tex:848`). -/
theorem prop_de_morgan_and_2 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.neg (.and φ ψ)) (.or (.neg φ) (.neg ψ))) := by
  have h₂ := propRule1 (prop_rec_ax3_rule (.neg (.or (.neg φ) (.neg ψ))) (.and φ ψ))
    (prop_axiom_and_2 φ ψ)
  exact propGc_syllogism h₂ (prop_negnegvp_vp (.or (.neg φ) (.neg ψ)))

/-- `appML-theorems-derived-rules.tex:848`:
`⊢ ¬(φ ∧ ψ) → ¬φ ∨ ¬ψ`. -/
theorem gc_de_morgan_and_2 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.neg (.and φ ψ)) (.or (.neg φ) (.neg ψ))) :=
  liftThm propGc_weaker_gc (prop_de_morgan_and_2 φ ψ)

/-- Propositional `∅`-theorem for `\label{de-morgan-or-1}`
(`appML-theorems-derived-rules.tex:849`). -/
theorem prop_de_morgan_or_1 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.or (.neg φ) (.neg ψ)) (.neg (.and φ ψ))) := by
  have h₂ := propRule1 (prop_rec_ax3_rule (.and φ ψ) φ) (propGc_ax (Γ := ∅) (.weakening_and φ ψ))
  have h₄ := propRule1 (prop_rec_ax3_rule (.and φ ψ) ψ) (prop_weak_si_2 φ ψ)
  exact propRule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi (.neg φ) (.neg ψ) (.neg (.and φ ψ)))
    h₂ h₄

/-- `appML-theorems-derived-rules.tex:849`:
`⊢ ¬φ ∨ ¬ψ → ¬(φ ∧ ψ)`. -/
theorem gc_de_morgan_or_1 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.or (.neg φ) (.neg ψ)) (.neg (.and φ ψ))) :=
  liftThm propGc_weaker_gc (prop_de_morgan_or_1 φ ψ)

/-- Propositional `∅`-theorem for `\label{de-morgan-or-2}`
(`appML-theorems-derived-rules.tex:850`). -/
theorem prop_de_morgan_or_2 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.neg (.or φ ψ)) (.and (.neg φ) (.neg ψ))) := by
  have h₂ := propRule1 (prop_rec_ax3_rule φ (.or φ ψ)) (propGc_ax (Γ := ∅) (.weakening_or φ ψ))
  have h₄ := propRule1 (prop_rec_ax3_rule ψ (.or φ ψ)) (prop_weak_sau_2 φ ψ)
  exact propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (.neg (.or φ ψ)) (.neg φ) (.neg ψ))
    h₂ h₄

/-- `appML-theorems-derived-rules.tex:850`:
`⊢ ¬(φ ∨ ψ) → ¬φ ∧ ¬ψ`. -/
theorem gc_de_morgan_or_2 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.neg (.or φ ψ)) (.and (.neg φ) (.neg ψ))) :=
  liftThm propGc_weaker_gc (prop_de_morgan_or_2 φ ψ)

/-- Propositional `∅`-theorem for `\label{de-morgan-and-1}`
(`appML-theorems-derived-rules.tex:851`). -/
theorem prop_de_morgan_and_1 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and (.neg φ) (.neg ψ)) (.neg (.or φ ψ))) := by
  have h₃ := propGc_syllogism (propGc_ax (Γ := ∅) (.weakening_and (.neg φ) (.neg ψ)))
    (propGc_ax (.axiom_not_1 φ))
  have h₆ := propGc_syllogism (prop_weak_si_2 (.neg φ) (.neg ψ)) (propGc_ax (.axiom_not_1 ψ))
  have h₇ := propRule2
    (prop_vp_to_psi_to_chi_si_vp_to_gamma_to_chi_to_vp_to_psi_sau_gamma_to_chi
      (.and (.neg φ) (.neg ψ)) φ .bot ψ)
    h₃ h₆
  exact propGc_syllogism h₇ (propGc_ax (.axiom_not_2 (.or φ ψ)))

/-- `appML-theorems-derived-rules.tex:851`:
`⊢ ¬φ ∧ ¬ψ → ¬(φ ∨ ψ)`. -/
theorem gc_de_morgan_and_1 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and (.neg φ) (.neg ψ)) (.neg (.or φ ψ))) :=
  liftThm propGc_weaker_gc (prop_de_morgan_and_1 φ ψ)

/-- Propositional `∅`-theorem for `\label{useful-mem-neg-1}`
(`appML-theorems-derived-rules.tex:852`). -/
theorem prop_useful_mem_neg_1 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.or (.neg φ) (.neg ψ)) (.imp ψ (.neg φ))) :=
  propGc_syllogism (propGc_ax (.permutation_or (.neg φ) (.neg ψ))) (prop_disj_impl_2 ψ (.neg φ))

/-- `appML-theorems-derived-rules.tex:852`:
`⊢ ¬φ ∨ ¬ψ → (ψ → ¬φ)`. -/
theorem gc_useful_mem_neg_1 (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.or (.neg φ) (.neg ψ)) (.imp ψ (.neg φ))) :=
  liftThm propGc_weaker_gc (prop_useful_mem_neg_1 φ ψ)

/-! ### Lemma 9 (`appML-theorems-derived-rules.tex:954-963`) -/

/-- Propositional derivation for `\label{rule-proof-by-cases}`
(`appML-theorems-derived-rules.tex:956-957`). -/
theorem prop_rule_proof_by_cases (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ, .imp (.neg φ) ψ} ψ := by
  have h₃ := propRule2 (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi φ (.neg φ) ψ)
    (hyp_pair_left (.imp φ ψ) (.imp (.neg φ) ψ))
    (hyp_pair_right (.imp φ ψ) (.imp (.neg φ) ψ))
  exact propGc_mp (propGc_ax (.lem φ)) h₃

/-- `appML-theorems-derived-rules.tex:956-957`:
`Γ ⊢ φ → ψ` and `Γ ⊢ ¬φ → ψ` imply `Γ ⊢ ψ`. -/
theorem gc_rule_proof_by_cases {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (.imp φ ψ)) (h₂ : gcCalculus.Provable Γ (.imp (.neg φ) ψ)) :
    gcCalculus.Provable Γ ψ :=
  liftRule2 propGc_weaker_gc (prop_rule_proof_by_cases φ ψ) h₁ h₂

/-- Propositional derivation for `\label{proof-by-cases-extra-premise}`
(`appML-theorems-derived-rules.tex:958-959`). -/
theorem prop_proof_by_cases_extra_premise (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp (.and ψ φ) χ, .imp (.and (.neg ψ) φ) χ} (.imp φ χ) := by
  have h₂ := propGc_exportation (hyp_pair_left (.imp (.and ψ φ) χ) (.imp (.and (.neg ψ) φ) χ))
  have h₄ := propGc_exportation (hyp_pair_right (.imp (.and ψ φ) χ) (.imp (.and (.neg ψ) φ) χ))
  exact propRule2 (prop_rule_proof_by_cases ψ (.imp φ χ)) h₂ h₄

/-- `appML-theorems-derived-rules.tex:958-959`:
`Γ ⊢ ψ ∧ φ → χ` and `Γ ⊢ ¬ψ ∧ φ → χ` imply `Γ ⊢ φ → χ`. -/
theorem gc_proof_by_cases_extra_premise {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (.imp (.and ψ φ) χ))
    (h₂ : gcCalculus.Provable Γ (.imp (.and (.neg ψ) φ) χ)) :
    gcCalculus.Provable Γ (.imp φ χ) :=
  liftRule2 propGc_weaker_gc (prop_proof_by_cases_extra_premise φ ψ χ) h₁ h₂

/-- Propositional derivation for `\label{proof-by-cases-extra-premise-1}`
(`appML-theorems-derived-rules.tex:960-961`). -/
theorem prop_proof_by_cases_extra_premise_1 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {.imp (.and φ ψ) χ, .imp (.and φ (.neg ψ)) χ} (.imp φ χ) := by
  have h₂ := propRule1 (prop_vp_si_psi_implies_chi_perm φ ψ χ)
    (hyp_pair_left (.imp (.and φ ψ) χ) (.imp (.and φ (.neg ψ)) χ))
  have h₄ := propRule1 (prop_vp_si_psi_implies_chi_perm φ (.neg ψ) χ)
    (hyp_pair_right (.imp (.and φ ψ) χ) (.imp (.and φ (.neg ψ)) χ))
  exact propRule2 (prop_proof_by_cases_extra_premise φ ψ χ) h₂ h₄

/-- `appML-theorems-derived-rules.tex:960-961`:
`Γ ⊢ φ ∧ ψ → χ` and `Γ ⊢ φ ∧ ¬ψ → χ` imply `Γ ⊢ φ → χ`. -/
theorem gc_proof_by_cases_extra_premise_1 {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (.imp (.and φ ψ) χ))
    (h₂ : gcCalculus.Provable Γ (.imp (.and φ (.neg ψ)) χ)) :
    gcCalculus.Provable Γ (.imp φ χ) :=
  liftRule2 propGc_weaker_gc (prop_proof_by_cases_extra_premise_1 φ ψ χ) h₁ h₂

/-! ### Lemma 10 (`appML-theorems-derived-rules.tex:995-1002`) -/

/-- Forward propositional derivation for `\label{Gamma-vptopsi-psitovp-iff-vpdndpsi}`
(`appML-theorems-derived-rules.tex:999-1000`). -/
theorem prop_imp_and_imp_to_iff (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ ψ, .imp ψ φ} (φ.iff ψ) :=
  Pattern.iff_def φ ψ ▸ prop_gamma_vp_psi_vp_si_psi_mp (.imp φ ψ) (.imp ψ φ)

/-- Left converse propositional derivation for `\label{Gamma-vptopsi-psitovp-iff-vpdndpsi}`
(`appML-theorems-derived-rules.tex:999-1000`). -/
theorem prop_iff_to_imp_left (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff ψ} (.imp φ ψ) :=
  Pattern.iff_def φ ψ ▸ prop_gamma_vp_psi_vp_si_psi_mpr_left (.imp φ ψ) (.imp ψ φ)

/-- Right converse propositional derivation for `\label{Gamma-vptopsi-psitovp-iff-vpdndpsi}`
(`appML-theorems-derived-rules.tex:999-1000`). -/
theorem prop_iff_to_imp_right (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff ψ} (.imp ψ φ) :=
  Pattern.iff_def φ ψ ▸ prop_gamma_vp_psi_vp_si_psi_mpr_right (.imp φ ψ) (.imp ψ φ)

/-- Forward propositional modus-ponens derivation for `\label{vpdndpsi-imp-vp-iff-psi}`
(`appML-theorems-derived-rules.tex:997-998`). -/
theorem prop_vpdndpsi_imp_vp_to_psi (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff ψ, φ} ψ :=
  propGc_mp (hyp_pair_right (φ.iff ψ) φ)
    (propRule1 (prop_iff_to_imp_left φ ψ) (hyp_pair_left (φ.iff ψ) φ))

/-- Converse propositional modus-ponens derivation for `\label{vpdndpsi-imp-vp-iff-psi}`
(`appML-theorems-derived-rules.tex:997-998`). -/
theorem prop_vpdndpsi_imp_psi_to_vp (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff ψ, ψ} φ :=
  propGc_mp (hyp_pair_right (φ.iff ψ) ψ)
    (propRule1 (prop_iff_to_imp_right φ ψ) (hyp_pair_left (φ.iff ψ) ψ))

/-- `appML-theorems-derived-rules.tex:997-998`:
`Γ ⊢ φ ↔ ψ` implies `(Γ ⊢ φ ↔ Γ ⊢ ψ)`. -/
theorem gc_vpdndpsi_imp_vp_iff_psi {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (φ.iff ψ)) :
    gcCalculus.Provable Γ φ ↔ gcCalculus.Provable Γ ψ :=
  ⟨liftRule2 propGc_weaker_gc (prop_vpdndpsi_imp_vp_to_psi φ ψ) h,
    liftRule2 propGc_weaker_gc (prop_vpdndpsi_imp_psi_to_vp φ ψ) h⟩

/-- `appML-theorems-derived-rules.tex:999-1000`:
`Γ ⊢ φ → ψ` and `Γ ⊢ ψ → φ` iff `Γ ⊢ φ ↔ ψ`. -/
theorem gc_gamma_vptopsi_psitovp_iff_vpdndpsi {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V} :
    gcCalculus.Provable Γ (.imp φ ψ) ∧ gcCalculus.Provable Γ (.imp ψ φ) ↔
      gcCalculus.Provable Γ (φ.iff ψ) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ liftRule2 propGc_weaker_gc (prop_imp_and_imp_to_iff φ ψ) h₁ h₂,
    fun h ↦ ⟨liftRule1 propGc_weaker_gc (prop_iff_to_imp_left φ ψ) h,
      liftRule1 propGc_weaker_gc (prop_iff_to_imp_right φ ψ) h⟩⟩

/-! ### Lemma 11 (`appML-theorems-derived-rules.tex:1010-1037`) -/

/-- Propositional derivation for `\label{sim-symm}`
(`appML-theorems-derived-rules.tex:1012-1013`). -/
theorem prop_sim_symm (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff ψ} (ψ.iff φ) :=
  propRule2 (prop_imp_and_imp_to_iff ψ φ)
    (propRule1 (prop_iff_to_imp_right φ ψ) (hyp_single (φ.iff ψ)))
    (propRule1 (prop_iff_to_imp_left φ ψ) (hyp_single (φ.iff ψ)))

/-- `appML-theorems-derived-rules.tex:1012-1013`:
`Γ ⊢ φ ↔ ψ` implies `Γ ⊢ ψ ↔ φ`. -/
theorem gc_sim_symm {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (φ.iff ψ)) :
    gcCalculus.Provable Γ (ψ.iff φ) :=
  liftRule1 propGc_weaker_gc (prop_sim_symm φ ψ) h

/-- Propositional derivation for `\label{sim-trans}`
(`appML-theorems-derived-rules.tex:1014-1015`). -/
theorem prop_sim_trans (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff ψ, ψ.iff χ} (φ.iff χ) := by
  have h₁ := hyp_pair_left (φ.iff ψ) (ψ.iff χ)
  have h₂ := hyp_pair_right (φ.iff ψ) (ψ.iff χ)
  have h₅ := propGc_syllogism (propRule1 (prop_iff_to_imp_left φ ψ) h₁)
    (propRule1 (prop_iff_to_imp_left ψ χ) h₂)
  have h₈ := propGc_syllogism (propRule1 (prop_iff_to_imp_right ψ χ) h₂)
    (propRule1 (prop_iff_to_imp_right φ ψ) h₁)
  exact propRule2 (prop_imp_and_imp_to_iff φ χ) h₅ h₈

/-- `appML-theorems-derived-rules.tex:1014-1015`:
`Γ ⊢ φ ↔ ψ` and `Γ ⊢ ψ ↔ χ` imply `Γ ⊢ φ ↔ χ`. -/
theorem gc_sim_trans {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (φ.iff ψ)) (h₂ : gcCalculus.Provable Γ (ψ.iff χ)) :
    gcCalculus.Provable Γ (φ.iff χ) :=
  liftRule2 propGc_weaker_gc (prop_sim_trans φ ψ χ) h₁ h₂

/-- Propositional derivation for `\label{sim-pairs-or}`
(`appML-theorems-derived-rules.tex:1016-1017`). -/
theorem prop_sim_pairs_or (φ φ' ψ ψ' : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff φ', ψ.iff ψ'} ((φ.or ψ).iff (φ'.or ψ')) := by
  have h₁ := hyp_pair_left (φ.iff φ') (ψ.iff ψ')
  have h₃ := hyp_pair_right (φ.iff φ') (ψ.iff ψ')
  have h₅ := propRule2 (prop_vp_to_psi_and_chi_to_gamma_implies_sau φ φ' ψ ψ')
    (propRule1 (prop_iff_to_imp_left φ φ') h₁) (propRule1 (prop_iff_to_imp_left ψ ψ') h₃)
  have h₈ := propRule2 (prop_vp_to_psi_and_chi_to_gamma_implies_sau φ' φ ψ' ψ)
    (propRule1 (prop_iff_to_imp_right φ φ') h₁) (propRule1 (prop_iff_to_imp_right ψ ψ') h₃)
  exact propRule2 (prop_imp_and_imp_to_iff (.or φ ψ) (.or φ' ψ')) h₅ h₈

/-- `appML-theorems-derived-rules.tex:1016-1017`:
`Γ ⊢ φ ↔ φ'` and `Γ ⊢ ψ ↔ ψ'` imply `Γ ⊢ (φ ∨ ψ) ↔ (φ' ∨ ψ')`. -/
theorem gc_sim_pairs_or {Γ : Set (Pattern Sym V)} {φ φ' ψ ψ' : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (φ.iff φ')) (h₂ : gcCalculus.Provable Γ (ψ.iff ψ')) :
    gcCalculus.Provable Γ ((φ.or ψ).iff (φ'.or ψ')) :=
  liftRule2 propGc_weaker_gc (prop_sim_pairs_or φ φ' ψ ψ') h₁ h₂

/-- Propositional derivation for `\label{sim-pairs-and}`
(`appML-theorems-derived-rules.tex:1018-1020`). -/
theorem prop_sim_pairs_and (φ φ' ψ ψ' : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff φ', ψ.iff ψ'} ((φ.and ψ).iff (φ'.and ψ')) := by
  have h₁ := hyp_pair_left (φ.iff φ') (ψ.iff ψ')
  have h₃ := hyp_pair_right (φ.iff φ') (ψ.iff ψ')
  have h₅ := propRule2 (prop_psi_to_vp_chi_to_gamma_vp_si_chi_to_psi_si_gamma φ φ' ψ ψ')
    (propRule1 (prop_iff_to_imp_left φ φ') h₁) (propRule1 (prop_iff_to_imp_left ψ ψ') h₃)
  have h₈ := propRule2 (prop_psi_to_vp_chi_to_gamma_vp_si_chi_to_psi_si_gamma φ' φ ψ' ψ)
    (propRule1 (prop_iff_to_imp_right φ φ') h₁) (propRule1 (prop_iff_to_imp_right ψ ψ') h₃)
  exact propRule2 (prop_imp_and_imp_to_iff (.and φ ψ) (.and φ' ψ')) h₅ h₈

/-- `appML-theorems-derived-rules.tex:1018-1020`:
`Γ ⊢ φ ↔ φ'` and `Γ ⊢ ψ ↔ ψ'` imply `Γ ⊢ (φ ∧ ψ) ↔ (φ' ∧ ψ')`. -/
theorem gc_sim_pairs_and {Γ : Set (Pattern Sym V)} {φ φ' ψ ψ' : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (φ.iff φ')) (h₂ : gcCalculus.Provable Γ (ψ.iff ψ')) :
    gcCalculus.Provable Γ ((φ.and ψ).iff (φ'.and ψ')) :=
  liftRule2 propGc_weaker_gc (prop_sim_pairs_and φ φ' ψ ψ') h₁ h₂

/-- Propositional derivation for `\label{sim-pairs-to}`
(`appML-theorems-derived-rules.tex:1021-1023`). -/
theorem prop_sim_pairs_to (φ φ' ψ ψ' : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff φ', ψ.iff ψ'} ((φ.imp ψ).iff (φ'.imp ψ')) := by
  have h₁ := hyp_pair_left (φ.iff φ') (ψ.iff ψ')
  have h₃ := hyp_pair_right (φ.iff φ') (ψ.iff ψ')
  have h₅ := propRule2 (prop_imp_mono_imp φ φ' ψ ψ')
    (propRule1 (prop_iff_to_imp_right φ φ') h₁) (propRule1 (prop_iff_to_imp_left ψ ψ') h₃)
  have h₈ := propRule2 (prop_imp_mono_imp φ' φ ψ' ψ)
    (propRule1 (prop_iff_to_imp_left φ φ') h₁) (propRule1 (prop_iff_to_imp_right ψ ψ') h₃)
  exact propRule2 (prop_imp_and_imp_to_iff (.imp φ ψ) (.imp φ' ψ')) h₅ h₈

/-- `appML-theorems-derived-rules.tex:1021-1023`:
`Γ ⊢ φ ↔ φ'` and `Γ ⊢ ψ ↔ ψ'` imply `Γ ⊢ (φ → ψ) ↔ (φ' → ψ')`. -/
theorem gc_sim_pairs_to {Γ : Set (Pattern Sym V)} {φ φ' ψ ψ' : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (φ.iff φ')) (h₂ : gcCalculus.Provable Γ (ψ.iff ψ')) :
    gcCalculus.Provable Γ ((φ.imp ψ).iff (φ'.imp ψ')) :=
  liftRule2 propGc_weaker_gc (prop_sim_pairs_to φ φ' ψ ψ') h₁ h₂

/-- Propositional derivation for
`\label{Gamma-vpdndvpp-and-Gamma-psidndpsip-implies-Gamma-vpdndpsitovppdndpsip}`
(`appML-theorems-derived-rules.tex:1024-1026`). -/
theorem prop_sim_pairs_iff_imp (φ φ' ψ ψ' : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff φ', ψ.iff ψ'} (.imp (φ.iff ψ) (φ'.iff ψ')) := by
  have h₁ := hyp_pair_left (φ.iff φ') (ψ.iff ψ')
  have h₃ := hyp_pair_right (φ.iff φ') (ψ.iff ψ')
  have h₅ := propRule2 (prop_imp_mono_imp φ φ' ψ ψ')
    (propRule1 (prop_iff_to_imp_right φ φ') h₁) (propRule1 (prop_iff_to_imp_left ψ ψ') h₃)
  have h₆ := propRule2 (prop_imp_mono_imp ψ ψ' φ φ')
    (propRule1 (prop_iff_to_imp_right ψ ψ') h₃) (propRule1 (prop_iff_to_imp_left φ φ') h₁)
  rw [Pattern.iff_def φ ψ, Pattern.iff_def φ' ψ']
  exact propRule2
    (prop_psi_to_vp_chi_to_gamma_vp_si_chi_to_psi_si_gamma (.imp φ ψ) (.imp φ' ψ') (.imp ψ φ)
      (.imp ψ' φ'))
    h₅ h₆

/-- `appML-theorems-derived-rules.tex:1024-1026`:
`Γ ⊢ φ ↔ φ'` and `Γ ⊢ ψ ↔ ψ'` imply `Γ ⊢ (φ ↔ ψ) → (φ' ↔ ψ')`. -/
theorem gc_gamma_vpdndvpp_and_gamma_psidndpsip_implies_gamma_vpdndpsitovppdndpsip
    {Γ : Set (Pattern Sym V)} {φ φ' ψ ψ' : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (φ.iff φ')) (h₂ : gcCalculus.Provable Γ (ψ.iff ψ')) :
    gcCalculus.Provable Γ (.imp (φ.iff ψ) (φ'.iff ψ')) :=
  liftRule2 propGc_weaker_gc (prop_sim_pairs_iff_imp φ φ' ψ ψ') h₁ h₂

/-- Propositional derivation for `\label{sim-pairs-to-left-1}`
(`appML-theorems-derived-rules.tex:1027-1029`). -/
theorem prop_sim_pairs_to_left_1 (φ φ' ψ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff φ', .imp φ ψ} (.imp φ' ψ) :=
  propGc_syllogism
    (propRule1 (prop_iff_to_imp_right φ φ') (hyp_pair_left (φ.iff φ') (.imp φ ψ)))
    (hyp_pair_right (φ.iff φ') (.imp φ ψ))

/-- `appML-theorems-derived-rules.tex:1027-1029`:
`Γ ⊢ φ ↔ φ'` and `Γ ⊢ φ → ψ` imply `Γ ⊢ φ' → ψ`. -/
theorem gc_sim_pairs_to_left_1 {Γ : Set (Pattern Sym V)} {φ φ' ψ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (φ.iff φ')) (h₂ : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp φ' ψ) :=
  liftRule2 propGc_weaker_gc (prop_sim_pairs_to_left_1 φ φ' ψ) h₁ h₂

/-- Propositional derivation for `\label{sim-pairs-to-right-1}`
(`appML-theorems-derived-rules.tex:1030-1032`). -/
theorem prop_sim_pairs_to_right_1 (φ ψ ψ' : Pattern Sym V) :
    propGcCalculus.Provable {ψ.iff ψ', .imp φ ψ} (.imp φ ψ') :=
  propGc_syllogism
    (hyp_pair_right (ψ.iff ψ') (.imp φ ψ))
    (propRule1 (prop_iff_to_imp_left ψ ψ') (hyp_pair_left (ψ.iff ψ') (.imp φ ψ)))

/-- `appML-theorems-derived-rules.tex:1030-1032`:
`Γ ⊢ ψ ↔ ψ'` and `Γ ⊢ φ → ψ` imply `Γ ⊢ φ → ψ'`. -/
theorem gc_sim_pairs_to_right_1 {Γ : Set (Pattern Sym V)} {φ ψ ψ' : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (ψ.iff ψ')) (h₂ : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp φ ψ') :=
  liftRule2 propGc_weaker_gc (prop_sim_pairs_to_right_1 φ ψ ψ') h₁ h₂

/-- Propositional derivation for `\label{sim-pairs-to-left-right-1}`
(`appML-theorems-derived-rules.tex:1033-1035`). -/
theorem prop_sim_pairs_to_left_right_1 (φ φ' ψ ψ' : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff φ', ψ.iff ψ', .imp φ ψ} (.imp φ' ψ') := by
  have h₆ := propRule2 (prop_sim_pairs_to_left_1 φ φ' ψ)
    (hyp_triple_1 (φ.iff φ') (ψ.iff ψ') (.imp φ ψ))
    (hyp_triple_3 (φ.iff φ') (ψ.iff ψ') (.imp φ ψ))
  exact propRule2 (prop_sim_pairs_to_right_1 φ' ψ ψ')
    (hyp_triple_2 (φ.iff φ') (ψ.iff ψ') (.imp φ ψ)) h₆

/-- `appML-theorems-derived-rules.tex:1033-1035`:
`Γ ⊢ φ ↔ φ'`, `Γ ⊢ ψ ↔ ψ'`, and `Γ ⊢ φ → ψ` imply `Γ ⊢ φ' → ψ'`. -/
theorem gc_sim_pairs_to_left_right_1 {Γ : Set (Pattern Sym V)} {φ φ' ψ ψ' : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (φ.iff φ')) (h₂ : gcCalculus.Provable Γ (ψ.iff ψ'))
    (h₃ : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp φ' ψ') :=
  liftRule3 propGc_weaker_gc (prop_sim_pairs_to_left_right_1 φ φ' ψ ψ') h₁ h₂ h₃

/-! ### Lemma 12 (`appML-theorems-derived-rules.tex:1141-1157`) -/

/-- Propositional `∅`-theorem for `\label{sim-refl}`
(`appML-theorems-derived-rules.tex:1143`). -/
theorem prop_sim_refl (φ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (φ.iff φ) :=
  propRule2 (prop_imp_and_imp_to_iff φ φ) (prop_vp_to_vp φ) (prop_vp_to_vp φ)

/-- `appML-theorems-derived-rules.tex:1143`: `⊢ φ ↔ φ`. -/
theorem gc_sim_refl (φ : Pattern Sym V) :
    gcCalculus.Provable ∅ (φ.iff φ) :=
  liftThm propGc_weaker_gc (prop_sim_refl φ)

/-- Propositional `∅`-theorem for `\label{si-comm}`
(`appML-theorems-derived-rules.tex:1144`). -/
theorem prop_si_comm (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ ((φ.and ψ).iff (ψ.and φ)) :=
  propRule2 (prop_imp_and_imp_to_iff (.and φ ψ) (.and ψ φ))
    (propGc_ax (.permutation_and φ ψ)) (propGc_ax (.permutation_and ψ φ))

/-- `appML-theorems-derived-rules.tex:1144`: `⊢ φ ∧ ψ ↔ ψ ∧ φ`. -/
theorem gc_si_comm (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ ((φ.and ψ).iff (ψ.and φ)) :=
  liftThm propGc_weaker_gc (prop_si_comm φ ψ)

/-- Propositional `∅`-theorem for `\label{sau-comm}`
(`appML-theorems-derived-rules.tex:1145`). -/
theorem prop_sau_comm (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ ((φ.or ψ).iff (ψ.or φ)) :=
  propRule2 (prop_imp_and_imp_to_iff (.or φ ψ) (.or ψ φ))
    (propGc_ax (.permutation_or φ ψ)) (propGc_ax (.permutation_or ψ φ))

/-- `appML-theorems-derived-rules.tex:1145`: `⊢ φ ∨ ψ ↔ ψ ∨ φ`. -/
theorem gc_sau_comm (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ ((φ.or ψ).iff (ψ.or φ)) :=
  liftThm propGc_weaker_gc (prop_sau_comm φ ψ)

/-- Propositional `∅`-theorem for `\label{negnegvp-dnd-vp}`
(`appML-theorems-derived-rules.tex:1146`). -/
theorem prop_negnegvp_dnd_vp (φ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (Pattern.iff (.neg (.neg φ)) φ) :=
  propRule2 (prop_imp_and_imp_to_iff (.neg (.neg φ)) φ) (prop_negnegvp_vp φ) (prop_dni φ)

/-- `appML-theorems-derived-rules.tex:1146`: `⊢ ¬¬φ ↔ φ`. -/
theorem gc_negnegvp_dnd_vp (φ : Pattern Sym V) :
    gcCalculus.Provable ∅ (Pattern.iff (.neg (.neg φ)) φ) :=
  liftThm propGc_weaker_gc (prop_negnegvp_dnd_vp φ)

/-- Propositional `∅`-theorem for `\label{vpsaupsi-negvptopsi}`
(`appML-theorems-derived-rules.tex:1147`). -/
theorem prop_vpsaupsi_negvptopsi (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ ((φ.or ψ).iff (.imp (.neg φ) ψ)) :=
  propRule2 (prop_imp_and_imp_to_iff (.or φ ψ) (.imp (.neg φ) ψ))
    (prop_axiom_or_1 φ ψ) (prop_axiom_or_2 φ ψ)

/-- `appML-theorems-derived-rules.tex:1147`:
`⊢ φ ∨ ψ ↔ (¬φ → ψ)`. -/
theorem gc_vpsaupsi_negvptopsi (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ ((φ.or ψ).iff (.imp (.neg φ) ψ)) :=
  liftThm propGc_weaker_gc (prop_vpsaupsi_negvptopsi φ ψ)

/-- Propositional `∅`-theorem for `\label{def-imp-or}`
(`appML-theorems-derived-rules.tex:1148`). -/
theorem prop_def_imp_or (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ ((φ.imp ψ).iff (.or (.neg φ) ψ)) :=
  propRule2 (prop_imp_and_imp_to_iff (.imp φ ψ) (.or (.neg φ) ψ))
    (prop_disj_impl_1 φ ψ) (prop_disj_impl_2 φ ψ)

/-- `appML-theorems-derived-rules.tex:1148`:
`⊢ (φ → ψ) ↔ ¬φ ∨ ψ`. -/
theorem gc_def_imp_or (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ ((φ.imp ψ).iff (.or (.neg φ) ψ)) :=
  liftThm propGc_weaker_gc (prop_def_imp_or φ ψ)

/-- Propositional `∅`-theorem for `\label{vpsipsi-demorgan}`
(`appML-theorems-derived-rules.tex:1149`). -/
theorem prop_vpsipsi_demorgan (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ ((φ.and ψ).iff (.neg (.or (.neg φ) (.neg ψ)))) :=
  propRule2 (prop_imp_and_imp_to_iff (.and φ ψ) (.neg (.or (.neg φ) (.neg ψ))))
    (prop_axiom_and_1 φ ψ) (prop_axiom_and_2 φ ψ)

/-- `appML-theorems-derived-rules.tex:1149`:
`⊢ φ ∧ ψ ↔ ¬(¬φ ∨ ¬ψ)`. -/
theorem gc_vpsipsi_demorgan (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ ((φ.and ψ).iff (.neg (.or (.neg φ) (.neg ψ)))) :=
  liftThm propGc_weaker_gc (prop_vpsipsi_demorgan φ ψ)

/-- Propositional `∅`-theorem for `\label{de-morgan-or-dnd}`
(`appML-theorems-derived-rules.tex:1150`). -/
theorem prop_de_morgan_or_dnd (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (Pattern.iff (.or (.neg φ) (.neg ψ)) (.neg (.and φ ψ))) :=
  propRule2 (prop_imp_and_imp_to_iff (.or (.neg φ) (.neg ψ)) (.neg (.and φ ψ)))
    (prop_de_morgan_or_1 φ ψ) (prop_de_morgan_and_2 φ ψ)

/-- `appML-theorems-derived-rules.tex:1150`:
`⊢ ¬φ ∨ ¬ψ ↔ ¬(φ ∧ ψ)`. -/
theorem gc_de_morgan_or_dnd (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (Pattern.iff (.or (.neg φ) (.neg ψ)) (.neg (.and φ ψ))) :=
  liftThm propGc_weaker_gc (prop_de_morgan_or_dnd φ ψ)

/-- Propositional `∅`-theorem for `\label{de-morgan-and-dnd}`
(`appML-theorems-derived-rules.tex:1151`). -/
theorem prop_de_morgan_and_dnd (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (Pattern.iff (.and (.neg φ) (.neg ψ)) (.neg (.or φ ψ))) :=
  propRule2 (prop_imp_and_imp_to_iff (.and (.neg φ) (.neg ψ)) (.neg (.or φ ψ)))
    (prop_de_morgan_and_1 φ ψ) (prop_de_morgan_or_2 φ ψ)

/-- `appML-theorems-derived-rules.tex:1151`:
`⊢ ¬φ ∧ ¬ψ ↔ ¬(φ ∨ ψ)`. -/
theorem gc_de_morgan_and_dnd (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (Pattern.iff (.and (.neg φ) (.neg ψ)) (.neg (.or φ ψ))) :=
  liftThm propGc_weaker_gc (prop_de_morgan_and_dnd φ ψ)

/-- Propositional `∅`-theorem for `\label{si-assoc}`
(`appML-theorems-derived-rules.tex:1152`). -/
theorem prop_si_assoc (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ ((φ.and (ψ.and χ)).iff ((φ.and ψ).and χ)) :=
  propRule2 (prop_imp_and_imp_to_iff (.and φ (.and ψ χ)) (.and (.and φ ψ) χ))
    (prop_si_associativity_2 φ ψ χ) (prop_si_associativity_1 φ ψ χ)

/-- `appML-theorems-derived-rules.tex:1152`:
`⊢ φ ∧ (ψ ∧ χ) ↔ (φ ∧ ψ) ∧ χ`. -/
theorem gc_si_assoc (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ ((φ.and (ψ.and χ)).iff ((φ.and ψ).and χ)) :=
  liftThm propGc_weaker_gc (prop_si_assoc φ ψ χ)

/-- Propositional `∅`-theorem for `\label{sau-assoc}`
(`appML-theorems-derived-rules.tex:1153`). -/
theorem prop_sau_assoc (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ ((φ.or (ψ.or χ)).iff ((φ.or ψ).or χ)) :=
  propRule2 (prop_imp_and_imp_to_iff (.or φ (.or ψ χ)) (.or (.or φ ψ) χ))
    (prop_sau_associativity_2 φ ψ χ) (prop_sau_associativity_1 φ ψ χ)

/-- `appML-theorems-derived-rules.tex:1153`:
`⊢ φ ∨ (ψ ∨ χ) ↔ (φ ∨ ψ) ∨ χ`. -/
theorem gc_sau_assoc (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ ((φ.or (ψ.or χ)).iff ((φ.or ψ).or χ)) :=
  liftThm propGc_weaker_gc (prop_sau_assoc φ ψ χ)

/-- Propositional `∅`-theorem for `\label{distrib-si-sau}`
(`appML-theorems-derived-rules.tex:1154`). -/
theorem prop_distrib_si_sau (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ ((φ.and (ψ.or χ)).iff ((φ.and ψ).or (φ.and χ))) :=
  propRule2 (prop_imp_and_imp_to_iff (.and φ (.or ψ χ)) (.or (.and φ ψ) (.and φ χ)))
    (prop_distrib_si_sau_2 φ ψ χ) (prop_distrib_si_sau_1 φ ψ χ)

/-- `appML-theorems-derived-rules.tex:1154`:
`⊢ φ ∧ (ψ ∨ χ) ↔ (φ ∧ ψ) ∨ (φ ∧ χ)`. -/
theorem gc_distrib_si_sau (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ ((φ.and (ψ.or χ)).iff ((φ.and ψ).or (φ.and χ))) :=
  liftThm propGc_weaker_gc (prop_distrib_si_sau φ ψ χ)

/-- Propositional `∅`-theorem for `\label{distrib-sau-si}`
(`appML-theorems-derived-rules.tex:1155`). -/
theorem prop_distrib_sau_si (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ ((φ.or (ψ.and χ)).iff ((φ.or ψ).and (φ.or χ))) :=
  propRule2 (prop_imp_and_imp_to_iff (.or φ (.and ψ χ)) (.and (.or φ ψ) (.or φ χ)))
    (prop_distrib_sau_si_1 φ ψ χ) (prop_distrib_sau_si_2 φ ψ χ)

/-- `appML-theorems-derived-rules.tex:1155`:
`⊢ φ ∨ (ψ ∧ χ) ↔ (φ ∨ ψ) ∧ (φ ∨ χ)`. -/
theorem gc_distrib_sau_si (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ ((φ.or (ψ.and χ)).iff ((φ.or ψ).and (φ.or χ))) :=
  liftThm propGc_weaker_gc (prop_distrib_sau_si φ ψ χ)

/-! ### Lemma 13 (`appML-theorems-derived-rules.tex:1187-1192`) -/

/-- Propositional `∅`-theorem for `\label{sau-idemp}`
(`appML-theorems-derived-rules.tex:1189`). -/
theorem prop_sau_idemp (φ : Pattern Sym V) :
    propGcCalculus.Provable ∅ ((φ.or φ).iff φ) :=
  propRule2 (prop_imp_and_imp_to_iff (.or φ φ) φ)
    (propGc_ax (.contraction_or φ)) (propGc_ax (.weakening_or φ φ))

/-- `appML-theorems-derived-rules.tex:1189`: `⊢ φ ∨ φ ↔ φ`. -/
theorem gc_sau_idemp (φ : Pattern Sym V) :
    gcCalculus.Provable ∅ ((φ.or φ).iff φ) :=
  liftThm propGc_weaker_gc (prop_sau_idemp φ)

/-- Propositional `∅`-theorem for `\label{si-idemp}`
(`appML-theorems-derived-rules.tex:1190`). -/
theorem prop_si_idemp (φ : Pattern Sym V) :
    propGcCalculus.Provable ∅ ((φ.and φ).iff φ) :=
  propRule2 (prop_imp_and_imp_to_iff (.and φ φ) φ)
    (propGc_ax (.weakening_and φ φ)) (propGc_ax (.contraction_and φ))

/-- `appML-theorems-derived-rules.tex:1190`: `⊢ φ ∧ φ ↔ φ`. -/
theorem gc_si_idemp (φ : Pattern Sym V) :
    gcCalculus.Provable ∅ ((φ.and φ).iff φ) :=
  liftThm propGc_weaker_gc (prop_si_idemp φ)

/-! ### Lemma 14 (`appML-theorems-derived-rules.tex:1211-1215`) -/

/-- Propositional `∅`-theorem for `\label{dnd-tranz}`
(`appML-theorems-derived-rules.tex:1213`). -/
theorem prop_dnd_tranz (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.and (φ.iff χ) (ψ.iff χ)) (φ.iff ψ)) := by
  let α : Pattern Sym V := .and (φ.iff χ) (ψ.iff χ)
  have h₃ := propGc_syllogism (propGc_ax (.weakening_and (φ.iff χ) (ψ.iff χ))) (iff_imp_left φ χ)
  have h₆ := propGc_syllogism (prop_weak_si_2 (φ.iff χ) (ψ.iff χ)) (iff_imp_right ψ χ)
  have h₇ := propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp α (.imp φ χ) (.imp χ ψ)) h₃ h₆
  have h₁₀ := propGc_syllogism h₇ (propGc_importation (prop_vp_psi_chi_tranzitivity_ra φ χ ψ))
  have h₃' := propGc_syllogism (prop_weak_si_2 (φ.iff χ) (ψ.iff χ)) (iff_imp_left ψ χ)
  have h₆' := propGc_syllogism (propGc_ax (.weakening_and (φ.iff χ) (ψ.iff χ))) (iff_imp_right φ χ)
  have h₇' := propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp α (.imp ψ χ) (.imp χ φ)) h₃' h₆'
  have h₁₁ := propGc_syllogism h₇' (propGc_importation (prop_vp_psi_chi_tranzitivity_ra ψ χ φ))
  rw [Pattern.iff_def φ ψ]
  exact propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp α (.imp φ ψ) (.imp ψ φ)) h₁₀ h₁₁

/-- `appML-theorems-derived-rules.tex:1213`:
`⊢ (φ ↔ χ) ∧ (ψ ↔ χ) → (φ ↔ ψ)`. -/
theorem gc_dnd_tranz (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (.and (φ.iff χ) (ψ.iff χ)) (φ.iff ψ)) :=
  liftThm propGc_weaker_gc (prop_dnd_tranz φ ψ χ)

/-! ### Lemma 15 (`appML-theorems-derived-rules.tex:1236-1241`) -/

/-- Propositional derivation for `\label{sim-trans-2}`
(`appML-theorems-derived-rules.tex:1238-1239`). -/
theorem prop_sim_trans_2 (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff χ, ψ.iff χ} (φ.iff ψ) := by
  have h₃ := propRule2 (prop_gamma_vp_psi_vp_si_psi_mp (φ.iff χ) (ψ.iff χ))
    (hyp_pair_left (φ.iff χ) (ψ.iff χ)) (hyp_pair_right (φ.iff χ) (ψ.iff χ))
  exact propGc_mp h₃ (propThm (prop_dnd_tranz φ ψ χ))

/-- `appML-theorems-derived-rules.tex:1238-1239`:
`Γ ⊢ φ ↔ χ` and `Γ ⊢ ψ ↔ χ` imply `Γ ⊢ φ ↔ ψ`. -/
theorem gc_sim_trans_2 {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (φ.iff χ)) (h₂ : gcCalculus.Provable Γ (ψ.iff χ)) :
    gcCalculus.Provable Γ (φ.iff ψ) :=
  liftRule2 propGc_weaker_gc (prop_sim_trans_2 φ ψ χ) h₁ h₂

/-! ### Lemma 16 (`appML-theorems-derived-rules.tex:1254-1263`) -/

/-- Propositional derivation for
`\label{vp-to-psi-dnd-chi-vp-dnd-chi-to-gamma-implies-vp-to-psi-dnd-gamma}`
(`appML-theorems-derived-rules.tex:1256-1258`). -/
theorem prop_imp_iff_trans (φ ψ χ γ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ (ψ.iff χ), .imp φ (χ.iff γ)} (.imp φ (ψ.iff γ)) := by
  have h₁ := hyp_pair_left (.imp φ (ψ.iff χ)) (.imp φ (χ.iff γ))
  have h₆ := hyp_pair_right (.imp φ (ψ.iff χ)) (.imp φ (χ.iff γ))
  have h₄ := propGc_syllogism h₁ (propThm (iff_imp_left ψ χ))
  have h₅ := propGc_syllogism h₁ (propThm (iff_imp_right ψ χ))
  have h₉ := propGc_syllogism h₆ (propThm (iff_imp_left χ γ))
  have h₁₀ := propGc_syllogism h₆ (propThm (iff_imp_right χ γ))
  have h₁₁ := propRule2
    (prop_vp_to_psi_to_chi_vp_to_chi_to_gamma_implies_vp_to_psi_to_gamma φ ψ χ γ) h₄ h₉
  have h₁₂ := propRule2
    (prop_vp_to_psi_to_chi_vp_to_chi_to_gamma_implies_vp_to_psi_to_gamma φ γ χ ψ) h₁₀ h₅
  rw [Pattern.iff_def ψ γ]
  exact propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp φ (.imp ψ γ) (.imp γ ψ)) h₁₁ h₁₂

/-- `appML-theorems-derived-rules.tex:1256-1258`:
`Γ ⊢ φ → (ψ ↔ χ)` and `Γ ⊢ φ → (χ ↔ γ)` imply `Γ ⊢ φ → (ψ ↔ γ)`. -/
theorem gc_vp_to_psi_dnd_chi_vp_dnd_chi_to_gamma_implies_vp_to_psi_dnd_gamma
    {Γ : Set (Pattern Sym V)} {φ ψ χ γ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (.imp φ (ψ.iff χ)))
    (h₂ : gcCalculus.Provable Γ (.imp φ (χ.iff γ))) :
    gcCalculus.Provable Γ (.imp φ (ψ.iff γ)) :=
  liftRule2 propGc_weaker_gc (prop_imp_iff_trans φ ψ χ γ) h₁ h₂

/-- Propositional derivation for
`\label{vp-to-psi-dnd-chi-and-chi-dnd-gamma-implies-vp-to-psi-dnd-gamma}`
(`appML-theorems-derived-rules.tex:1259-1261`). -/
theorem prop_imp_iff_trans_right (φ ψ χ γ : Pattern Sym V) :
    propGcCalculus.Provable {.imp φ (ψ.iff χ), χ.iff γ} (.imp φ (ψ.iff γ)) := by
  have h₁ := hyp_pair_left (.imp φ (ψ.iff χ)) (χ.iff γ)
  have h₃ := propRule1 (prop_vp_implies_psi_to_vp (χ.iff γ) φ)
    (hyp_pair_right (.imp φ (ψ.iff χ)) (χ.iff γ))
  exact propRule2 (prop_imp_iff_trans φ ψ χ γ) h₁ h₃

/-- `appML-theorems-derived-rules.tex:1259-1261`:
`Γ ⊢ φ → (ψ ↔ χ)` and `Γ ⊢ χ ↔ γ` imply `Γ ⊢ φ → (ψ ↔ γ)`. -/
theorem gc_vp_to_psi_dnd_chi_and_chi_dnd_gamma_implies_vp_to_psi_dnd_gamma
    {Γ : Set (Pattern Sym V)} {φ ψ χ γ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (.imp φ (ψ.iff χ)))
    (h₂ : gcCalculus.Provable Γ (χ.iff γ)) :
    gcCalculus.Provable Γ (.imp φ (ψ.iff γ)) :=
  liftRule2 propGc_weaker_gc (prop_imp_iff_trans_right φ ψ χ γ) h₁ h₂

/-! ### Lemma 17 (`appML-theorems-derived-rules.tex:1296-1306`) -/

/-- Propositional `∅`-theorem for `\label{vpdndpsi-neg}`
(`appML-theorems-derived-rules.tex:1298`). -/
theorem prop_vpdndpsi_neg (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (φ.iff ψ) (Pattern.iff (.neg φ) (.neg ψ))) := by
  have h₃ := propGc_syllogism (iff_imp_left φ ψ) (prop_contraposition φ ψ)
  have h₆ := propGc_syllogism (iff_imp_right φ ψ) (prop_contraposition ψ φ)
  rw [Pattern.iff_def (.neg φ) (.neg ψ)]
  exact propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (φ.iff ψ)
      (.imp (.neg φ) (.neg ψ)) (.imp (.neg ψ) (.neg φ)))
    h₆ h₃

/-- `appML-theorems-derived-rules.tex:1298`:
`⊢ (φ ↔ ψ) → (¬φ ↔ ¬ψ)`. -/
theorem gc_vpdndpsi_neg (φ ψ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (φ.iff ψ) (Pattern.iff (.neg φ) (.neg ψ))) :=
  liftThm propGc_weaker_gc (prop_vpdndpsi_neg φ ψ)

/-- Propositional `∅`-theorem for `\label{vpdndpsi-to-r}`
(`appML-theorems-derived-rules.tex:1299`). -/
theorem prop_vpdndpsi_to_r (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (φ.iff ψ) ((φ.imp χ).iff (ψ.imp χ))) := by
  have h₃ := propGc_syllogism (iff_imp_left φ ψ) (prop_vp_psi_chi_tranzitivity_ra φ ψ χ)
  have h₆ := propGc_syllogism (iff_imp_right φ ψ) (prop_vp_psi_chi_tranzitivity_ra ψ φ χ)
  rw [Pattern.iff_def (.imp φ χ) (.imp ψ χ)]
  exact propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (φ.iff ψ)
      (.imp (.imp φ χ) (.imp ψ χ)) (.imp (.imp ψ χ) (.imp φ χ)))
    h₆ h₃

/-- `appML-theorems-derived-rules.tex:1299`:
`⊢ (φ ↔ ψ) → ((φ → χ) ↔ (ψ → χ))`. -/
theorem gc_vpdndpsi_to_r (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (φ.iff ψ) ((φ.imp χ).iff (ψ.imp χ))) :=
  liftThm propGc_weaker_gc (prop_vpdndpsi_to_r φ ψ χ)

/-- Propositional `∅`-theorem for `\label{vpdndpsi-to-l}`
(`appML-theorems-derived-rules.tex:1300`). -/
theorem prop_vpdndpsi_to_l (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (φ.iff ψ) ((χ.imp φ).iff (χ.imp ψ))) := by
  have h₃ := propGc_syllogism (iff_imp_left φ ψ) (prop_vp_to_psi_tto_chi_to_vp_chi_to_psi φ ψ χ)
  have h₆ := propGc_syllogism (iff_imp_right φ ψ) (prop_vp_to_psi_tto_chi_to_vp_chi_to_psi ψ φ χ)
  rw [Pattern.iff_def (.imp χ φ) (.imp χ ψ)]
  exact propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (φ.iff ψ)
      (.imp (.imp χ φ) (.imp χ ψ)) (.imp (.imp χ ψ) (.imp χ φ)))
    h₃ h₆

/-- `appML-theorems-derived-rules.tex:1300`:
`⊢ (φ ↔ ψ) → ((χ → φ) ↔ (χ → ψ))`. -/
theorem gc_vpdndpsi_to_l (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (φ.iff ψ) ((χ.imp φ).iff (χ.imp ψ))) :=
  liftThm propGc_weaker_gc (prop_vpdndpsi_to_l φ ψ χ)

/-- Propositional `∅`-theorem for `\label{vpdndpsi-sau-r}`
(`appML-theorems-derived-rules.tex:1301`). -/
theorem prop_vpdndpsi_sau_r (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (φ.iff ψ) ((φ.or χ).iff (ψ.or χ))) := by
  have h₃ := propGc_syllogism (prop_vpdndpsi_neg φ ψ) (prop_vpdndpsi_to_r (.neg φ) (.neg ψ) χ)
  have h₄ := propRule1 (prop_sim_symm (.or φ χ) (.imp (.neg φ) χ)) (prop_vpsaupsi_negvptopsi φ χ)
  have h₅ := propRule1 (prop_sim_symm (.or ψ χ) (.imp (.neg ψ) χ)) (prop_vpsaupsi_negvptopsi ψ χ)
  have h₆ := propRule2
    (prop_sim_pairs_iff_imp (.imp (.neg φ) χ) (.or φ χ) (.imp (.neg ψ) χ) (.or ψ χ)) h₄ h₅
  exact propGc_syllogism h₃ h₆

/-- `appML-theorems-derived-rules.tex:1301`:
`⊢ (φ ↔ ψ) → (φ ∨ χ ↔ ψ ∨ χ)`. -/
theorem gc_vpdndpsi_sau_r (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (φ.iff ψ) ((φ.or χ).iff (ψ.or χ))) :=
  liftThm propGc_weaker_gc (prop_vpdndpsi_sau_r φ ψ χ)

/-- Propositional `∅`-theorem for `\label{vpdndpsi-sau-l}`
(`appML-theorems-derived-rules.tex:1302`). -/
theorem prop_vpdndpsi_sau_l (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (φ.iff ψ) ((χ.or φ).iff (χ.or ψ))) := by
  have h₁ := prop_vpdndpsi_to_l φ ψ (.neg χ)
  have h₂ := propRule1 (prop_sim_symm (.or χ φ) (.imp (.neg χ) φ)) (prop_vpsaupsi_negvptopsi χ φ)
  have h₃ := propRule1 (prop_sim_symm (.or χ ψ) (.imp (.neg χ) ψ)) (prop_vpsaupsi_negvptopsi χ ψ)
  have h₄ := propRule2
    (prop_sim_pairs_iff_imp (.imp (.neg χ) φ) (.or χ φ) (.imp (.neg χ) ψ) (.or χ ψ)) h₂ h₃
  exact propGc_syllogism h₁ h₄

/-- `appML-theorems-derived-rules.tex:1302`:
`⊢ (φ ↔ ψ) → (χ ∨ φ ↔ χ ∨ ψ)`. -/
theorem gc_vpdndpsi_sau_l (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (φ.iff ψ) ((χ.or φ).iff (χ.or ψ))) :=
  liftThm propGc_weaker_gc (prop_vpdndpsi_sau_l φ ψ χ)

/-- Propositional `∅`-theorem for `\label{vpdndpsi-si-r}`
(`appML-theorems-derived-rules.tex:1303`). -/
theorem prop_vpdndpsi_si_r (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (φ.iff ψ) ((φ.and χ).iff (ψ.and χ))) := by
  have h₃ := propGc_syllogism (prop_vpdndpsi_neg φ ψ)
    (prop_vpdndpsi_sau_r (.neg φ) (.neg ψ) (.neg χ))
  have h₅ := propGc_syllogism h₃ (prop_vpdndpsi_neg (.or (.neg φ) (.neg χ)) (.or (.neg ψ) (.neg χ)))
  have h₆ := propRule1 (prop_sim_symm (.and φ χ) (.neg (.or (.neg φ) (.neg χ))))
    (prop_vpsipsi_demorgan φ χ)
  have h₇ := propRule1 (prop_sim_symm (.and ψ χ) (.neg (.or (.neg ψ) (.neg χ))))
    (prop_vpsipsi_demorgan ψ χ)
  have h₈ := propRule2
    (prop_sim_pairs_iff_imp (.neg (.or (.neg φ) (.neg χ))) (.and φ χ)
      (.neg (.or (.neg ψ) (.neg χ))) (.and ψ χ))
    h₆ h₇
  exact propGc_syllogism h₅ h₈

/-- `appML-theorems-derived-rules.tex:1303`:
`⊢ (φ ↔ ψ) → (φ ∧ χ ↔ ψ ∧ χ)`. -/
theorem gc_vpdndpsi_si_r (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (φ.iff ψ) ((φ.and χ).iff (ψ.and χ))) :=
  liftThm propGc_weaker_gc (prop_vpdndpsi_si_r φ ψ χ)

/-- Propositional `∅`-theorem for `\label{vpdndpsi-si-l}`
(`appML-theorems-derived-rules.tex:1304`). -/
theorem prop_vpdndpsi_si_l (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (φ.iff ψ) ((χ.and φ).iff (χ.and ψ))) := by
  have h₃ := propGc_syllogism (prop_vpdndpsi_neg φ ψ)
    (prop_vpdndpsi_sau_l (.neg φ) (.neg ψ) (.neg χ))
  have h₅ := propGc_syllogism h₃ (prop_vpdndpsi_neg (.or (.neg χ) (.neg φ)) (.or (.neg χ) (.neg ψ)))
  have h₆ := propRule1 (prop_sim_symm (.and χ φ) (.neg (.or (.neg χ) (.neg φ))))
    (prop_vpsipsi_demorgan χ φ)
  have h₇ := propRule1 (prop_sim_symm (.and χ ψ) (.neg (.or (.neg χ) (.neg ψ))))
    (prop_vpsipsi_demorgan χ ψ)
  have h₈ := propRule2
    (prop_sim_pairs_iff_imp (.neg (.or (.neg χ) (.neg φ))) (.and χ φ)
      (.neg (.or (.neg χ) (.neg ψ))) (.and χ ψ))
    h₆ h₇
  exact propGc_syllogism h₅ h₈

/-- `appML-theorems-derived-rules.tex:1304`:
`⊢ (φ ↔ ψ) → (χ ∧ φ ↔ χ ∧ ψ)`. -/
theorem gc_vpdndpsi_si_l (φ ψ χ : Pattern Sym V) :
    gcCalculus.Provable ∅ (.imp (φ.iff ψ) ((χ.and φ).iff (χ.and ψ))) :=
  liftThm propGc_weaker_gc (prop_vpdndpsi_si_l φ ψ χ)

/-! ### Lemma 18 (`appML-theorems-derived-rules.tex:1416-1433`) -/

/-- Propositional derivation for `\label{Gamma-dnd-cong-neg}`
(`appML-theorems-derived-rules.tex:1418-1419`). -/
theorem prop_gamma_dnd_cong_neg (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff ψ} (Pattern.iff (.neg φ) (.neg ψ)) :=
  propGc_mp (hyp_single (φ.iff ψ)) (propThm (prop_vpdndpsi_neg φ ψ))

/-- `appML-theorems-derived-rules.tex:1418-1419`:
`Γ ⊢ φ ↔ ψ` implies `Γ ⊢ ¬φ ↔ ¬ψ`. -/
theorem gc_gamma_dnd_cong_neg {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (φ.iff ψ)) :
    gcCalculus.Provable Γ (Pattern.iff (.neg φ) (.neg ψ)) :=
  liftRule1 propGc_weaker_gc (prop_gamma_dnd_cong_neg φ ψ) h

/-- Propositional derivation for `\label{sim-pairs-to-left}`
(`appML-theorems-derived-rules.tex:1420-1421`). -/
theorem prop_sim_pairs_to_left (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff ψ} ((φ.imp χ).iff (ψ.imp χ)) :=
  propGc_mp (hyp_single (φ.iff ψ)) (propThm (prop_vpdndpsi_to_r φ ψ χ))

/-- `appML-theorems-derived-rules.tex:1420-1421`:
`Γ ⊢ φ ↔ ψ` implies `Γ ⊢ (φ → χ) ↔ (ψ → χ)`. -/
theorem gc_sim_pairs_to_left {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (φ.iff ψ)) :
    gcCalculus.Provable Γ ((φ.imp χ).iff (ψ.imp χ)) :=
  liftRule1 propGc_weaker_gc (prop_sim_pairs_to_left φ ψ χ) h

/-- Propositional derivation for `\label{sim-pairs-to-right}`
(`appML-theorems-derived-rules.tex:1422-1423`). -/
theorem prop_sim_pairs_to_right (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff ψ} ((χ.imp φ).iff (χ.imp ψ)) :=
  propGc_mp (hyp_single (φ.iff ψ)) (propThm (prop_vpdndpsi_to_l φ ψ χ))

/-- `appML-theorems-derived-rules.tex:1422-1423`:
`Γ ⊢ φ ↔ ψ` implies `Γ ⊢ (χ → φ) ↔ (χ → ψ)`. -/
theorem gc_sim_pairs_to_right {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (φ.iff ψ)) :
    gcCalculus.Provable Γ ((χ.imp φ).iff (χ.imp ψ)) :=
  liftRule1 propGc_weaker_gc (prop_sim_pairs_to_right φ ψ χ) h

/-- Propositional derivation for `\label{sim-pairs-or-left}`
(`appML-theorems-derived-rules.tex:1424-1425`). -/
theorem prop_sim_pairs_or_left (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff ψ} ((φ.or χ).iff (ψ.or χ)) :=
  propGc_mp (hyp_single (φ.iff ψ)) (propThm (prop_vpdndpsi_sau_r φ ψ χ))

/-- `appML-theorems-derived-rules.tex:1424-1425`:
`Γ ⊢ φ ↔ ψ` implies `Γ ⊢ φ ∨ χ ↔ ψ ∨ χ`. -/
theorem gc_sim_pairs_or_left {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (φ.iff ψ)) :
    gcCalculus.Provable Γ ((φ.or χ).iff (ψ.or χ)) :=
  liftRule1 propGc_weaker_gc (prop_sim_pairs_or_left φ ψ χ) h

/-- Propositional derivation for `\label{sim-pairs-or-right}`
(`appML-theorems-derived-rules.tex:1426-1427`). -/
theorem prop_sim_pairs_or_right (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff ψ} ((χ.or φ).iff (χ.or ψ)) :=
  propGc_mp (hyp_single (φ.iff ψ)) (propThm (prop_vpdndpsi_sau_l φ ψ χ))

/-- `appML-theorems-derived-rules.tex:1426-1427`:
`Γ ⊢ φ ↔ ψ` implies `Γ ⊢ χ ∨ φ ↔ χ ∨ ψ`. -/
theorem gc_sim_pairs_or_right {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (φ.iff ψ)) :
    gcCalculus.Provable Γ ((χ.or φ).iff (χ.or ψ)) :=
  liftRule1 propGc_weaker_gc (prop_sim_pairs_or_right φ ψ χ) h

/-- Propositional derivation for `\label{sim-pairs-and-left}`
(`appML-theorems-derived-rules.tex:1428-1429`). -/
theorem prop_sim_pairs_and_left (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff ψ} ((φ.and χ).iff (ψ.and χ)) :=
  propGc_mp (hyp_single (φ.iff ψ)) (propThm (prop_vpdndpsi_si_r φ ψ χ))

/-- `appML-theorems-derived-rules.tex:1428-1429`:
`Γ ⊢ φ ↔ ψ` implies `Γ ⊢ φ ∧ χ ↔ ψ ∧ χ`. -/
theorem gc_sim_pairs_and_left {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (φ.iff ψ)) :
    gcCalculus.Provable Γ ((φ.and χ).iff (ψ.and χ)) :=
  liftRule1 propGc_weaker_gc (prop_sim_pairs_and_left φ ψ χ) h

/-- Propositional derivation for `\label{sim-pairs-and-right}`
(`appML-theorems-derived-rules.tex:1430-1431`). -/
theorem prop_sim_pairs_and_right (φ ψ χ : Pattern Sym V) :
    propGcCalculus.Provable {φ.iff ψ} ((χ.and φ).iff (χ.and ψ)) :=
  propGc_mp (hyp_single (φ.iff ψ)) (propThm (prop_vpdndpsi_si_l φ ψ χ))

/-- `appML-theorems-derived-rules.tex:1430-1431`:
`Γ ⊢ φ ↔ ψ` implies `Γ ⊢ χ ∧ φ ↔ χ ∧ ψ`. -/
theorem gc_sim_pairs_and_right {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (φ.iff ψ)) :
    gcCalculus.Provable Γ ((χ.and φ).iff (χ.and ψ)) :=
  liftRule1 propGc_weaker_gc (prop_sim_pairs_and_right φ ψ χ) h

end PropositionalNegIff

end Papers.arxiv_2506_13801
