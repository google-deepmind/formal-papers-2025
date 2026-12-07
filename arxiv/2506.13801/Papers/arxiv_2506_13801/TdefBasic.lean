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

public import Papers.arxiv_2506_13801.GcPropositionalNegIff

/-!
# Basic Theorems, Congruences, and Replacement in `𝒯_def` (`arXiv:2506.13801v3`, Section 2.1)

Formalizes Section 2.1 (*Theorems and derived rules in `𝒯_def` - I*) of Laurenţiu Leuştean and
Dafina Trufaş, *"Matching logic -- a new axiomatization"* (`arXiv:2506.13801v3`), over the new
proof system `𝒯_def` (`tdefCalculus`) for applicative matching logic with definedness, under
standard Lean axioms and without any `[Infinite V]` or `[DecidableEq V]` assumptions.

Every additional propositional theorem in Subsection 2.1.1 is first derived in `propGcCalculus`
(`prop_*`) so that downstream extensions (`tdefCalculusAvoiding`, `tdefSingletonCalculus`) can lift
them directly, and immediately specialized to `tdefCalculus defSym` (`tdef_*`). Note that the four
free-variable quantifier rules (`\label{chi-vppsi-chi-forallxvppsi-M-NFV}` through
`\label{chi-vppsi-chi-existsxvppsi-dnd-M-NFV}`, `theorems-derived-rules.tex:414-448`) invoke the
Section 2.2 Bounded Substitution Theorem and are therefore formalized in `TdefSubstitution.lean`.

## Main declarations

- `prop_psi_topsisivp_sau_psisinegvp` .. `prop_useful_mem_intro`,
  `tdef_psi_topsisivp_sau_psisinegvp` .. `tdef_useful_mem_intro`: Subsection 2.1.1 propositional
  connectives (`theorems-derived-rules.tex:7-124`).
- `tdef_vp_ra_psi_forall` .. `tdef_imp_exists_iff_of_notMem_vars`: Subsection 2.1.2 first-order
  theorems and derived rules (`theorems-derived-rules.tex:126-412`).
- `tdef_bot_dnd_ceilbot` .. `tdef_ceil_var_or`: Subsection 2.1.3 definedness (`⌈·⌉`) and totality
  (`⌊·⌋`) theorems and derived rules (`theorems-derived-rules-def.tex:1-217`).
- `tdef_iff_compat_app` .. `tdef_floordelta_iff_app_right`: Subsection 2.1.4 application congruence,
  `⊥`-propagation, and `⌊δ⌋`-guarded framing rules (`theorems-derived-rules-app.tex:1-176`).
- `tdef_equal_imp_dnd` .. `tdef_xeqy_iff_app_right`: Subsection 2.1.3.1 defined equality (`=_def`)
  equivalence, connective congruence, and `x =_def y`-guarded framing rules
  (`theorems-derived-rules-equal.tex:1-103`).
- `tdef_cong_dnd`, `tdef_equiv_dnd`, `tdef_cong_and_equiv_dnd`, `tdef_cong_eqdef`,
  `tdef_equiv_eqdef`, `tdef_cong_and_equiv_eqdef`: Subsection 2.1.5 congruence and equivalence of
  provable `↔` and provable `=_def` (`congruence.tex:1-57`).
- `tdef_replacement_context_dnd`, `tdef_replacement_dnd`, `tdef_replacement_context_eqdef`,
  `tdef_replacement_eqdef`: Subsection 2.1.6 context and subpattern replacement theorems for `↔`
  and `=_def` (`thm-replacement.tex:1-43`).

## Source correspondence

- `theorems-derived-rules.tex:7-124` (`\label{psi-topsisivp-sau-psisinegvp}` ..
  `\label{useful-mem-intro}`): Subsection 2.1.1.
- `theorems-derived-rules.tex:126-412` (`\label{vp-ra-psi-forall-vp-ra-forall-psi-M}` ..
  `\label{chi-vppsi-chi-existsxvppsi-dnd-M}`): Subsection 2.1.2.
- `theorems-derived-rules-def.tex:1-217` (`\label{bot-dnd-ceilbot}` .. `\label{ceil-xsauvp}`):
  Subsection 2.1.3.
- `theorems-derived-rules-app.tex:1-176` (`\label{rule-iff-compat-in-app}` ..
  `\label{floordelta-imp-chivpndchipsi}`): Subsection 2.1.4.
- `theorems-derived-rules-equal.tex:1-103` (`\label{equal-imp-dnd}` ..
  `\label{xeqytovpdndpsi-imp-xeqy-chivpndchipsi}`): Subsection 2.1.3.1.
- `congruence.tex:1-57`: Subsection 2.1.5.
- `thm-replacement.tex:1-43` (`\label{replacement-thm-contexts-NEW-dnd}` ..
  `\label{replacement-thm-NEW-eqdef}`): Subsection 2.1.6.

## Formalization Notes

- At `theorems-derived-rules-equal.tex:53` and
  `theorems-derived-rules-equal.tex:57`, the displayed premises
  write `Γ ⊢ ψ =_def ψ` instead of `Γ ⊢ φ =_def ψ` (refuted on the literal statement in
  `Soundness.lean` by `errata2_eq_cong_or_right_counterexample` and
  `errata2_eq_cong_and_right_counterexample`; see `README.md#formalization-notes` Item 2). Both
  `tdef_eq_cong_or_right`
  and `tdef_eq_cong_and_right` formalize the intended premise `Γ ⊢ φ =_def ψ` matching the proof at
  `line 74` and the congruence application in `congruence.tex:43-44`.
-/

public section

universe u v

namespace Papers.arxiv_2506_13801

open MatchingLogic

section TdefBasic

variable {Sym : Type v} {V : Type u}

private theorem propRule1 {Γ : Set (Pattern Sym V)} {α β : Pattern Sym V}
    (hr : propGcCalculus.Provable {α} β) (hα : propGcCalculus.Provable Γ α) :
    propGcCalculus.Provable Γ β :=
  liftRule1 (.refl _) hr hα

private theorem propRule2 {Γ : Set (Pattern Sym V)} {α₁ α₂ β : Pattern Sym V}
    (hr : propGcCalculus.Provable {α₁, α₂} β) (h₁ : propGcCalculus.Provable Γ α₁)
    (h₂ : propGcCalculus.Provable Γ α₂) : propGcCalculus.Provable Γ β :=
  liftRule2 (.refl _) hr h₁ h₂

private theorem iff_imp_left (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (φ.iff ψ) (.imp φ ψ)) :=
  Pattern.iff_def φ ψ ▸ propGc_ax (.weakening_and (.imp φ ψ) (.imp ψ φ))

private theorem iff_imp_right (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (φ.iff ψ) (.imp ψ φ)) :=
  Pattern.iff_def φ ψ ▸ prop_weak_si_2 (.imp φ ψ) (.imp ψ φ)

private theorem tdef_of_prop {defSym : Sym} {Γ : Set (Pattern Sym V)} {β : Pattern Sym V}
    (h : propGcCalculus.Provable ∅ β) : (tdefCalculus defSym).Provable Γ β :=
  liftThm (propGc_weaker_tdef defSym) h

private theorem tdef_rule1 {defSym : Sym} {Γ : Set (Pattern Sym V)} {α β : Pattern Sym V}
    (hr : propGcCalculus.Provable {α} β) (hα : (tdefCalculus defSym).Provable Γ α) :
    (tdefCalculus defSym).Provable Γ β :=
  liftRule1 (propGc_weaker_tdef defSym) hr hα

private theorem tdef_rule2 {defSym : Sym} {Γ : Set (Pattern Sym V)} {α₁ α₂ β : Pattern Sym V}
    (hr : propGcCalculus.Provable {α₁, α₂} β) (h₁ : (tdefCalculus defSym).Provable Γ α₁)
    (h₂ : (tdefCalculus defSym).Provable Γ α₂) : (tdefCalculus defSym).Provable Γ β :=
  liftRule2 (propGc_weaker_tdef defSym) hr h₁ h₂

private theorem tdef_rule3 {defSym : Sym} {Γ : Set (Pattern Sym V)} {α₁ α₂ α₃ β : Pattern Sym V}
    (hr : propGcCalculus.Provable {α₁, α₂, α₃} β) (h₁ : (tdefCalculus defSym).Provable Γ α₁)
    (h₂ : (tdefCalculus defSym).Provable Γ α₂) (h₃ : (tdefCalculus defSym).Provable Γ α₃) :
    (tdefCalculus defSym).Provable Γ β :=
  liftRule3 (propGc_weaker_tdef defSym) hr h₁ h₂ h₃

private theorem tdef_iff_intro {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h₁ : (tdefCalculus defSym).Provable Γ (.imp φ ψ))
    (h₂ : (tdefCalculus defSym).Provable Γ (.imp ψ φ)) :
    (tdefCalculus defSym).Provable Γ (φ.iff ψ) :=
  tdef_rule2 (prop_imp_and_imp_to_iff φ ψ) h₁ h₂

private theorem tdef_iff_mp {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ (.imp φ ψ) :=
  tdef_rule1 (prop_iff_to_imp_left φ ψ) h

private theorem tdef_iff_mpr {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ (.imp ψ φ) :=
  tdef_rule1 (prop_iff_to_imp_right φ ψ) h

private theorem tdef_iff_symm {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ (ψ.iff φ) :=
  tdef_rule1 (prop_sim_symm φ ψ) h

private theorem tdef_iff_trans {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h₁ : (tdefCalculus defSym).Provable Γ (φ.iff ψ))
    (h₂ : (tdefCalculus defSym).Provable Γ (ψ.iff χ)) :
    (tdefCalculus defSym).Provable Γ (φ.iff χ) :=
  tdef_rule2 (prop_sim_trans φ ψ χ) h₁ h₂

private theorem tdef_contrapos {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ (.imp (.neg ψ) (.neg φ)) :=
  tdef_rule1 (prop_rec_ax3_rule φ ψ) h

/-! ### Subsection 2.1.1: Propositional Connectives (`theorems-derived-rules.tex:7-124`) -/

/-- Propositional `∅`-theorem for `\label{psi-topsisivp-sau-psisinegvp}`
(`theorems-derived-rules.tex:12`): `⊢ ψ → (ψ ∧ φ) ∨ (ψ ∧ ¬φ)`. -/
theorem prop_psi_topsisivp_sau_psisinegvp (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp ψ (.or (.and ψ φ) (.and ψ (.neg φ)))) := by
  have h₁ := prop_vp_to_vp ψ
  have h₃ := propRule1 (prop_vp_implies_psi_to_vp (.or φ (.neg φ)) ψ) (propGc_ax (Γ := ∅) (.lem φ))
  have h₄ := propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp ψ ψ (.or φ (.neg φ))) h₁ h₃
  exact propGc_syllogism h₄ (prop_distrib_si_sau_2 ψ φ (.neg φ))

/-- `theorems-derived-rules.tex:12`:
`Γ ⊢ ψ → (ψ ∧ φ) ∨ (ψ ∧ ¬φ)`. -/
theorem tdef_psi_topsisivp_sau_psisinegvp {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp ψ (.or (.and ψ φ) (.and ψ (.neg φ)))) :=
  liftThm (propGc_weaker_tdef defSym) (prop_psi_topsisivp_sau_psisinegvp φ ψ)

/-- Propositional `∅`-theorem for `\label{neg-psisinegvp-dnd-negpsisauvp}`
(`theorems-derived-rules.tex:32`): `⊢ ¬(ψ ∧ ¬φ) ↔ ¬ψ ∨ φ`. -/
theorem prop_neg_psisinegvp_dnd_negpsisauvp (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (Pattern.iff (.neg (.and ψ (.neg φ))) (.or (.neg ψ) φ)) := by
  have h₂ := propRule1 (prop_sim_symm (.or (.neg ψ) (.neg (.neg φ))) (.neg (.and ψ (.neg φ))))
    (prop_de_morgan_or_dnd ψ (.neg φ))
  have h₄ := propRule1 (prop_sim_pairs_or_right (.neg (.neg φ)) φ (.neg ψ))
    (prop_negnegvp_dnd_vp φ)
  exact propRule2
    (prop_sim_trans (.neg (.and ψ (.neg φ))) (.or (.neg ψ) (.neg (.neg φ))) (.or (.neg ψ) φ))
    h₂ h₄

/-- `theorems-derived-rules.tex:32`:
`Γ ⊢ ¬(ψ ∧ ¬φ) ↔ ¬ψ ∨ φ`. -/
theorem tdef_neg_psisinegvp_dnd_negpsisauvp {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (Pattern.iff (.neg (.and ψ (.neg φ))) (.or (.neg ψ) φ)) :=
  liftThm (propGc_weaker_tdef defSym) (prop_neg_psisinegvp_dnd_negpsisauvp φ ψ)

/-- Propositional `∅`-theorem for `\label{neg-negvpsaupsi-dnd-vpsinegpsi}`
(`theorems-derived-rules.tex:33`): `⊢ ¬(¬φ ∨ ψ) ↔ φ ∧ ¬ψ`. -/
theorem prop_neg_negvpsaupsi_dnd_vpsinegpsi (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (Pattern.iff (.neg (.or (.neg φ) ψ)) (.and φ (.neg ψ))) := by
  have h₁ := propRule1 (prop_sim_symm (.and (.neg (.neg φ)) (.neg ψ)) (.neg (.or (.neg φ) ψ)))
    (prop_de_morgan_and_dnd (.neg φ) ψ)
  have h₃ := propRule1 (prop_sim_pairs_and_left (.neg (.neg φ)) φ (.neg ψ))
    (prop_negnegvp_dnd_vp φ)
  exact propRule2
    (prop_sim_trans (.neg (.or (.neg φ) ψ)) (.and (.neg (.neg φ)) (.neg ψ)) (.and φ (.neg ψ)))
    h₁ h₃

/-- `theorems-derived-rules.tex:33`:
`Γ ⊢ ¬(¬φ ∨ ψ) ↔ φ ∧ ¬ψ`. -/
theorem tdef_neg_negvpsaupsi_dnd_vpsinegpsi {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (Pattern.iff (.neg (.or (.neg φ) ψ)) (.and φ (.neg ψ))) :=
  liftThm (propGc_weaker_tdef defSym) (prop_neg_negvpsaupsi_dnd_vpsinegpsi φ ψ)

/-- Propositional `∅`-theorem for `\label{neg-vptopsi-dnd-vpsinegpsi}`
(`theorems-derived-rules.tex:34`): `⊢ ¬(φ → ψ) ↔ φ ∧ ¬ψ`. -/
theorem prop_neg_vptopsi_dnd_vpsinegpsi (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (Pattern.iff (.neg (.imp φ ψ)) (.and φ (.neg ψ))) := by
  have h₂ := propRule1 (prop_gamma_dnd_cong_neg (.imp φ ψ) (.or (.neg φ) ψ))
    (prop_def_imp_or φ ψ)
  exact propRule2
    (prop_sim_trans (.neg (.imp φ ψ)) (.neg (.or (.neg φ) ψ)) (.and φ (.neg ψ)))
    h₂ (prop_neg_negvpsaupsi_dnd_vpsinegpsi φ ψ)

/-- `theorems-derived-rules.tex:34`:
`Γ ⊢ ¬(φ → ψ) ↔ φ ∧ ¬ψ`. -/
theorem tdef_neg_vptopsi_dnd_vpsinegpsi {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (Pattern.iff (.neg (.imp φ ψ)) (.and φ (.neg ψ))) :=
  liftThm (propGc_weaker_tdef defSym) (prop_neg_vptopsi_dnd_vpsinegpsi φ ψ)

/-- Propositional `∅`-theorem for `\label{neg-vptopsi-dnd-negpsisivp}`
(`theorems-derived-rules.tex:35`): `⊢ ¬(φ → ψ) ↔ ¬ψ ∧ φ`. -/
theorem prop_neg_vptopsi_dnd_negpsisivp (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (Pattern.iff (.neg (.imp φ ψ)) (.and (.neg ψ) φ)) :=
  propRule2 (prop_sim_trans (.neg (.imp φ ψ)) (.and φ (.neg ψ)) (.and (.neg ψ) φ))
    (prop_neg_vptopsi_dnd_vpsinegpsi φ ψ) (prop_si_comm φ (.neg ψ))

/-- `theorems-derived-rules.tex:35`:
`Γ ⊢ ¬(φ → ψ) ↔ ¬ψ ∧ φ`. -/
theorem tdef_neg_vptopsi_dnd_negpsisivp {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (Pattern.iff (.neg (.imp φ ψ)) (.and (.neg ψ) φ)) :=
  liftThm (propGc_weaker_tdef defSym) (prop_neg_vptopsi_dnd_negpsisivp φ ψ)

/-- Propositional `∅`-theorem for `\label{negvp-sau-negpsi--dnd--vp-to-negpsi}`
(`theorems-derived-rules.tex:36`): `⊢ ¬φ ∨ ¬ψ ↔ (ψ → ¬φ)`. -/
theorem prop_negvp_sau_negpsi_dnd_psi_to_negvp (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (Pattern.iff (.or (.neg φ) (.neg ψ)) (.imp ψ (.neg φ))) := by
  have h₃ := propRule2
    (prop_sim_trans (.imp ψ (.neg φ)) (.or (.neg ψ) (.neg φ)) (.or (.neg φ) (.neg ψ)))
    (prop_def_imp_or ψ (.neg φ)) (prop_sau_comm (.neg ψ) (.neg φ))
  exact propRule1 (prop_sim_symm (.imp ψ (.neg φ)) (.or (.neg φ) (.neg ψ))) h₃

/-- `theorems-derived-rules.tex:36`:
`Γ ⊢ ¬φ ∨ ¬ψ ↔ (ψ → ¬φ)`. -/
theorem tdef_negvp_sau_negpsi_dnd_psi_to_negvp {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (Pattern.iff (.or (.neg φ) (.neg ψ)) (.imp ψ (.neg φ))) :=
  liftThm (propGc_weaker_tdef defSym) (prop_negvp_sau_negpsi_dnd_psi_to_negvp φ ψ)

/-- Propositional `∅`-theorem for `\label{useful-mem-neg-2}`
(`theorems-derived-rules.tex:83`): `⊢ ¬(φ ↔ ψ) ↔ (φ ∧ ¬ψ) ∨ (¬φ ∧ ψ)`. -/
theorem prop_useful_mem_neg_2 (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅
      (Pattern.iff (.neg (φ.iff ψ)) (.or (.and φ (.neg ψ)) (.and (.neg φ) ψ))) := by
  have h₁ : propGcCalculus.Provable ∅
      (Pattern.iff (.neg (φ.iff ψ)) (.or (.neg (.imp φ ψ)) (.neg (.imp ψ φ)))) := by
    rw [Pattern.iff_def φ ψ]
    exact propRule1
      (prop_sim_symm (.or (.neg (.imp φ ψ)) (.neg (.imp ψ φ))) (.neg (.and (.imp φ ψ) (.imp ψ φ))))
      (prop_de_morgan_or_dnd (.imp φ ψ) (.imp ψ φ))
  have h₄ := propRule2
    (prop_sim_pairs_or (.neg (.imp φ ψ)) (.and φ (.neg ψ)) (.neg (.imp ψ φ)) (.and (.neg φ) ψ))
    (prop_neg_vptopsi_dnd_vpsinegpsi φ ψ) (prop_neg_vptopsi_dnd_negpsisivp ψ φ)
  exact propRule2
    (prop_sim_trans (.neg (φ.iff ψ)) (.or (.neg (.imp φ ψ)) (.neg (.imp ψ φ)))
      (.or (.and φ (.neg ψ)) (.and (.neg φ) ψ)))
    h₁ h₄

/-- `theorems-derived-rules.tex:83`:
`Γ ⊢ ¬(φ ↔ ψ) ↔ (φ ∧ ¬ψ) ∨ (¬φ ∧ ψ)`. -/
theorem tdef_useful_mem_neg_2 {defSym : Sym} {Γ : Set (Pattern Sym V)} (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      (Pattern.iff (.neg (φ.iff ψ)) (.or (.and φ (.neg ψ)) (.and (.neg φ) ψ))) :=
  liftThm (propGc_weaker_tdef defSym) (prop_useful_mem_neg_2 φ ψ)

/-- Propositional `∅`-theorem for `\label{vpdndpsi-to-vpsaupsi-dnd-vpsipsi}`
(`theorems-derived-rules.tex:84`): `⊢ (φ ↔ ψ) → (φ ∨ ψ ↔ φ ∧ ψ)`. -/
theorem prop_vpdndpsi_to_vpsaupsi_dnd_vpsipsi (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (φ.iff ψ) ((φ.or ψ).iff (φ.and ψ))) := by
  have h₂ := propRule2 (prop_imp_iff_trans_right (φ.iff ψ) (.or φ ψ) (.or ψ ψ) ψ)
    (prop_vpdndpsi_sau_r φ ψ ψ) (prop_sau_idemp ψ)
  have h₄ := propRule2 (prop_imp_iff_trans_right (φ.iff ψ) (.and φ ψ) (.and ψ ψ) ψ)
    (prop_vpdndpsi_si_r φ ψ ψ) (prop_si_idemp ψ)
  have h₅ := propRule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (φ.iff ψ)
      ((φ.or ψ).iff ψ) ((φ.and ψ).iff ψ))
    h₂ h₄
  exact propGc_syllogism h₅ (prop_dnd_tranz (.or φ ψ) (.and φ ψ) ψ)

/-- `theorems-derived-rules.tex:84`:
`Γ ⊢ (φ ↔ ψ) → (φ ∨ ψ ↔ φ ∧ ψ)`. -/
theorem tdef_vpdndpsi_to_vpsaupsi_dnd_vpsipsi {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp (φ.iff ψ) ((φ.or ψ).iff (φ.and ψ))) :=
  liftThm (propGc_weaker_tdef defSym) (prop_vpdndpsi_to_vpsaupsi_dnd_vpsipsi φ ψ)

/-- Propositional `∅`-theorem for `\label{useful-mem-intro}`
(`theorems-derived-rules.tex:85`): `⊢ φ ∨ ψ → ¬(φ ↔ ψ) ∨ (φ ∧ ψ)`. -/
theorem prop_useful_mem_intro (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (.or φ ψ) (.or (.neg (φ.iff ψ)) (.and φ ψ))) := by
  have h₃ := propGc_syllogism (prop_vpdndpsi_to_vpsaupsi_dnd_vpsipsi φ ψ)
    (iff_imp_left (.or φ ψ) (.and φ ψ))
  have h₃' := propRule1 (prop_vp_to_psi_to_chi_psi_to_vp_to_chi (φ.iff ψ) (.or φ ψ) (.and φ ψ)) h₃
  exact propRule2
    (prop_sim_pairs_to_right_1 (.or φ ψ) (.imp (φ.iff ψ) (.and φ ψ))
      (.or (.neg (φ.iff ψ)) (.and φ ψ)))
    (prop_def_imp_or (φ.iff ψ) (.and φ ψ)) h₃'

/-- `theorems-derived-rules.tex:85`:
`Γ ⊢ φ ∨ ψ → ¬(φ ↔ ψ) ∨ (φ ∧ ψ)`. -/
theorem tdef_useful_mem_intro {defSym : Sym} {Γ : Set (Pattern Sym V)} (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp (.or φ ψ) (.or (.neg (φ.iff ψ)) (.and φ ψ))) :=
  liftThm (propGc_weaker_tdef defSym) (prop_useful_mem_intro φ ψ)

/-! ### Subsection 2.1.2: First-Order (`theorems-derived-rules.tex:126-412`) -/

/-- `theorems-derived-rules.tex:130-131`:
`Γ ⊢ φ → ψ` implies `Γ ⊢ ∀ x φ → ∀ x ψ`. -/
theorem tdef_vp_ra_psi_forall {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    {φ ψ : Pattern Sym V} (h : (tdefCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ (.imp (.all x φ) (.all x ψ)) :=
  tdef_mp (tdef_gen x h) (tdef_ax (.m1 x φ ψ))

/-- `theorems-derived-rules.tex:132-133`:
`Γ ⊢ φ ↔ ψ` implies `Γ ⊢ ∀ x φ ↔ ∀ x ψ`. -/
theorem tdef_vp_dnd_psi_forall {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    {φ ψ : Pattern Sym V} (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ ((Pattern.all x φ).iff (.all x ψ)) :=
  tdef_iff_intro (tdef_vp_ra_psi_forall x (tdef_iff_mp h))
    (tdef_vp_ra_psi_forall x (tdef_iff_mpr h))

/-- `theorems-derived-rules.tex:134-135`:
`Γ ⊢ φ → (ψ → χ)` implies `Γ ⊢ ∀ x φ → (∀ x ψ → ∀ x χ)`. -/
theorem tdef_vp_ra_psi_ra_chi_forall {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (.imp φ (.imp ψ χ))) :
    (tdefCalculus defSym).Provable Γ (.imp (.all x φ) (.imp (.all x ψ) (.all x χ))) :=
  tdef_syllogism (tdef_vp_ra_psi_forall x h) (tdef_ax (.m1 x ψ χ))

/-- `theorems-derived-rules.tex:173-174`:
`Γ ⊢ φ → ψ` implies `Γ ⊢ ∃ x φ → ∃ x ψ`. -/
theorem tdef_vp_ra_psi_exists {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    {φ ψ : Pattern Sym V} (h : (tdefCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ (.imp (.ex x φ) (.ex x ψ)) := by
  have h₄ := tdef_contrapos (tdef_vp_ra_psi_forall x (tdef_contrapos h))
  exact tdef_syllogism (tdef_syllogism (tdef_ax (.axiom_exists_1 x φ)) h₄)
    (tdef_ax (.axiom_exists_2 x ψ))

/-- `theorems-derived-rules.tex:175-176`:
`Γ ⊢ φ ↔ ψ` implies `Γ ⊢ ∃ x φ ↔ ∃ x ψ`. -/
theorem tdef_vp_dnd_psi_exists {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    {φ ψ : Pattern Sym V} (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ ((Pattern.ex x φ).iff (.ex x ψ)) :=
  tdef_iff_intro (tdef_vp_ra_psi_exists x (tdef_iff_mp h))
    (tdef_vp_ra_psi_exists x (tdef_iff_mpr h))

/-- `theorems-derived-rules.tex:210`:
`Γ ⊢ ∃ x φ ↔ ¬∀ x ¬φ`. -/
theorem tdef_existsxvp_dnd_negforallxngvp {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ ((Pattern.ex x φ).iff (.neg (.all x (.neg φ)))) :=
  tdef_iff_intro (tdef_ax (.axiom_exists_1 x φ)) (tdef_ax (.axiom_exists_2 x φ))

/-- `theorems-derived-rules.tex:211`:
`Γ ⊢ ∀ x φ → ¬∃ x ¬φ`. -/
theorem tdef_forallxvp_to_negexistsxngvp {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp (.all x φ) (.neg (.ex x (.neg φ)))) := by
  have h₂ := tdef_contrapos (tdef_ax (defSym := defSym) (Γ := Γ) (.axiom_exists_1 x (.neg φ)))
  have h₄ := tdef_syllogism (tdef_of_prop (prop_dni (.all x (.neg (.neg φ))))) h₂
  exact tdef_syllogism (tdef_vp_ra_psi_forall x (tdef_of_prop (prop_dni φ))) h₄

/-- `theorems-derived-rules.tex:212`:
`Γ ⊢ ¬∃ x ¬φ → ∀ x φ`. -/
theorem tdef_negexistsxngvp_to_forallxvp {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp (.neg (.ex x (.neg φ))) (.all x φ)) := by
  have h₂ := tdef_contrapos (tdef_ax (defSym := defSym) (Γ := Γ) (.axiom_exists_2 x (.neg φ)))
  have h₄ := tdef_syllogism h₂ (tdef_of_prop (prop_negnegvp_vp (.all x (.neg (.neg φ)))))
  exact tdef_syllogism h₄ (tdef_vp_ra_psi_forall x (tdef_of_prop (prop_negnegvp_vp φ)))

/-- `theorems-derived-rules.tex:213`:
`Γ ⊢ ∀ x φ ↔ ¬∃ x ¬φ`. -/
theorem tdef_forallxvp_dnd_negexistsxngvp {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ ((Pattern.all x φ).iff (.neg (.ex x (.neg φ)))) :=
  tdef_iff_intro (tdef_forallxvp_to_negexistsxngvp x φ) (tdef_negexistsxngvp_to_forallxvp x φ)

/-- `theorems-derived-rules.tex:254`:
`Γ ⊢ ¬∃ x φ ↔ ∀ x ¬φ`. -/
theorem tdef_negexistsxvp_dnd_forallxnegvp {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ ((Pattern.neg (.ex x φ)).iff (.all x (.neg φ))) :=
  tdef_iff_trans
    (tdef_rule1 (prop_gamma_dnd_cong_neg (.ex x φ) (.neg (.all x (.neg φ))))
      (tdef_existsxvp_dnd_negforallxngvp x φ))
    (tdef_of_prop (prop_negnegvp_dnd_vp (.all x (.neg φ))))

/-- `theorems-derived-rules.tex:255`:
`Γ ⊢ ¬∀ x φ ↔ ∃ x ¬φ`. -/
theorem tdef_negforallxvp_dnd_existsxnegvp {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ ((Pattern.neg (.all x φ)).iff (.ex x (.neg φ))) :=
  tdef_iff_trans
    (tdef_rule1 (prop_gamma_dnd_cong_neg (.all x φ) (.neg (.ex x (.neg φ))))
      (tdef_forallxvp_dnd_negexistsxngvp x φ))
    (tdef_of_prop (prop_negnegvp_dnd_vp (.ex x (.neg φ))))

/-- `theorems-derived-rules.tex:284`:
`Γ ⊢ ∀ x (φ ∧ ψ) → ∀ x φ ∧ ∀ x ψ`. -/
theorem tdef_forall_and_imp {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp (.all x (.and φ ψ)) (.and (.all x φ) (.all x ψ))) :=
  tdef_rule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp
      (.all x (.and φ ψ)) (.all x φ) (.all x ψ))
    (tdef_vp_ra_psi_forall x (tdef_ax (.prop (.weakening_and φ ψ))))
    (tdef_vp_ra_psi_forall x (tdef_of_prop (prop_weak_si_2 φ ψ)))

/-- `theorems-derived-rules.tex:285`:
`Γ ⊢ ∀ x φ ∧ ∀ x ψ → ∀ x (φ ∧ ψ)`. -/
theorem tdef_and_forall_imp {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp (.and (.all x φ) (.all x ψ)) (.all x (.and φ ψ))) :=
  tdef_importation (tdef_vp_ra_psi_ra_chi_forall x (tdef_of_prop (prop_vp_to_psi_to_vpsipsi φ ψ)))

/-- `theorems-derived-rules.tex:286`:
`Γ ⊢ ∀ x φ ∧ ∀ x ψ ↔ ∀ x (φ ∧ ψ)`. -/
theorem tdef_forall_and_iff {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.and (.all x φ) (.all x ψ)).iff (.all x (.and φ ψ))) :=
  tdef_iff_intro (tdef_and_forall_imp x φ ψ) (tdef_forall_and_imp x φ ψ)

/-- `theorems-derived-rules.tex:318`:
if `x ∉ φ.vars`, then `Γ ⊢ ∃ x φ → φ`. -/
theorem tdef_exists_imp_of_notMem_vars {defSym : Sym} {Γ : Set (Pattern Sym V)} {x : V}
    {φ : Pattern Sym V} (hx : x ∉ φ.vars) :
    (tdefCalculus defSym).Provable Γ (.imp (.ex x φ) φ) := by
  have hxneg : x ∉ (Pattern.neg φ).vars := by simpa using hx
  have h₂ := tdef_contrapos (tdef_ax (defSym := defSym) (Γ := Γ) (.m2 x (.neg φ) hxneg))
  have h₄ := tdef_syllogism (tdef_ax (.axiom_exists_1 x φ)) h₂
  exact tdef_syllogism h₄ (tdef_of_prop (prop_negnegvp_vp φ))

/-- `theorems-derived-rules.tex:339-340`:
for `z ∉ χ.vars`, `Γ ⊢ χ → (φ → ψ)` implies `Γ ⊢ χ → (∀ z φ → ∀ z ψ)`. -/
theorem tdef_imp_forall_imp_of_notMem_vars {defSym : Sym} {Γ : Set (Pattern Sym V)} {z : V}
    {χ φ ψ : Pattern Sym V} (hz : z ∉ χ.vars)
    (h : (tdefCalculus defSym).Provable Γ (.imp χ (.imp φ ψ))) :
    (tdefCalculus defSym).Provable Γ (.imp χ (.imp (.all z φ) (.all z ψ))) :=
  tdef_syllogism (tdef_ax (.m2 z χ hz)) (tdef_vp_ra_psi_ra_chi_forall z h)

/-- `theorems-derived-rules.tex:341-342`:
for `z ∉ χ.vars`, `Γ ⊢ χ → (φ ↔ ψ)` implies `Γ ⊢ χ → (∀ z φ ↔ ∀ z ψ)`. -/
theorem tdef_imp_forall_iff_of_notMem_vars {defSym : Sym} {Γ : Set (Pattern Sym V)} {z : V}
    {χ φ ψ : Pattern Sym V} (hz : z ∉ χ.vars)
    (h : (tdefCalculus defSym).Provable Γ (.imp χ (φ.iff ψ))) :
    (tdefCalculus defSym).Provable Γ (.imp χ ((Pattern.all z φ).iff (.all z ψ))) := by
  have h₄ := tdef_imp_forall_imp_of_notMem_vars hz
    (tdef_syllogism h (tdef_of_prop (iff_imp_left φ ψ)))
  have h₇ := tdef_imp_forall_imp_of_notMem_vars hz
    (tdef_syllogism h (tdef_of_prop (iff_imp_right φ ψ)))
  rw [Pattern.iff_def]
  exact tdef_rule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp χ
      (.imp (.all z φ) (.all z ψ)) (.imp (.all z ψ) (.all z φ)))
    h₄ h₇

/-- `theorems-derived-rules.tex:343-344`:
for `z ∉ χ.vars`, `Γ ⊢ χ → (φ → ψ)` implies `Γ ⊢ χ → (∃ z φ → ∃ z ψ)`. -/
theorem tdef_imp_exists_imp_of_notMem_vars {defSym : Sym} {Γ : Set (Pattern Sym V)} {z : V}
    {χ φ ψ : Pattern Sym V} (hz : z ∉ χ.vars)
    (h : (tdefCalculus defSym).Provable Γ (.imp χ (.imp φ ψ))) :
    (tdefCalculus defSym).Provable Γ (.imp χ (.imp (.ex z φ) (.ex z ψ))) := by
  have h₃ := tdef_syllogism h (tdef_of_prop (prop_contraposition φ ψ))
  have h₄ := tdef_imp_forall_imp_of_notMem_vars hz h₃
  have h₆ := tdef_syllogism h₄
    (tdef_of_prop (prop_contraposition (.all z (.neg ψ)) (.all z (.neg φ))))
  have h₉ := tdef_rule2 (defSym := defSym) (Γ := Γ)
    (prop_imp_mono_imp (.neg (.all z (.neg φ))) (.ex z φ) (.neg (.all z (.neg ψ))) (.ex z ψ))
    (tdef_ax (.axiom_exists_1 z φ)) (tdef_ax (.axiom_exists_2 z ψ))
  exact tdef_syllogism h₆ h₉

/-- `theorems-derived-rules.tex:345-346`:
for `z ∉ χ.vars`, `Γ ⊢ χ → (φ ↔ ψ)` implies `Γ ⊢ χ → (∃ z φ ↔ ∃ z ψ)`. -/
theorem tdef_imp_exists_iff_of_notMem_vars {defSym : Sym} {Γ : Set (Pattern Sym V)} {z : V}
    {χ φ ψ : Pattern Sym V} (hz : z ∉ χ.vars)
    (h : (tdefCalculus defSym).Provable Γ (.imp χ (φ.iff ψ))) :
    (tdefCalculus defSym).Provable Γ (.imp χ ((Pattern.ex z φ).iff (.ex z ψ))) := by
  have h₄ := tdef_imp_exists_imp_of_notMem_vars hz
    (tdef_syllogism h (tdef_of_prop (iff_imp_left φ ψ)))
  have h₇ := tdef_imp_exists_imp_of_notMem_vars hz
    (tdef_syllogism h (tdef_of_prop (iff_imp_right φ ψ)))
  rw [Pattern.iff_def]
  exact tdef_rule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp χ
      (.imp (.ex z φ) (.ex z ψ)) (.imp (.ex z ψ) (.ex z φ)))
    h₄ h₇

/-! ### Subsection 2.1.3: Definedness and Totality (`theorems-derived-rules-def.tex:1-217`) -/

/-- `theorems-derived-rules-def.tex:8`: `Γ ⊢ ⊥ ↔ ⌈⊥⌉`. -/
theorem tdef_bot_dnd_ceilbot {defSym : Sym} {Γ : Set (Pattern Sym V)} :
    (tdefCalculus defSym).Provable Γ
      ((.bot : Pattern Sym V).iff (Pattern.definedness defSym .bot)) :=
  tdef_iff_intro (tdef_ax (.prop (.ex_falso (Pattern.definedness defSym .bot))))
    (tdef_ax .definedness_bot_imp_bot)

/-- `theorems-derived-rules-def.tex:16-17`:
`Γ ⊢ φ → ψ` implies `Γ ⊢ ⌈φ⌉ → ⌈ψ⌉`. -/
theorem tdef_imp_compat_ceil {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedness defSym φ) (Pattern.definedness defSym ψ)) := by
  rw [Pattern.definedness_def, Pattern.definedness_def]
  exact tdef_framing_right (.sym defSym) h

/-- `theorems-derived-rules-def.tex:18-19`:
`Γ ⊢ φ ↔ ψ` implies `Γ ⊢ ⌈φ⌉ ↔ ⌈ψ⌉`. -/
theorem tdef_iff_compat_ceil {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.definedness defSym φ).iff (Pattern.definedness defSym ψ)) :=
  tdef_iff_intro (tdef_imp_compat_ceil (tdef_iff_mp h)) (tdef_imp_compat_ceil (tdef_iff_mpr h))

/-- `theorems-derived-rules-def.tex:20-21`:
`Γ ⊢ φ → ψ` implies `Γ ⊢ ⌊φ⌋ → ⌊ψ⌋`. -/
theorem tdef_imp_compat_floor {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.totality defSym φ) (Pattern.totality defSym ψ)) := by
  rw [Pattern.totality_def, Pattern.totality_def]
  exact tdef_contrapos (tdef_imp_compat_ceil (tdef_contrapos h))

/-- `theorems-derived-rules-def.tex:22-23`:
`Γ ⊢ φ ↔ ψ` implies `Γ ⊢ ⌊φ⌋ ↔ ⌊ψ⌋`. -/
theorem tdef_iff_compat_floor {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.totality defSym φ).iff (Pattern.totality defSym ψ)) :=
  tdef_iff_intro (tdef_imp_compat_floor (tdef_iff_mp h)) (tdef_imp_compat_floor (tdef_iff_mpr h))

/-- `theorems-derived-rules-def.tex:45`:
`Γ ⊢ ¬⌊φ⌋ ↔ ⌈¬φ⌉`. -/
theorem tdef_negfloor_dnd_ceilneg {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.neg (Pattern.totality defSym φ)).iff (Pattern.definedness defSym (.neg φ))) := by
  rw [Pattern.totality_def]
  exact tdef_of_prop (prop_negnegvp_dnd_vp (Pattern.definedness defSym (.neg φ)))

/-- `theorems-derived-rules-def.tex:46`:
`Γ ⊢ ¬⌈φ⌉ ↔ ⌊¬φ⌋`. -/
theorem tdef_negceil_dnd_floorneg {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.neg (Pattern.definedness defSym φ)).iff (Pattern.totality defSym (.neg φ))) := by
  have h₂ := tdef_iff_compat_ceil
    (tdef_iff_symm (tdef_of_prop (defSym := defSym) (Γ := Γ) (prop_negnegvp_dnd_vp φ)))
  rw [Pattern.totality_def]
  exact tdef_rule1
    (prop_gamma_dnd_cong_neg (Pattern.definedness defSym φ)
      (Pattern.definedness defSym (.neg (.neg φ))))
    h₂

/-- `theorems-derived-rules-def.tex:47`:
`Γ ⊢ ⌈φ⌉ ↔ ¬⌊¬φ⌋`. -/
theorem tdef_ceil_dnd_negfloorneg {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.definedness defSym φ).iff (.neg (Pattern.totality defSym (.neg φ)))) := by
  have h₂ := tdef_rule1 (Γ := Γ)
    (prop_gamma_dnd_cong_neg (.neg (Pattern.definedness defSym φ))
      (Pattern.totality defSym (.neg φ)))
    (tdef_negceil_dnd_floorneg φ)
  have h₃ := tdef_iff_symm
    (tdef_of_prop (defSym := defSym) (Γ := Γ) (prop_negnegvp_dnd_vp (Pattern.definedness defSym φ)))
  exact tdef_iff_trans h₃ h₂

/-- `theorems-derived-rules-def.tex:76`:
`Γ ⊢ ⌊φ⌋ → φ`. -/
theorem tdef_floor_elim {defSym : Sym} {Γ : Set (Pattern Sym V)} (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp (Pattern.totality defSym φ) φ) := by
  have h₂ := tdef_contrapos (tdef_ax (defSym := defSym) (Γ := Γ) (.imp_definedness (.neg φ)))
  rw [Pattern.totality_def]
  exact tdef_syllogism h₂ (tdef_of_prop (prop_negnegvp_vp φ))

/-- `theorems-derived-rules-def.tex:93`:
`Γ ⊢ φ` if and only if `Γ ⊢ ⌊φ⌋`. -/
theorem tdef_provable_iff_floor {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ : Pattern Sym V} :
    (tdefCalculus defSym).Provable Γ φ ↔
      (tdefCalculus defSym).Provable Γ (Pattern.totality defSym φ) := by
  constructor
  · intro h
    have h₃ := tdef_mp h (tdef_of_prop (prop_dni φ))
    have h₅ := tdef_mp h₃ (tdef_ax (.prop (.axiom_not_1 (.neg φ))))
    have h₈ := tdef_syllogism (tdef_imp_compat_ceil h₅) (tdef_ax .definedness_bot_imp_bot)
    rw [Pattern.totality_def]
    exact tdef_mp h₈ (tdef_ax (.prop (.axiom_not_2 (Pattern.definedness defSym (.neg φ)))))
  · exact fun h ↦ tdef_mp h (tdef_floor_elim φ)

/-- `theorems-derived-rules-def.tex:123-129`:
deriving `ψ` from a finite list `φs` of `Γ`-provable premises is equivalent to deriving `⌊ψ⌋`
from the totality patterns `⌊φ⌋` (`φ ∈ φs`). -/
theorem tdef_rule_vp_floor_vp {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (φs : List (Pattern Sym V)) (ψ : Pattern Sym V) :
    ((∀ φ ∈ φs, (tdefCalculus defSym).Provable Γ φ) →
        (tdefCalculus defSym).Provable Γ ψ) ↔
      ((∀ φ ∈ φs, (tdefCalculus defSym).Provable Γ (Pattern.totality defSym φ)) →
        (tdefCalculus defSym).Provable Γ (Pattern.totality defSym ψ)) := by
  constructor
  · intro h hφs
    exact tdef_provable_iff_floor.mp (h fun φ hφ ↦ tdef_provable_iff_floor.mpr (hφs φ hφ))
  · intro h hφs
    exact tdef_provable_iff_floor.mpr (h fun φ hφ ↦ tdef_provable_iff_floor.mp (hφs φ hφ))

/-- `theorems-derived-rules-def.tex:137`:
`Γ ⊢ ⌈φ ∨ ψ⌉ → ⌈φ⌉ ∨ ⌈ψ⌉`. -/
theorem tdef_ceil_or_imp {defSym : Sym} {Γ : Set (Pattern Sym V)} (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedness defSym (.or φ ψ))
        (.or (Pattern.definedness defSym φ) (Pattern.definedness defSym ψ))) := by
  rw [Pattern.definedness_def, Pattern.definedness_def, Pattern.definedness_def]
  exact tdef_ax (.prop_or_right φ ψ (.sym defSym))

/-- `theorems-derived-rules-def.tex:138`:
`Γ ⊢ ⌈φ⌉ ∨ ⌈ψ⌉ → ⌈φ ∨ ψ⌉`. -/
theorem tdef_or_ceil_imp {defSym : Sym} {Γ : Set (Pattern Sym V)} (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      (.imp (.or (Pattern.definedness defSym φ) (Pattern.definedness defSym ψ))
        (Pattern.definedness defSym (.or φ ψ))) :=
  tdef_rule2
    (prop_vp_to_chi_and_psi_to_chi_implies_vp_sau_psi_to_chi
      (Pattern.definedness defSym φ) (Pattern.definedness defSym ψ)
      (Pattern.definedness defSym (.or φ ψ)))
    (tdef_imp_compat_ceil (tdef_ax (.prop (.weakening_or φ ψ))))
    (tdef_imp_compat_ceil (tdef_of_prop (prop_weak_sau_2 φ ψ)))

/-- `theorems-derived-rules-def.tex:139`:
`Γ ⊢ ⌈φ ∨ ψ⌉ ↔ ⌈φ⌉ ∨ ⌈ψ⌉`. -/
theorem tdef_ceil_or_iff {defSym : Sym} {Γ : Set (Pattern Sym V)} (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.definedness defSym (.or φ ψ)).iff
        (.or (Pattern.definedness defSym φ) (Pattern.definedness defSym ψ))) :=
  tdef_iff_intro (tdef_ceil_or_imp φ ψ) (tdef_or_ceil_imp φ ψ)

/-- `theorems-derived-rules-def.tex:140`:
`Γ ⊢ ⌊φ ∧ ψ⌋ → ⌊φ⌋ ∧ ⌊ψ⌋`. -/
theorem tdef_floor_and_imp {defSym : Sym} {Γ : Set (Pattern Sym V)} (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.totality defSym (.and φ ψ))
        (.and (Pattern.totality defSym φ) (Pattern.totality defSym ψ))) := by
  have h₃ := tdef_imp_compat_ceil
    (tdef_of_prop (defSym := defSym) (Γ := Γ) (prop_de_morgan_or_1 φ ψ))
  have h₅ := tdef_contrapos (tdef_syllogism (tdef_or_ceil_imp (.neg φ) (.neg ψ)) h₃)
  have h₆ := tdef_of_prop (defSym := defSym) (Γ := Γ)
    (prop_de_morgan_or_2 (Pattern.definedness defSym (.neg φ))
      (Pattern.definedness defSym (.neg ψ)))
  rw [Pattern.totality_def, Pattern.totality_def, Pattern.totality_def]
  exact tdef_syllogism h₅ h₆

/-- `theorems-derived-rules-def.tex:141`:
`Γ ⊢ ⌊φ⌋ ∧ ⌊ψ⌋ → ⌊φ ∧ ψ⌋`. -/
theorem tdef_and_floor_imp {defSym : Sym} {Γ : Set (Pattern Sym V)} (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      (.imp (.and (Pattern.totality defSym φ) (Pattern.totality defSym ψ))
        (Pattern.totality defSym (.and φ ψ))) := by
  have h₁ := tdef_of_prop (defSym := defSym) (Γ := Γ)
    (prop_de_morgan_and_1 (Pattern.definedness defSym (.neg φ))
      (Pattern.definedness defSym (.neg ψ)))
  have h₃ := tdef_imp_compat_ceil
    (tdef_of_prop (defSym := defSym) (Γ := Γ) (prop_de_morgan_and_2 φ ψ))
  have h₆ := tdef_contrapos (tdef_syllogism h₃ (tdef_ceil_or_imp (.neg φ) (.neg ψ)))
  rw [Pattern.totality_def, Pattern.totality_def, Pattern.totality_def]
  exact tdef_syllogism h₁ h₆

/-- `theorems-derived-rules-def.tex:142`:
`Γ ⊢ ⌊φ ∧ ψ⌋ ↔ ⌊φ⌋ ∧ ⌊ψ⌋`. -/
theorem tdef_floor_and_iff {defSym : Sym} {Γ : Set (Pattern Sym V)} (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.totality defSym (.and φ ψ)).iff
        (.and (Pattern.totality defSym φ) (Pattern.totality defSym ψ))) :=
  tdef_iff_intro (tdef_floor_and_imp φ ψ) (tdef_and_floor_imp φ ψ)

/-- `theorems-derived-rules-def.tex:202`: `Γ ⊢ ⌈x ∨ φ⌉`. -/
theorem tdef_ceil_var_or {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V) (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedness defSym (.or (.var x) φ)) := by
  have h₃ := tdef_mp (tdef_ax (defSym := defSym) (Γ := Γ) (.definedness_var x))
    (tdef_ax (.prop (.weakening_or (Pattern.definedness defSym (.var x))
      (Pattern.definedness defSym φ))))
  exact tdef_mp h₃ (tdef_or_ceil_imp (.var x) φ)

/-! ### Subsection 2.1.4: Application (`theorems-derived-rules-app.tex:1-176`) -/

/-- `theorems-derived-rules-app.tex:5-7`:
`Γ ⊢ φ ↔ ψ` and `Γ ⊢ χ ↔ γ` imply `Γ ⊢ φ · χ ↔ ψ · γ`. -/
theorem tdef_iff_compat_app {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ γ : Pattern Sym V}
    (h₁ : (tdefCalculus defSym).Provable Γ (φ.iff ψ))
    (h₂ : (tdefCalculus defSym).Provable Γ (χ.iff γ)) :
    (tdefCalculus defSym).Provable Γ ((φ.app χ).iff (ψ.app γ)) :=
  tdef_iff_intro
    (tdef_syllogism (tdef_framing_left χ (tdef_iff_mp h₁))
      (tdef_framing_right ψ (tdef_iff_mp h₂)))
    (tdef_syllogism (tdef_framing_left γ (tdef_iff_mpr h₁))
      (tdef_framing_right φ (tdef_iff_mpr h₂)))

/-- `theorems-derived-rules-app.tex:8-10`:
`Γ ⊢ φ ↔ ψ` implies `Γ ⊢ φ · χ ↔ ψ · χ`. -/
theorem tdef_iff_compat_app_left {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ ((φ.app χ).iff (ψ.app χ)) :=
  tdef_iff_compat_app h (tdef_of_prop (prop_sim_refl χ))

/-- `theorems-derived-rules-app.tex:11-13`:
`Γ ⊢ χ ↔ γ` implies `Γ ⊢ φ · χ ↔ φ · γ`. -/
theorem tdef_iff_compat_app_right {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ χ γ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (χ.iff γ)) :
    (tdefCalculus defSym).Provable Γ ((φ.app χ).iff (φ.app γ)) :=
  tdef_iff_compat_app (tdef_of_prop (prop_sim_refl φ)) h

/-- `theorems-derived-rules-app.tex:47`: `Γ ⊢ ⊥ · φ → ⊥`. -/
theorem tdef_propagation_bot_left {defSym : Sym} {Γ : Set (Pattern Sym V)} (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp (.app .bot φ) .bot) := by
  have h₁ := tdef_iff_symm (tdef_bot_dnd_ceilbot (defSym := defSym) (Γ := Γ))
  exact tdef_rule3
    (prop_sim_pairs_to_left_right_1 (.app (Pattern.definedness defSym .bot) φ) (.app .bot φ)
      (Pattern.definedness defSym .bot) .bot)
    (tdef_iff_compat_app_left h₁) h₁ (tdef_ax (.prop_def_left .bot φ))

/-- `theorems-derived-rules-app.tex:48`: `Γ ⊢ φ · ⊥ → ⊥`. -/
theorem tdef_propagation_bot_right {defSym : Sym} {Γ : Set (Pattern Sym V)} (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp (.app φ .bot) .bot) := by
  have h₁ := tdef_iff_symm (tdef_bot_dnd_ceilbot (defSym := defSym) (Γ := Γ))
  exact tdef_rule3
    (prop_sim_pairs_to_left_right_1 (.app φ (Pattern.definedness defSym .bot)) (.app φ .bot)
      (Pattern.definedness defSym .bot) .bot)
    (tdef_iff_compat_app_right h₁) h₁ (tdef_ax (.prop_def_right .bot φ))

/-- `theorems-derived-rules-app.tex:73-75`:
`Γ ⊢ ⌊δ⌋ → (φ → ψ)` implies `Γ ⊢ ⌊δ⌋ → (φ · χ → ψ · χ)`. -/
theorem tdef_floordelta_imp_app_left {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {δ φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (.imp (Pattern.totality defSym δ) (.imp φ ψ))) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.totality defSym δ) (.imp (.app φ χ) (.app ψ χ))) := by
  let cneg := Pattern.definedness defSym (.neg δ)
  have h₂ := tdef_rule1 (prop_vp_to_psi_to_chi_psi_to_vp_to_chi (Pattern.totality defSym δ) φ ψ) h
  have h₄ := tdef_syllogism h₂ (tdef_of_prop (prop_disj_impl_1 (Pattern.totality defSym δ) ψ))
  have h₆ := tdef_rule1 (Γ := Γ) (prop_expansion_2 (.neg (Pattern.totality defSym δ)) cneg ψ)
    (tdef_iff_mp (tdef_negfloor_dnd_ceilneg δ))
  have h₈ := tdef_framing_left χ (tdef_syllogism h₄ h₆)
  have h₁₀ := tdef_syllogism h₈ (tdef_ax (.prop_or_left cneg ψ χ))
  have h₁₂ := tdef_rule1 (Γ := Γ) (prop_expansion_2 (.app cneg χ) cneg (.app ψ χ))
    (tdef_ax (.prop_def_left (.neg δ) χ))
  have h₁₃ := tdef_syllogism h₁₀ h₁₂
  have h₁₄ : (tdefCalculus defSym).Provable Γ
      (.imp (.or cneg (.app ψ χ)) (.imp (Pattern.totality defSym δ) (.app ψ χ))) := by
    rw [Pattern.totality_def]
    exact tdef_of_prop (prop_axiom_or_1 cneg (.app ψ χ))
  exact tdef_rule1
    (prop_vp_to_psi_to_chi_psi_to_vp_to_chi (.app φ χ) (Pattern.totality defSym δ) (.app ψ χ))
    (tdef_syllogism h₁₃ h₁₄)

/-- `theorems-derived-rules-app.tex:76-78`:
`Γ ⊢ ⌊δ⌋ → (φ ↔ ψ)` implies `Γ ⊢ ⌊δ⌋ → (φ · χ ↔ ψ · χ)`. -/
theorem tdef_floordelta_iff_app_left {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {δ φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (.imp (Pattern.totality defSym δ) (φ.iff ψ))) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.totality defSym δ) ((φ.app χ).iff (ψ.app χ))) := by
  have h₃ := tdef_floordelta_imp_app_left (χ := χ)
    (tdef_syllogism h (tdef_of_prop (iff_imp_left φ ψ)))
  have h₅ := tdef_floordelta_imp_app_left (χ := χ)
    (tdef_syllogism h (tdef_of_prop (iff_imp_right φ ψ)))
  rw [Pattern.iff_def]
  exact tdef_rule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (Pattern.totality defSym δ)
      (.imp (.app φ χ) (.app ψ χ)) (.imp (.app ψ χ) (.app φ χ)))
    h₃ h₅

/-- `theorems-derived-rules-app.tex:79-81`:
`Γ ⊢ ⌊δ⌋ → (φ → ψ)` implies `Γ ⊢ ⌊δ⌋ → (χ · φ → χ · ψ)`. -/
theorem tdef_floordelta_imp_app_right {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {δ φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (.imp (Pattern.totality defSym δ) (.imp φ ψ))) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.totality defSym δ) (.imp (.app χ φ) (.app χ ψ))) := by
  let cneg := Pattern.definedness defSym (.neg δ)
  have h₂ := tdef_rule1 (prop_vp_to_psi_to_chi_psi_to_vp_to_chi (Pattern.totality defSym δ) φ ψ) h
  have h₄ := tdef_syllogism h₂ (tdef_of_prop (prop_disj_impl_1 (Pattern.totality defSym δ) ψ))
  have h₆ := tdef_rule1 (Γ := Γ) (prop_expansion_2 (.neg (Pattern.totality defSym δ)) cneg ψ)
    (tdef_iff_mp (tdef_negfloor_dnd_ceilneg δ))
  have h₈ := tdef_framing_right χ (tdef_syllogism h₄ h₆)
  have h₁₀ := tdef_syllogism h₈ (tdef_ax (.prop_or_right cneg ψ χ))
  have h₁₂ := tdef_rule1 (Γ := Γ) (prop_expansion_2 (.app χ cneg) cneg (.app χ ψ))
    (tdef_ax (.prop_def_right (.neg δ) χ))
  have h₁₃ := tdef_syllogism h₁₀ h₁₂
  have h₁₄ : (tdefCalculus defSym).Provable Γ
      (.imp (.or cneg (.app χ ψ)) (.imp (Pattern.totality defSym δ) (.app χ ψ))) := by
    rw [Pattern.totality_def]
    exact tdef_of_prop (prop_axiom_or_1 cneg (.app χ ψ))
  exact tdef_rule1
    (prop_vp_to_psi_to_chi_psi_to_vp_to_chi (.app χ φ) (Pattern.totality defSym δ) (.app χ ψ))
    (tdef_syllogism h₁₃ h₁₄)

/-- `theorems-derived-rules-app.tex:82-84`:
`Γ ⊢ ⌊δ⌋ → (φ ↔ ψ)` implies `Γ ⊢ ⌊δ⌋ → (χ · φ ↔ χ · ψ)`. -/
theorem tdef_floordelta_iff_app_right {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {δ φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (.imp (Pattern.totality defSym δ) (φ.iff ψ))) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.totality defSym δ) ((χ.app φ).iff (χ.app ψ))) := by
  have h₃ := tdef_floordelta_imp_app_right (χ := χ)
    (tdef_syllogism h (tdef_of_prop (iff_imp_left φ ψ)))
  have h₅ := tdef_floordelta_imp_app_right (χ := χ)
    (tdef_syllogism h (tdef_of_prop (iff_imp_right φ ψ)))
  rw [Pattern.iff_def]
  exact tdef_rule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (Pattern.totality defSym δ)
      (.imp (.app χ φ) (.app χ ψ)) (.imp (.app χ ψ) (.app χ φ)))
    h₃ h₅

/-! ### Subsection 2.1.3.1: Equality (`theorems-derived-rules-equal.tex:1-103`) -/

/-- `theorems-derived-rules-equal.tex:5`:
`Γ ⊢ (φ =_def ψ) → (φ ↔ ψ)`. -/
theorem tdef_equal_imp_dnd {defSym : Sym} {Γ : Set (Pattern Sym V)} (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp (Pattern.definedEq defSym φ ψ) (φ.iff ψ)) := by
  rw [Pattern.definedEq_def]
  exact tdef_floor_elim (φ.iff ψ)

/-- `theorems-derived-rules-equal.tex:14`:
`Γ ⊢ φ ↔ ψ` if and only if `Γ ⊢ φ =_def ψ`. -/
theorem tdef_dnd_iff_equal {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V} :
    (tdefCalculus defSym).Provable Γ (φ.iff ψ) ↔
      (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ) := by
  rw [Pattern.definedEq_def]
  exact tdef_provable_iff_floor

/-- `theorems-derived-rules-equal.tex:23`: `Γ ⊢ φ =_def φ`. -/
theorem tdef_eq_refl {defSym : Sym} {Γ : Set (Pattern Sym V)} (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ φ) :=
  tdef_dnd_iff_equal.mp (tdef_of_prop (prop_sim_refl φ))

/-- `theorems-derived-rules-equal.tex:38`:
`Γ ⊢ φ =_def ψ` implies `Γ ⊢ ψ =_def φ`. -/
theorem tdef_eq_symm {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym ψ φ) :=
  tdef_dnd_iff_equal.mp (tdef_iff_symm (tdef_dnd_iff_equal.mpr h))

/-- `theorems-derived-rules-equal.tex:39-40`:
`Γ ⊢ φ =_def ψ` and `Γ ⊢ ψ =_def χ` imply `Γ ⊢ φ =_def χ`. -/
theorem tdef_eq_trans {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h₁ : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ))
    (h₂ : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym ψ χ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ χ) :=
  tdef_dnd_iff_equal.mp (tdef_iff_trans (tdef_dnd_iff_equal.mpr h₁) (tdef_dnd_iff_equal.mpr h₂))

/-- `theorems-derived-rules-equal.tex:49-50`:
`Γ ⊢ φ =_def ψ` implies `Γ ⊢ (¬φ) =_def (¬ψ)`. -/
theorem tdef_eq_cong_neg {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym (.neg φ) (.neg ψ)) :=
  tdef_dnd_iff_equal.mp (tdef_rule1 (prop_gamma_dnd_cong_neg φ ψ) (tdef_dnd_iff_equal.mpr h))

/-- `theorems-derived-rules-equal.tex:51-52`:
`Γ ⊢ φ =_def ψ` implies `Γ ⊢ (φ ∨ χ) =_def (ψ ∨ χ)`. -/
theorem tdef_eq_cong_or_left {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym (.or φ χ) (.or ψ χ)) :=
  tdef_dnd_iff_equal.mp (tdef_rule1 (prop_sim_pairs_or_left φ ψ χ) (tdef_dnd_iff_equal.mpr h))

/-- `theorems-derived-rules-equal.tex:53-54` (`\label{lemma-eq-cong-or-2}`, repaired from the
printed premise `Γ ⊢ ψ =_def ψ` to `Γ ⊢ φ =_def ψ`; see `README.md#formalization-notes` Item 2):
`Γ ⊢ φ =_def ψ` implies `Γ ⊢ (χ ∨ φ) =_def (χ ∨ ψ)`. -/
theorem tdef_eq_cong_or_right {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym (.or χ φ) (.or χ ψ)) :=
  tdef_dnd_iff_equal.mp (tdef_rule1 (prop_sim_pairs_or_right φ ψ χ) (tdef_dnd_iff_equal.mpr h))

/-- `theorems-derived-rules-equal.tex:55-56`:
`Γ ⊢ φ =_def ψ` implies `Γ ⊢ (φ ∧ χ) =_def (ψ ∧ χ)`. -/
theorem tdef_eq_cong_and_left {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym (.and φ χ) (.and ψ χ)) :=
  tdef_dnd_iff_equal.mp (tdef_rule1 (prop_sim_pairs_and_left φ ψ χ) (tdef_dnd_iff_equal.mpr h))

/-- `theorems-derived-rules-equal.tex:57-58` (`\label{lemma-eq-cong-and-2}`, repaired from the
printed premise `Γ ⊢ ψ =_def ψ` to `Γ ⊢ φ =_def ψ`; see `README.md#formalization-notes` Item 2):
`Γ ⊢ φ =_def ψ` implies `Γ ⊢ (χ ∧ φ) =_def (χ ∧ ψ)`. -/
theorem tdef_eq_cong_and_right {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym (.and χ φ) (.and χ ψ)) :=
  tdef_dnd_iff_equal.mp (tdef_rule1 (prop_sim_pairs_and_right φ ψ χ) (tdef_dnd_iff_equal.mpr h))

/-- `theorems-derived-rules-equal.tex:59-60`:
`Γ ⊢ φ =_def ψ` implies `Γ ⊢ (φ → χ) =_def (ψ → χ)`. -/
theorem tdef_eq_cong_imp_left {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym (.imp φ χ) (.imp ψ χ)) :=
  tdef_dnd_iff_equal.mp (tdef_rule1 (prop_sim_pairs_to_left φ ψ χ) (tdef_dnd_iff_equal.mpr h))

/-- `theorems-derived-rules-equal.tex:61-62`:
`Γ ⊢ φ =_def ψ` implies `Γ ⊢ (χ → φ) =_def (χ → ψ)`. -/
theorem tdef_eq_cong_imp_right {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym (.imp χ φ) (.imp χ ψ)) :=
  tdef_dnd_iff_equal.mp (tdef_rule1 (prop_sim_pairs_to_right φ ψ χ) (tdef_dnd_iff_equal.mpr h))

/-- `theorems-derived-rules-equal.tex:63-64`:
`Γ ⊢ φ =_def ψ` implies `Γ ⊢ (∀ x φ) =_def (∀ x ψ)`. -/
theorem tdef_eq_cong_forall {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V) {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym (.all x φ) (.all x ψ)) :=
  tdef_dnd_iff_equal.mp (tdef_vp_dnd_psi_forall x (tdef_dnd_iff_equal.mpr h))

/-- `theorems-derived-rules-equal.tex:65-66`:
`Γ ⊢ φ =_def ψ` implies `Γ ⊢ (∃ x φ) =_def (∃ x ψ)`. -/
theorem tdef_eq_cong_exists {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V) {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym (.ex x φ) (.ex x ψ)) :=
  tdef_dnd_iff_equal.mp (tdef_vp_dnd_psi_exists x (tdef_dnd_iff_equal.mpr h))

/-- `theorems-derived-rules-equal.tex:67-68`:
`Γ ⊢ φ =_def ψ` implies `Γ ⊢ (φ · χ) =_def (ψ · χ)`. -/
theorem tdef_eq_cong_app_left {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym (.app φ χ) (.app ψ χ)) :=
  tdef_dnd_iff_equal.mp (tdef_iff_compat_app_left (tdef_dnd_iff_equal.mpr h))

/-- `theorems-derived-rules-equal.tex:69-70`:
`Γ ⊢ φ =_def ψ` implies `Γ ⊢ (χ · φ) =_def (χ · ψ)`. -/
theorem tdef_eq_cong_app_right {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym (.app χ φ) (.app χ ψ)) :=
  tdef_dnd_iff_equal.mp (tdef_iff_compat_app_right (tdef_dnd_iff_equal.mpr h))

/-- `theorems-derived-rules-equal.tex:84-86`:
`Γ ⊢ (x =_def y) → (φ → ψ)` implies `Γ ⊢ (x =_def y) → (φ · χ → ψ · χ)`. -/
theorem tdef_xeqy_imp_app_left {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedEq defSym (.var x) (.var y)) (.imp φ ψ))) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedEq defSym (.var x) (.var y)) (.imp (.app φ χ) (.app ψ χ))) := by
  rw [Pattern.definedEq_def] at h ⊢
  exact tdef_floordelta_imp_app_left h

/-- `theorems-derived-rules-equal.tex:87-89`:
`Γ ⊢ (x =_def y) → (φ ↔ ψ)` implies `Γ ⊢ (x =_def y) → (φ · χ ↔ ψ · χ)`. -/
theorem tdef_xeqy_iff_app_left {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedEq defSym (.var x) (.var y)) (φ.iff ψ))) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedEq defSym (.var x) (.var y)) ((φ.app χ).iff (ψ.app χ))) := by
  rw [Pattern.definedEq_def] at h ⊢
  exact tdef_floordelta_iff_app_left h

/-- `theorems-derived-rules-equal.tex:90-92`:
`Γ ⊢ (x =_def y) → (φ → ψ)` implies `Γ ⊢ (x =_def y) → (χ · φ → χ · ψ)`. -/
theorem tdef_xeqy_imp_app_right {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedEq defSym (.var x) (.var y)) (.imp φ ψ))) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedEq defSym (.var x) (.var y)) (.imp (.app χ φ) (.app χ ψ))) := by
  rw [Pattern.definedEq_def] at h ⊢
  exact tdef_floordelta_imp_app_right h

/-- `theorems-derived-rules-equal.tex:93-95`:
`Γ ⊢ (x =_def y) → (φ ↔ ψ)` implies `Γ ⊢ (x =_def y) → (χ · φ ↔ χ · ψ)`. -/
theorem tdef_xeqy_iff_app_right {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ ψ χ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedEq defSym (.var x) (.var y)) (φ.iff ψ))) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedEq defSym (.var x) (.var y)) ((χ.app φ).iff (χ.app ψ))) := by
  rw [Pattern.definedEq_def] at h ⊢
  exact tdef_floordelta_iff_app_right h

/-! ### Subsection 2.1.5: Two Congruences (`congruence.tex:1-57`) -/

/-- `congruence.tex:6-22`: the relation `φ ~_Γ ψ` defined by
`Γ ⊢ φ ↔ ψ` in `𝒯_def` is a pattern congruence (`IsPatternCongruence`). -/
theorem tdef_cong_dnd {defSym : Sym} {Γ : Set (Pattern Sym V)} :
    IsPatternCongruence
      (fun φ ψ : Pattern Sym V ↦ (tdefCalculus defSym).Provable Γ (φ.iff ψ)) where
  neg h := tdef_rule1 (prop_gamma_dnd_cong_neg _ _) h
  imp_left h := tdef_rule1 (prop_sim_pairs_to_left _ _ _) h
  imp_right h := tdef_rule1 (prop_sim_pairs_to_right _ _ _) h
  and_left h := tdef_rule1 (prop_sim_pairs_and_left _ _ _) h
  and_right h := tdef_rule1 (prop_sim_pairs_and_right _ _ _) h
  or_left h := tdef_rule1 (prop_sim_pairs_or_left _ _ _) h
  or_right h := tdef_rule1 (prop_sim_pairs_or_right _ _ _) h
  app_left := tdef_iff_compat_app_left
  app_right := tdef_iff_compat_app_right
  all x {_ _} h := tdef_vp_dnd_psi_forall x h
  ex x {_ _} h := tdef_vp_dnd_psi_exists x h

/-- `congruence.tex:6-28`: the relation `φ ~_Γ ψ` defined by
`Γ ⊢ φ ↔ ψ` in `𝒯_def` is an equivalence relation. -/
theorem tdef_equiv_dnd {defSym : Sym} {Γ : Set (Pattern Sym V)} :
    Equivalence (fun φ ψ : Pattern Sym V ↦ (tdefCalculus defSym).Provable Γ (φ.iff ψ)) where
  refl φ := tdef_of_prop (prop_sim_refl φ)
  symm h := tdef_iff_symm h
  trans h₁ h₂ := tdef_iff_trans h₁ h₂

/-- `congruence.tex:6-28`: the relation `φ ~_Γ ψ` defined by
`Γ ⊢ φ ↔ ψ` in `𝒯_def` is both a pattern congruence and an equivalence relation. -/
theorem tdef_cong_and_equiv_dnd {defSym : Sym} {Γ : Set (Pattern Sym V)} :
    IsPatternCongruence
        (fun φ ψ : Pattern Sym V ↦ (tdefCalculus defSym).Provable Γ (φ.iff ψ)) ∧
      Equivalence (fun φ ψ : Pattern Sym V ↦ (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :=
  ⟨tdef_cong_dnd, tdef_equiv_dnd⟩

/-- `congruence.tex:34-50`: the relation `φ ~_Γ ψ` defined by
`Γ ⊢ φ =_def ψ` in `𝒯_def` is a pattern congruence (`IsPatternCongruence`). -/
theorem tdef_cong_eqdef {defSym : Sym} {Γ : Set (Pattern Sym V)} :
    IsPatternCongruence
      (fun φ ψ : Pattern Sym V ↦
        (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) where
  neg := tdef_eq_cong_neg
  imp_left := tdef_eq_cong_imp_left
  imp_right := tdef_eq_cong_imp_right
  and_left := tdef_eq_cong_and_left
  and_right := tdef_eq_cong_and_right
  or_left := tdef_eq_cong_or_left
  or_right := tdef_eq_cong_or_right
  app_left := tdef_eq_cong_app_left
  app_right := tdef_eq_cong_app_right
  all x {_ _} h := tdef_eq_cong_forall x h
  ex x {_ _} h := tdef_eq_cong_exists x h

/-- `congruence.tex:34-56`: the relation `φ ~_Γ ψ` defined by
`Γ ⊢ φ =_def ψ` in `𝒯_def` is an equivalence relation. -/
theorem tdef_equiv_eqdef {defSym : Sym} {Γ : Set (Pattern Sym V)} :
    Equivalence
      (fun φ ψ : Pattern Sym V ↦
        (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) where
  refl := tdef_eq_refl
  symm := tdef_eq_symm
  trans := tdef_eq_trans

/-- `congruence.tex:34-56`: the relation `φ ~_Γ ψ` defined by
`Γ ⊢ φ =_def ψ` in `𝒯_def` is both a pattern congruence and an equivalence relation. -/
theorem tdef_cong_and_equiv_eqdef {defSym : Sym} {Γ : Set (Pattern Sym V)} :
    IsPatternCongruence
        (fun φ ψ : Pattern Sym V ↦
          (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) ∧
      Equivalence
        (fun φ ψ : Pattern Sym V ↦
          (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :=
  ⟨tdef_cong_eqdef, tdef_equiv_eqdef⟩

/-! ### Subsection 2.1.6: Replacement Theorems (`thm-replacement.tex:1-43`) -/

/-- `thm-replacement.tex:7-14`: Replacement Theorem
for single-hole contexts `C` with respect to provable equivalence `↔` in `𝒯_def`. -/
theorem tdef_replacement_context_dnd {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (C : PatternContext Sym V) {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ ((C.fill φ).iff (C.fill ψ)) :=
  prelim_replacement_context tdef_cong_dnd C h

/-- `thm-replacement.tex:16-24`: Replacement Theorem for
replacing one or more occurrences of a subpattern `φ` in `χ`
(`hrep.isSubpattern : φ.IsSubpattern χ`) with `ψ` under provable equivalence `↔` in `𝒯_def`. -/
theorem tdef_replacement_dnd {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ θ : Pattern Sym V}
    (hrep : Pattern.ReplacesSome φ ψ χ θ)
    (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ (χ.iff θ) :=
  prelim_replacement_replacesSome tdef_cong_dnd (fun h₁ h₂ ↦ tdef_equiv_dnd.trans h₁ h₂) hrep h

/-- `thm-replacement.tex:26-33`: Replacement Theorem
for single-hole contexts `C` with respect to provable defined equality `=_def` in `𝒯_def`. -/
theorem tdef_replacement_context_eqdef {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (C : PatternContext Sym V) {φ ψ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym (C.fill φ) (C.fill ψ)) :=
  prelim_replacement_context tdef_cong_eqdef C h

/-- `thm-replacement.tex:35-43`: Replacement Theorem for
replacing one or more occurrences of a subpattern `φ` in `χ`
(`hrep.isSubpattern : φ.IsSubpattern χ`) with `ψ` under provable defined equality `=_def` in
`𝒯_def`. -/
theorem tdef_replacement_eqdef {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ χ θ : Pattern Sym V}
    (hrep : Pattern.ReplacesSome φ ψ χ θ)
    (h : (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ)) :
    (tdefCalculus defSym).Provable Γ (Pattern.definedEq defSym χ θ) :=
  prelim_replacement_replacesSome tdef_cong_eqdef
    (fun h₁ h₂ ↦ tdef_equiv_eqdef.trans h₁ h₂) hrep h

end TdefBasic

end Papers.arxiv_2506_13801
