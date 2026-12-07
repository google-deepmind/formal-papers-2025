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

public import Papers.arxiv_2506_13801.TdefBasic

/-!
# Substitution, Specification, and Quantifier Rules in `𝒯_def` (`arXiv:2506.13801v3`)

Formalizes the deferred free-variable quantifier rules of Section 2.1.2
(`theorems-derived-rules.tex:414-448`) and Sections 2.2.1–2.2.6 (*Theorems and derived rules in
`𝒯_def` - II*) of Laurenţiu Leuştean and Dafina Trufaş, *"Matching logic -- a new axiomatization"*
(`arXiv:2506.13801v3`), over the Hilbert proof system `𝒯_def` (`tdefCalculus`) for applicative
matching logic with definedness, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_13801.tdef_subf_one_occurrence`,
  `Papers.arxiv_2506_13801.tdef_subf_more_occurrences`,
  `Papers.arxiv_2506_13801.tdef_subf_eq_vars`,
  `Papers.arxiv_2506_13801.tdef_forall_imp_subf_of_notMem_boundVars`,
  `Papers.arxiv_2506_13801.tdef_forallxvp_to_subfxyvp`,
  `Papers.arxiv_2506_13801.tdef_subfxyvp_to_forallxvp`,
  `Papers.arxiv_2506_13801.tdef_forallxvp_dnd_subfxyvp`: Subsection 2.2.1 free-variable
  substitution of equal variables, bound-variable-free universal instantiation, and single-binder
  alpha-renaming (`theorems-Subf.tex:1-242`).
- `Papers.arxiv_2506_13801.tdef_bounded_substitution`: Subsection 2.2.2 Bounded Substitution
  Theorem `Γ ⊢ φ ↔ φ.subb x y` (`thm-bounded-substitution.tex:1-13`).
- `Papers.arxiv_2506_13801.tdef_imp_forall_imp_of_notMem_freeVars`,
  `Papers.arxiv_2506_13801.tdef_imp_forall_iff_of_notMem_freeVars`,
  `Papers.arxiv_2506_13801.tdef_imp_exists_imp_of_notMem_freeVars`,
  `Papers.arxiv_2506_13801.tdef_imp_exists_iff_of_notMem_freeVars`: Subsection 2.1.2 contextual
  quantifier derived rules under `z ∉ χ.freeVars` (`theorems-derived-rules.tex:414-448`).
- `Papers.arxiv_2506_13801.tdef_forall_imp_subf_of_ne`,
  `Papers.arxiv_2506_13801.tdef_forall_imp_subf_of_ne_of_notMem_vars`,
  `Papers.arxiv_2506_13801.tdef_universal_specification`,
  `Papers.arxiv_2506_13801.tdef_existential_specification`: Subsection 2.2.3 Universal and
  Existential Specification Theorems (`thm-universal-existential-spec.tex:1-137`).
- `Papers.arxiv_2506_13801.tdef_forall_quant_x` ..
  `Papers.arxiv_2506_13801.tdef_forallList_imp`: Subsection 2.2.4 further first-order theorems
  and quantifier derived rules (`theorems-derived-rules-fol-more.tex:1-195`).
- `Papers.arxiv_2506_13801.tdef_exists_ceil_imp_ceil_exists` ..
  `Papers.arxiv_2506_13801.tdef_forallList_eqdef_iff_floor_forallList_iff`: Subsection 2.2.5
  quantifier commutation with definedness `⌈·⌉`, totality `⌊·⌋`, and defined equality `=_def`
  (`theorems-derived-rules-def-more.tex:1-90`).
- `Papers.arxiv_2506_13801.tdef_propagation_exists_left`,
  `Papers.arxiv_2506_13801.tdef_propagation_exists_right`: Subsection 2.2.6 existential
  propagation across application under `x ∉ ψ.freeVars`
  (`theorems-derived-rules-app-more.tex:1-46`).

## Source correspondence

- `theorems-Subf.tex:1-242`: Subsection 2.2.1.
- `thm-bounded-substitution.tex:1-13`: Subsection 2.2.2.
- `theorems-derived-rules.tex:414-448`: deferred Subsection 2.1.2 rules.
- `thm-universal-existential-spec.tex:1-137`: Subsection 2.2.3.
- `theorems-derived-rules-fol-more.tex:1-195` (`\label{forall-quant-x-M}` ..
  `\label{forallxnvp-vp}`): Subsection 2.2.4.
- `theorems-derived-rules-def-more.tex:1-90` (`\label{existsxceilvp-to-ceilexistsxvp}` ..
  `\label{forallxnvpeqdefpsi-dnd-floorforallxnvpdndpsi}`): Subsection 2.2.5.
- `theorems-derived-rules-app-more.tex:1-46`: Subsection 2.2.6.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2506_13801

open MatchingLogic

section TdefSubstitution

variable {Sym : Type v} {V : Type u}

private theorem iff_imp_left (φ ψ : Pattern Sym V) :
    propGcCalculus.Provable ∅ (.imp (φ.iff ψ) (.imp φ ψ)) :=
  Pattern.iff_def φ ψ ▸ propGc_ax (.weakening_and (.imp φ ψ) (.imp ψ φ))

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

/-! ### Subsection 2.2.1: Free Substitution (`theorems-Subf.tex:1-242`) -/

private theorem tdef_subf_one_occurrence_at {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ ψ : Pattern Sym V} (hff : φ.FreeFor x y)
    (hrep : Pattern.ReplacesOneFreeVarAt x y φ ψ) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedEq defSym (.var x) (.var y)) (φ.iff ψ)) := by
  induction hrep with
  | var => exact tdef_equal_imp_dnd (.var x) (.var y)
  | neg _ ih =>
      exact tdef_syllogism (ih ((Pattern.freeFor_neg x y _).mp hff))
        (tdef_of_prop (prop_vpdndpsi_neg _ _))
  | imp_left _ ih =>
      exact tdef_syllogism (ih ((Pattern.freeFor_imp x y _ _).mp hff).1)
        (tdef_of_prop (prop_vpdndpsi_to_r _ _ _))
  | imp_right _ ih =>
      exact tdef_syllogism (ih ((Pattern.freeFor_imp x y _ _).mp hff).2)
        (tdef_of_prop (prop_vpdndpsi_to_l _ _ _))
  | and_left _ ih =>
      exact tdef_syllogism (ih ((Pattern.freeFor_and x y _ _).mp hff).1)
        (tdef_of_prop (prop_vpdndpsi_si_r _ _ _))
  | and_right _ ih =>
      exact tdef_syllogism (ih ((Pattern.freeFor_and x y _ _).mp hff).2)
        (tdef_of_prop (prop_vpdndpsi_si_l _ _ _))
  | or_left _ ih =>
      exact tdef_syllogism (ih ((Pattern.freeFor_or x y _ _).mp hff).1)
        (tdef_of_prop (prop_vpdndpsi_sau_r _ _ _))
  | or_right _ ih =>
      exact tdef_syllogism (ih ((Pattern.freeFor_or x y _ _).mp hff).2)
        (tdef_of_prop (prop_vpdndpsi_sau_l _ _ _))
  | app_left _ ih =>
      exact tdef_xeqy_iff_app_left (ih ((Pattern.freeFor_app x y _ _).mp hff).1)
  | app_right _ ih =>
      exact tdef_xeqy_iff_app_right (ih ((Pattern.freeFor_app x y _ _).mp hff).2)
  | @all z χ δ hne hχ ih =>
      obtain ⟨hyz, hffχ⟩ := (Pattern.freeFor_all x y z χ).mp hff ⟨hχ.mem_freeVars, hne⟩
      have hz_eq : z ∉ (Pattern.definedEq defSym (.var x) (.var y)).vars := by
        simp [Ne.symm hne, Ne.symm hyz]
      exact tdef_imp_forall_iff_of_notMem_vars hz_eq (ih hffχ)
  | @ex z χ δ hne hχ ih =>
      obtain ⟨hyz, hffχ⟩ := (Pattern.freeFor_ex x y z χ).mp hff ⟨hχ.mem_freeVars, hne⟩
      have hz_eq : z ∉ (Pattern.definedEq defSym (.var x) (.var y)).vars := by
        simp [Ne.symm hne, Ne.symm hyz]
      exact tdef_imp_exists_iff_of_notMem_vars hz_eq (ih hffχ)

/-- Single-occurrence free substitution of equal variables in `𝒯_def`: if `φ.FreeFor x y` and `ψ`
is obtained from `φ` by reflexive single-occurrence replacement of free `x` with `y`, then
`Γ ⊢ (x =_def y) → (φ ↔ ψ)` (`theorems-Subf.tex:3-13`). -/
theorem tdef_subf_one_occurrence {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ ψ : Pattern Sym V} (hff : φ.FreeFor x y)
    (hrep : Pattern.ReplacesOneFreeVar x y φ ψ) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedEq defSym (.var x) (.var y)) (φ.iff ψ)) := by
  rcases Pattern.replacesOneFreeVar_iff.mp hrep with ⟨_, hψ⟩ | hrep
  · subst ψ
    exact tdef_rule1
      (prop_vp_implies_psi_to_vp (φ.iff φ) (Pattern.definedEq defSym (.var x) (.var y)))
      (tdef_of_prop (prop_sim_refl φ))
  · exact tdef_subf_one_occurrence_at hff hrep

/-- Multi-occurrence free substitution of equal variables in `𝒯_def`: if `φ.FreeFor x y` and `ψ`
is obtained from `φ` by reflexive multi-occurrence replacement of free `x` with `y`, then
`Γ ⊢ (x =_def y) → (φ ↔ ψ)` (`theorems-Subf.tex:109-119`). -/
theorem tdef_subf_more_occurrences {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ ψ : Pattern Sym V} (hff : φ.FreeFor x y)
    (hrep : Pattern.ReplacesFreeVars x y φ ψ) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedEq defSym (.var x) (.var y)) (φ.iff ψ)) :=
  Pattern.ReplacesFreeVars.induction_freeFor
    (P := fun α β ↦ (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedEq defSym (.var x) (.var y)) (α.iff β)))
    (fun α _ _ ↦ tdef_rule1
      (prop_vp_implies_psi_to_vp (α.iff α) (Pattern.definedEq defSym (.var x) (.var y)))
      (tdef_of_prop (prop_sim_refl α)))
    (fun hα hs ↦ tdef_subf_one_occurrence_at hα hs)
    (fun h₁ h₂ ↦ tdef_rule2
      (prop_imp_iff_trans (Pattern.definedEq defSym (.var x) (.var y)) _ _ _) h₁ h₂)
    hff hrep

/-- Capture-avoiding free substitution of equal variables in `𝒯_def`: if `φ.FreeFor x y`, then
`Γ ⊢ (x =_def y) → (φ ↔ φ.subf x y)` (`theorems-Subf.tex:138-145`). -/
theorem tdef_subf_eq_vars {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ : Pattern Sym V} (hff : φ.FreeFor x y) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedEq defSym (.var x) (.var y)) (φ.iff (φ.subf x y))) :=
  tdef_subf_more_occurrences hff (Pattern.replacesFreeVars_subf x y φ)

/-- Universal instantiation for distinct variables when `x` does not occur bound in `φ` and
`φ.FreeFor x y`: `Γ ⊢ (∀ x, φ) → φ.subf x y` in `𝒯_def` (`theorems-Subf.tex:150-160`). -/
theorem tdef_forall_imp_subf_of_notMem_boundVars {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x y : V} {φ : Pattern Sym V} (hne : x ≠ y) (hxb : x ∉ φ.boundVars) (hff : φ.FreeFor x y) :
    (tdefCalculus defSym).Provable Γ (.imp (.all x φ) (φ.subf x y)) := by
  let eqxy := Pattern.definedEq defSym (.var x) (.var y)
  let ψ := φ.subf x y
  have hxψ : x ∉ (Pattern.neg ψ).vars := by
    simpa using prelim_subf_notMem_vars hne hxb
  have h₁ := tdef_subf_eq_vars (defSym := defSym) (Γ := Γ) hff
  have h₂ := tdef_syllogism h₁ (tdef_of_prop (iff_imp_left φ ψ))
  have h₃ := tdef_rule1 (prop_vp_to_psi_to_chi_psi_to_vp_to_chi eqxy φ ψ) h₂
  have h₅ := tdef_syllogism h₃ (tdef_of_prop (prop_contraposition eqxy ψ))
  have h₆ := tdef_vp_ra_psi_ra_chi_forall x h₅
  have h₈ := tdef_syllogism h₆
    (tdef_of_prop (prop_contraposition (.all x (.neg ψ)) (.all x (.neg eqxy))))
  have h₉ := tdef_rule1
    (prop_vp_to_psi_to_chi_psi_to_vp_to_chi (.all x φ)
      (.neg (.all x (.neg eqxy))) (.neg (.all x (.neg ψ))))
    h₈
  have h₁₁ := tdef_syllogism (tdef_ax (.axiom_exists_1 x eqxy)) h₉
  have h₁₃ := tdef_mp (tdef_ax (.m3 x y hne.symm)) h₁₁
  have h₁₅ := tdef_contrapos (tdef_ax (defSym := defSym) (Γ := Γ) (.m2 x (.neg ψ) hxψ))
  have h₁₇ := tdef_syllogism h₁₅ (tdef_of_prop (prop_negnegvp_vp ψ))
  exact tdef_syllogism h₁₃ h₁₇

/-- Forward single-binder alpha-renaming for `∀` in `𝒯_def`: if `x ∉ φ.boundVars` and
`y ∉ φ.vars`, then `Γ ⊢ (∀ x, φ) → ∀ y, φ.subf x y` (`theorems-Subf.tex:194-202`). -/
theorem tdef_forallxvp_to_subfxyvp {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ : Pattern Sym V} (hxb : x ∉ φ.boundVars) (hy : y ∉ φ.vars) :
    (tdefCalculus defSym).Provable Γ (.imp (.all x φ) (.all y (φ.subf x y))) := by
  by_cases hxy : x = y
  · subst y
    rw [Pattern.subf_self]
    exact tdef_of_prop (prop_vp_to_vp (.all x φ))
  · have h₁ := tdef_forall_imp_subf_of_notMem_boundVars (defSym := defSym) (Γ := Γ)
      hxy hxb (prelim_freeFor_of_notMem_vars x hy)
    have h₂ := tdef_vp_ra_psi_forall y h₁
    have hy_all : y ∉ (Pattern.all x φ).vars := by simp [Ne.symm hxy, hy]
    exact tdef_syllogism (tdef_ax (.m2 y (.all x φ) hy_all)) h₂

/-- Converse single-binder alpha-renaming for `∀` in `𝒯_def`: if `x ∉ φ.boundVars` and
`y ∉ φ.vars`, then `Γ ⊢ (∀ y, φ.subf x y) → ∀ x, φ` (`theorems-Subf.tex:194-204`). -/
theorem tdef_subfxyvp_to_forallxvp {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ : Pattern Sym V} (hxb : x ∉ φ.boundVars) (hy : y ∉ φ.vars) :
    (tdefCalculus defSym).Provable Γ (.imp (.all y (φ.subf x y)) (.all x φ)) := by
  by_cases hxy : x = y
  · subst y
    rw [Pattern.subf_self]
    exact tdef_of_prop (prop_vp_to_vp (.all x φ))
  · have hyb_subf : y ∉ (φ.subf x y).boundVars :=
      prelim_subf_notMem_boundVars (Pattern.notMem_boundVars_of_notMem_vars hy)
    have hx_subf : x ∉ (φ.subf x y).vars := prelim_subf_notMem_vars hxy hxb
    have h := tdef_forallxvp_to_subfxyvp (defSym := defSym) (Γ := Γ) hyb_subf hx_subf
    rwa [prelim_subf_inv_of_notMem_vars x hy] at h

/-- Single-binder alpha-renaming equivalence for `∀` in `𝒯_def`: if `x ∉ φ.boundVars` and
`y ∉ φ.vars`, then `Γ ⊢ (∀ x, φ) ↔ ∀ y, φ.subf x y` (`theorems-Subf.tex:194-207`). -/
theorem tdef_forallxvp_dnd_subfxyvp {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ : Pattern Sym V} (hxb : x ∉ φ.boundVars) (hy : y ∉ φ.vars) :
    (tdefCalculus defSym).Provable Γ ((Pattern.all x φ).iff (.all y (φ.subf x y))) :=
  tdef_iff_intro (tdef_forallxvp_to_subfxyvp hxb hy) (tdef_subfxyvp_to_forallxvp hxb hy)

private theorem tdef_existsxvp_dnd_subfxyvp {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ : Pattern Sym V} (hxb : x ∉ φ.boundVars) (hy : y ∉ φ.vars) :
    (tdefCalculus defSym).Provable Γ ((Pattern.ex x φ).iff (.ex y (φ.subf x y))) := by
  have hxb_neg : x ∉ φ.neg.boundVars := by simpa using hxb
  have hy_neg : y ∉ φ.neg.vars := by simpa using hy
  have hall : (tdefCalculus defSym).Provable Γ
      ((Pattern.all x (.neg φ)).iff (.all y (.neg (φ.subf x y)))) := by
    simpa using tdef_forallxvp_dnd_subfxyvp (defSym := defSym) (Γ := Γ) hxb_neg hy_neg
  exact tdef_iff_trans (tdef_existsxvp_dnd_negforallxngvp x φ)
    (tdef_iff_trans (tdef_cong_dnd.neg hall)
      (tdef_iff_symm (tdef_existsxvp_dnd_negforallxngvp y (φ.subf x y))))

/-! ### Subsection 2.2.2: Bounded Substitution Theorem (`thm-bounded-substitution.tex:1-13`) -/

/-- Bounded Substitution Theorem in `𝒯_def`: over an infinite variable supply `V`, whenever
`y ∉ φ.vars`, `Γ ⊢ φ ↔ φ.subb x y` (`thm-bounded-substitution.tex:3-8`). -/
theorem tdef_bounded_substitution [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {φ : Pattern Sym V} (x : V) {y : V} (hy : y ∉ φ.vars) :
    (tdefCalculus defSym).Provable Γ (φ.iff (φ.subb x y)) :=
  prelim_congruence_subb tdef_cong_dnd tdef_equiv_dnd.refl
    (fun h₁ h₂ ↦ tdef_equiv_dnd.trans h₁ h₂)
    (fun _ _ _ _ hxb hz ↦ tdef_forallxvp_dnd_subfxyvp hxb hz)
    (fun _ _ _ _ hxb hz ↦ tdef_existsxvp_dnd_subfxyvp hxb hz)
    φ x y hy

/-! ### Deferred Subsection 2.1.2 `-NFV` Rules (`theorems-derived-rules.tex:414-448`) -/

private theorem tdef_lift_imp_of_notMem_freeVars [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} {z : V} {χ α β : Pattern Sym V} (hz : z ∉ χ.freeVars)
    (hstep : ∀ {δ : Pattern Sym V}, z ∉ δ.vars →
      (tdefCalculus defSym).Provable Γ (.imp δ α) →
      (tdefCalculus defSym).Provable Γ (.imp δ β))
    (h : (tdefCalculus defSym).Provable Γ (.imp χ α)) :
    (tdefCalculus defSym).Provable Γ (.imp χ β) := by
  obtain ⟨y, hyχ, hyz⟩ := Pattern.exists_fresh_for_pattern χ {z} (Set.finite_singleton z)
  have hzy : z ≠ y := fun hEq ↦ hyz (hEq ▸ Set.mem_singleton z)
  let δ := χ.subb z y
  have hzδ : z ∉ δ.vars := prelim_notMem_vars_subb hzy hz
  have h₂ : (tdefCalculus defSym).Provable Γ (χ.iff δ) := tdef_bounded_substitution z hyχ
  have h₃ := tdef_replacement_dnd (.imp_left (χ₂ := α) .here) h₂
  have h₄ := tdef_rule2 (prop_vpdndpsi_imp_vp_to_psi (.imp χ α) (.imp δ α)) h₃ h
  have h₅ := hstep hzδ h₄
  have h₆ := tdef_replacement_dnd (.imp_left (χ₂ := β) .here) h₂
  exact tdef_rule2 (prop_vpdndpsi_imp_psi_to_vp (.imp χ β) (.imp δ β)) h₆ h₅

/-- Contextual universal monotonicity under `z ∉ χ.freeVars` in `𝒯_def`: over an infinite variable
supply `V`, `Γ ⊢ χ → (φ → ψ)` implies `Γ ⊢ χ → (∀ z, φ → ∀ z, ψ)`
(`theorems-derived-rules.tex:414-418`). -/
theorem tdef_imp_forall_imp_of_notMem_freeVars [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} {z : V} {χ φ ψ : Pattern Sym V} (hz : z ∉ χ.freeVars)
    (h : (tdefCalculus defSym).Provable Γ (.imp χ (.imp φ ψ))) :
    (tdefCalculus defSym).Provable Γ (.imp χ (.imp (.all z φ) (.all z ψ))) :=
  tdef_lift_imp_of_notMem_freeVars hz (fun hzδ ↦ tdef_imp_forall_imp_of_notMem_vars hzδ) h

/-- Contextual universal `↔`-congruence under `z ∉ χ.freeVars` in `𝒯_def`: over an infinite
variable supply `V`, `Γ ⊢ χ → (φ ↔ ψ)` implies `Γ ⊢ χ → ((∀ z, φ) ↔ (∀ z, ψ))`
(`theorems-derived-rules.tex:414-420`). -/
theorem tdef_imp_forall_iff_of_notMem_freeVars [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} {z : V} {χ φ ψ : Pattern Sym V} (hz : z ∉ χ.freeVars)
    (h : (tdefCalculus defSym).Provable Γ (.imp χ (φ.iff ψ))) :
    (tdefCalculus defSym).Provable Γ (.imp χ ((Pattern.all z φ).iff (.all z ψ))) :=
  tdef_lift_imp_of_notMem_freeVars hz (fun hzδ ↦ tdef_imp_forall_iff_of_notMem_vars hzδ) h

/-- Contextual existential monotonicity under `z ∉ χ.freeVars` in `𝒯_def`: over an infinite
variable supply `V`, `Γ ⊢ χ → (φ → ψ)` implies `Γ ⊢ χ → (∃ z, φ → ∃ z, ψ)`
(`theorems-derived-rules.tex:414-422`). -/
theorem tdef_imp_exists_imp_of_notMem_freeVars [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} {z : V} {χ φ ψ : Pattern Sym V} (hz : z ∉ χ.freeVars)
    (h : (tdefCalculus defSym).Provable Γ (.imp χ (.imp φ ψ))) :
    (tdefCalculus defSym).Provable Γ (.imp χ (.imp (.ex z φ) (.ex z ψ))) :=
  tdef_lift_imp_of_notMem_freeVars hz (fun hzδ ↦ tdef_imp_exists_imp_of_notMem_vars hzδ) h

/-- Contextual existential `↔`-congruence under `z ∉ χ.freeVars` in `𝒯_def`: over an infinite
variable supply `V`, `Γ ⊢ χ → (φ ↔ ψ)` implies `Γ ⊢ χ → ((∃ z, φ) ↔ (∃ z, ψ))`
(`theorems-derived-rules.tex:414-425`). -/
theorem tdef_imp_exists_iff_of_notMem_freeVars [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} {z : V} {χ φ ψ : Pattern Sym V} (hz : z ∉ χ.freeVars)
    (h : (tdefCalculus defSym).Provable Γ (.imp χ (φ.iff ψ))) :
    (tdefCalculus defSym).Provable Γ (.imp χ ((Pattern.ex z φ).iff (.ex z ψ))) :=
  tdef_lift_imp_of_notMem_freeVars hz (fun hzδ ↦ tdef_imp_exists_iff_of_notMem_vars hzδ) h

/-! ### Subsection 2.2.3: Universal and Existential Specification
(`thm-universal-existential-spec.tex:1-137`) -/

/-- Universal instantiation for distinct variables `x ≠ y` in `𝒯_def`: over an infinite variable
supply `V`, if `φ.FreeFor x y`, then `Γ ⊢ (∀ x, φ) → φ.subf x y`
(`thm-universal-existential-spec.tex:3-10`). -/
theorem tdef_forall_imp_subf_of_ne [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x y : V} {φ : Pattern Sym V} (hne : x ≠ y) (hff : φ.FreeFor x y) :
    (tdefCalculus defSym).Provable Γ (.imp (.all x φ) (φ.subf x y)) := by
  obtain ⟨z, hzφ, hz_xy⟩ := Pattern.exists_fresh_for_pattern φ {x, y} (by simp)
  have hxz : x ≠ z := fun h ↦ hz_xy (by simp [h])
  have h_u1 : (tdefCalculus defSym).Provable Γ (φ.iff (φ.subb x z)) :=
    tdef_bounded_substitution x hzφ
  have h_u2 := tdef_vp_dnd_psi_forall x h_u1
  have h_u3 := tdef_forall_imp_subf_of_notMem_boundVars (defSym := defSym) (Γ := Γ) hne
    (prelim_notMem_boundVars_subb hxz) (prelim_freeFor_subb z hff)
  have h_u4 : (tdefCalculus defSym).Provable Γ (((φ.subb x z).subf x y).iff (φ.subf x y)) := by
    have h := tdef_bounded_substitution (defSym := defSym) (Γ := Γ) z
      (prelim_notMem_vars_subf_subb (φ := φ) hne hxz)
    rwa [prelim_subb_subf_subb_of_notMem_vars x y hzφ] at h
  exact tdef_syllogism (tdef_iff_mp h_u2) (tdef_syllogism h_u3 (tdef_iff_mp h_u4))

/-- Universal instantiation onto a fresh variable `y ∉ φ.vars` with `x ≠ y` in `𝒯_def`: over an
infinite variable supply `V`, `Γ ⊢ (∀ x, φ) → φ.subf x y`
(`thm-universal-existential-spec.tex:63-70`). -/
theorem tdef_forall_imp_subf_of_ne_of_notMem_vars [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} {x y : V} {φ : Pattern Sym V} (hne : x ≠ y) (hy : y ∉ φ.vars) :
    (tdefCalculus defSym).Provable Γ (.imp (.all x φ) (φ.subf x y)) :=
  tdef_forall_imp_subf_of_ne hne (prelim_freeFor_of_notMem_vars x hy)

/-- Universal Specification in `𝒯_def`: over an infinite variable supply `V`, whenever
`φ.FreeFor x y`, `Γ ⊢ (∀ x, φ) → φ.subf x y` (`thm-universal-existential-spec.tex:75-82`). -/
theorem tdef_universal_specification [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x y : V} {φ : Pattern Sym V} (hff : φ.FreeFor x y) :
    (tdefCalculus defSym).Provable Γ (.imp (.all x φ) (φ.subf x y)) := by
  obtain ⟨z, hzφ, hz_xy⟩ := Pattern.exists_fresh_for_pattern φ {x, y} (by simp)
  have hxz : x ≠ z := fun h ↦ hz_xy (by simp [h])
  have hzy : z ≠ y := fun h ↦ hz_xy (by simp [h])
  have h₁ := tdef_forall_imp_subf_of_ne_of_notMem_vars (defSym := defSym) (Γ := Γ) hxz hzφ
  have h₂ := tdef_vp_ra_psi_forall z h₁
  have hz_all : z ∉ (Pattern.all x φ).vars := by simp [Ne.symm hxz, hzφ]
  have h₄ := tdef_syllogism (tdef_ax (.m2 z (.all x φ) hz_all)) h₂
  have h₅ := tdef_forall_imp_subf_of_ne (defSym := defSym) (Γ := Γ) hzy
    (prelim_freeFor_subf_of_notMem_vars hzφ hff)
  rw [prelim_subf_subf_of_notMem_vars x y hzφ] at h₅
  exact tdef_syllogism h₄ h₅

/-- Existential Specification in `𝒯_def`: over an infinite variable supply `V`, whenever
`φ.FreeFor x y`, `Γ ⊢ φ.subf x y → ∃ x, φ` (`thm-universal-existential-spec.tex:114-121`). -/
theorem tdef_existential_specification [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x y : V} {φ : Pattern Sym V} (hff : φ.FreeFor x y) :
    (tdefCalculus defSym).Provable Γ (.imp (φ.subf x y) (.ex x φ)) := by
  have hff_neg : φ.neg.FreeFor x y := (Pattern.freeFor_neg x y φ).mpr hff
  have h₂ : (tdefCalculus defSym).Provable Γ (.imp (.all x (.neg φ)) (.neg (φ.subf x y))) := by
    simpa using tdef_universal_specification (defSym := defSym) (Γ := Γ) hff_neg
  have h₅ := tdef_syllogism (tdef_of_prop (prop_dni (φ.subf x y))) (tdef_contrapos h₂)
  exact tdef_syllogism h₅ (tdef_ax (.axiom_exists_2 x φ))

/-! ### Subsection 2.2.4: More First-Order (`theorems-derived-rules-fol-more.tex:1-195`) -/

/-- Self-instantiation of universal quantification in `𝒯_def` over an infinite variable supply `V`:
`Γ ⊢ (∀ x, φ) → φ` (`theorems-derived-rules-fol-more.tex:5-7`). -/
theorem tdef_forall_quant_x [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (x : V) (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp (.all x φ) φ) := by
  have h := tdef_universal_specification (defSym := defSym) (Γ := Γ) (prelim_freeFor_self x φ)
  rwa [Pattern.subf_self] at h

/-- Self-introduction of existential quantification in `𝒯_def` over an infinite variable supply
`V`: `Γ ⊢ φ → ∃ x, φ` (`theorems-derived-rules-fol-more.tex:5-8`). -/
theorem tdef_exists_quant_x [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (x : V) (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp φ (.ex x φ)) := by
  have h := tdef_existential_specification (defSym := defSym) (Γ := Γ) (prelim_freeFor_self x φ)
  rwa [Pattern.subf_self] at h

/-- Universal quantification implies existential quantification in `𝒯_def` over an infinite
variable supply `V`: `Γ ⊢ (∀ x, φ) → ∃ x, φ` (`theorems-derived-rules-fol-more.tex:5-10`). -/
theorem tdef_forall_vp_to_exists_vp [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (x : V) (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp (.all x φ) (.ex x φ)) :=
  tdef_syllogism (tdef_forall_quant_x x φ) (tdef_exists_quant_x x φ)

/-- Vacuous universal quantification equivalence in `𝒯_def`: over an infinite variable supply `V`,
if `x ∉ φ.freeVars`, then `Γ ⊢ φ ↔ ∀ x, φ` (`theorems-derived-rules-fol-more.tex:30-32`). -/
theorem tdef_vp_dnd_forall_vp [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x : V} {φ : Pattern Sym V} (hx : x ∉ φ.freeVars) :
    (tdefCalculus defSym).Provable Γ (φ.iff (.all x φ)) := by
  obtain ⟨y, hyφ, hyx⟩ := Pattern.exists_fresh_for_pattern φ {x} (Set.finite_singleton x)
  have hxy : x ≠ y := fun h ↦ hyx (h ▸ Set.mem_singleton x)
  have h₁ := tdef_forall_quant_x (defSym := defSym) (Γ := Γ) x φ
  have h₂ := tdef_bounded_substitution (defSym := defSym) (Γ := Γ) x hyφ
  have h₄ := tdef_vp_ra_psi_forall x (tdef_iff_mpr h₂)
  have h₅ := tdef_ax (defSym := defSym) (Γ := Γ)
    (.m2 x (φ.subb x y) (prelim_notMem_vars_subb hxy hx))
  have h₈ := tdef_syllogism (tdef_iff_mp h₂) (tdef_syllogism h₅ h₄)
  exact tdef_iff_intro h₈ h₁

/-- Vacuous existential quantification equivalence in `𝒯_def`: over an infinite variable supply
`V`, if `x ∉ φ.freeVars`, then `Γ ⊢ φ ↔ ∃ x, φ` (`theorems-derived-rules-fol-more.tex:30-34`). -/
theorem tdef_vp_dnd_exists_vp [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x : V} {φ : Pattern Sym V} (hx : x ∉ φ.freeVars) :
    (tdefCalculus defSym).Provable Γ (φ.iff (.ex x φ)) := by
  have hx_neg : x ∉ φ.neg.freeVars := by simpa using hx
  have h₁ := tdef_iff_symm (tdef_vp_dnd_forall_vp (defSym := defSym) (Γ := Γ) hx_neg)
  have h₄ := tdef_iff_trans (tdef_cong_dnd.neg h₁) (tdef_of_prop (prop_negnegvp_dnd_vp φ))
  exact tdef_iff_symm (tdef_iff_trans (tdef_existsxvp_dnd_negforallxngvp x φ) h₄)

/-- Distribution of `∀ x` into the consequent when `x ∉ φ.freeVars` in `𝒯_def`: over an infinite
variable supply `V`, `Γ ⊢ (∀ x, (φ → ψ)) → (φ → ∀ x, ψ)`
(`theorems-derived-rules-fol-more.tex:65-70`). -/
theorem tdef_forall_imp_to_imp_forall [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x : V} {φ ψ : Pattern Sym V} (hx : x ∉ φ.freeVars) :
    (tdefCalculus defSym).Provable Γ (.imp (.all x (.imp φ ψ)) (.imp φ (.all x ψ))) := by
  have h₂ := tdef_iff_mp (tdef_vp_dnd_forall_vp (defSym := defSym) (Γ := Γ) hx)
  have h₃ := tdef_rule1 (prop_vp_to_psi_imp_psi_to_chi_tto_vp_to_chi φ (.all x φ) (.all x ψ)) h₂
  exact tdef_syllogism (tdef_ax (.m1 x φ ψ)) h₃

/-- Derived `∀`-quantifier rule in `𝒯_def`: over an infinite variable supply `V`, if
`x ∉ φ.freeVars` and `Γ ⊢ φ → ψ`, then `Γ ⊢ φ → ∀ x, ψ`
(`theorems-derived-rules-fol-more.tex:82-88`). -/
theorem tdef_forall_quant_rule [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x : V} {φ ψ : Pattern Sym V} (hx : x ∉ φ.freeVars)
    (h : (tdefCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ (.imp φ (.all x ψ)) :=
  tdef_mp (tdef_gen x h) (tdef_forall_imp_to_imp_forall hx)

/-- Derived `∃`-quantifier rule in `𝒯_def`: over an infinite variable supply `V`, if
`x ∉ ψ.freeVars` and `Γ ⊢ φ → ψ`, then `Γ ⊢ (∃ x, φ) → ψ`
(`theorems-derived-rules-fol-more.tex:100-106`). -/
theorem tdef_exists_quant_rule [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x : V} {φ ψ : Pattern Sym V} (hx : x ∉ ψ.freeVars)
    (h : (tdefCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ (.imp (.ex x φ) ψ) := by
  have hx_neg : x ∉ ψ.neg.freeVars := by simpa using hx
  have h₃ := tdef_forall_quant_rule hx_neg (tdef_contrapos h)
  have h₆ := tdef_syllogism (tdef_contrapos h₃) (tdef_of_prop (prop_negnegvp_vp ψ))
  exact tdef_syllogism (tdef_ax (.axiom_exists_1 x φ)) h₆

/-- Extracting an `x`-free conjunct from `∃ x` in `𝒯_def`: over an infinite variable supply `V`, if
`x ∉ φ.freeVars`, then `Γ ⊢ (∃ x, (φ ∧ ψ)) → φ ∧ ∃ x, ψ`
(`theorems-derived-rules-fol-more.tex:124-126`). -/
theorem tdef_exists_and_imp_and_exists [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x : V} {φ ψ : Pattern Sym V} (hx : x ∉ φ.freeVars) :
    (tdefCalculus defSym).Provable Γ (.imp (.ex x (.and φ ψ)) (.and φ (.ex x ψ))) := by
  have h₃ := tdef_rule2 (defSym := defSym) (Γ := Γ)
    (prop_psi_to_vp_chi_to_gamma_vp_si_chi_to_psi_si_gamma φ φ ψ (.ex x ψ))
    (tdef_of_prop (prop_vp_to_vp φ)) (tdef_exists_quant_x x ψ)
  have hx_rhs : x ∉ (Pattern.and φ (.ex x ψ)).freeVars := by simp [hx]
  exact tdef_exists_quant_rule hx_rhs h₃

/-- Pushing an `x`-free conjunct inside `∃ x` in `𝒯_def`: over an infinite variable supply `V`, if
`x ∉ φ.freeVars`, then `Γ ⊢ φ ∧ (∃ x, ψ) → ∃ x, (φ ∧ ψ)`
(`theorems-derived-rules-fol-more.tex:124-128`). -/
theorem tdef_and_exists_imp_exists_and [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x : V} {φ ψ : Pattern Sym V} (hx : x ∉ φ.freeVars) :
    (tdefCalculus defSym).Provable Γ (.imp (.and φ (.ex x ψ)) (.ex x (.and φ ψ))) := by
  have h₂ := tdef_rule1 (defSym := defSym) (Γ := Γ)
    (prop_vp_si_psi_implies_chi_perm φ ψ (.ex x (.and φ ψ)))
    (tdef_exists_quant_x x (.and φ ψ))
  have hx_rhs : x ∉ (Pattern.imp φ (.ex x (.and φ ψ))).freeVars := by simp [hx]
  have h₄ := tdef_exists_quant_rule hx_rhs (tdef_exportation h₂)
  exact tdef_rule1 (prop_vp_si_psi_implies_chi_perm (.ex x ψ) φ (.ex x (.and φ ψ)))
    (tdef_importation h₄)

/-- Equivalence commuting `φ ∧ ·` with `∃ x` when `x ∉ φ.freeVars` in `𝒯_def`: over an infinite
variable supply `V`, `Γ ⊢ (φ ∧ ∃ x, ψ) ↔ ∃ x, (φ ∧ ψ)`
(`theorems-derived-rules-fol-more.tex:124-131`). -/
theorem tdef_and_exists_iff_exists_and [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x : V} {φ ψ : Pattern Sym V} (hx : x ∉ φ.freeVars) :
    (tdefCalculus defSym).Provable Γ ((φ.and (.ex x ψ)).iff (.ex x (.and φ ψ))) :=
  tdef_iff_intro (tdef_and_exists_imp_exists_and hx) (tdef_exists_and_imp_and_exists hx)

/-- Distribution of `∀ x (φ → ψ)` to `(∃ x, φ) → ψ` when `x ∉ ψ.freeVars` in `𝒯_def`: over an
infinite variable supply `V`, `Γ ⊢ (∀ x, (φ → ψ)) → ((∃ x, φ) → ψ)`
(`theorems-derived-rules-fol-more.tex:159-163`). -/
theorem tdef_forall_imp_to_exists_imp [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x : V} {φ ψ : Pattern Sym V} (hx : x ∉ ψ.freeVars) :
    (tdefCalculus defSym).Provable Γ (.imp (.all x (.imp φ ψ)) (.imp (.ex x φ) ψ)) := by
  have h₁ := tdef_rule1 (defSym := defSym) (Γ := Γ)
    (prop_vp_to_psi_to_chi_psi_to_vp_to_chi (.all x (.imp φ ψ)) φ ψ)
    (tdef_forall_quant_x x (.imp φ ψ))
  have hx_rhs : x ∉ (Pattern.imp (.all x (.imp φ ψ)) ψ).freeVars := by simp [hx]
  have h₂ := tdef_exists_quant_rule hx_rhs h₁
  exact tdef_rule1 (prop_vp_to_psi_to_chi_psi_to_vp_to_chi (.ex x φ) (.all x (.imp φ ψ)) ψ) h₂

/-- Iterated universal self-instantiation in `𝒯_def`: over an infinite variable supply `V`, for any
list of element variables `xs`, `Γ ⊢ Pattern.forallList xs φ → φ`
(`theorems-derived-rules-fol-more.tex:177-182`). -/
theorem tdef_forallList_imp [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (xs : List V) (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ (.imp (Pattern.forallList xs φ) φ) := by
  induction xs with
  | nil =>
      rw [Pattern.forallList_nil]
      exact tdef_of_prop (prop_vp_to_vp φ)
  | cons x xs ih =>
      rw [Pattern.forallList_cons]
      exact tdef_syllogism (tdef_forall_quant_x x (Pattern.forallList xs φ)) ih

/-! ### Subsection 2.2.5: Definedness, Totality, Equality
(`theorems-derived-rules-def-more.tex:1-90`) -/

/-- Forward commutation of `∃ x` with definedness `⌈·⌉` in `𝒯_def`: over an infinite variable
supply `V`, `Γ ⊢ (∃ x, ⌈φ⌉) → ⌈∃ x, φ⌉` (`theorems-derived-rules-def-more.tex:3-6`). -/
theorem tdef_exists_ceil_imp_ceil_exists [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (x : V) (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      (.imp (.ex x (Pattern.definedness defSym φ)) (Pattern.definedness defSym (.ex x φ))) := by
  have h₂ := tdef_imp_compat_ceil (tdef_exists_quant_x (defSym := defSym) (Γ := Γ) x φ)
  have hx : x ∉ (Pattern.definedness defSym (.ex x φ)).freeVars := by simp
  exact tdef_exists_quant_rule hx h₂

/-- Converse commutation of definedness `⌈·⌉` with `∃ x` in `𝒯_def`: `Γ ⊢ ⌈∃ x, φ⌉ → ∃ x, ⌈φ⌉`
(`theorems-derived-rules-def-more.tex:3-7`). -/
theorem tdef_ceil_exists_imp_exists_ceil {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (x : V) (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedness defSym (.ex x φ)) (.ex x (Pattern.definedness defSym φ))) := by
  rw [Pattern.definedness_def, Pattern.definedness_def]
  exact tdef_ax (.prop_ex_right x φ (.sym defSym) (by simp))

/-- Equivalence commuting `∃ x` with definedness `⌈·⌉` in `𝒯_def`: over an infinite variable supply
`V`, `Γ ⊢ (∃ x, ⌈φ⌉) ↔ ⌈∃ x, φ⌉` (`theorems-derived-rules-def-more.tex:3-8`). -/
theorem tdef_exists_ceil_iff_ceil_exists [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (x : V) (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.ex x (Pattern.definedness defSym φ)).iff
        (Pattern.definedness defSym (.ex x φ))) :=
  tdef_iff_intro (tdef_exists_ceil_imp_ceil_exists x φ) (tdef_ceil_exists_imp_exists_ceil x φ)

/-- Equivalence commuting `∀ x` with totality `⌊·⌋` in `𝒯_def`: over an infinite variable supply
`V`, `Γ ⊢ (∀ x, ⌊φ⌋) ↔ ⌊∀ x, φ⌋` (`theorems-derived-rules-def-more.tex:3-10`). -/
theorem tdef_forall_floor_iff_floor_forall [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    (x : V) (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.all x (Pattern.totality defSym φ)).iff (Pattern.totality defSym (.all x φ))) := by
  have h₁ : (tdefCalculus defSym).Provable Γ
      ((Pattern.neg (.ex x (Pattern.definedness defSym (.neg φ)))).iff
        (.all x (Pattern.totality defSym φ))) := by
    rw [Pattern.totality_def]
    exact tdef_negexistsxvp_dnd_forallxnegvp x (Pattern.definedness defSym (.neg φ))
  have h₃ := tdef_cong_dnd.neg
    (tdef_iff_symm (tdef_exists_ceil_iff_ceil_exists (defSym := defSym) (Γ := Γ) x (.neg φ)))
  have h₄ := tdef_iff_trans h₃ h₁
  have h₆ := tdef_iff_compat_ceil (tdef_negforallxvp_dnd_existsxnegvp (defSym := defSym) (Γ := Γ)
    x φ)
  have h₇ : (tdefCalculus defSym).Provable Γ
      ((Pattern.neg (Pattern.definedness defSym (.ex x (.neg φ)))).iff
        (Pattern.totality defSym (.all x φ))) := by
    rw [Pattern.totality_def]
    exact tdef_cong_dnd.neg (tdef_iff_symm h₆)
  exact tdef_iff_trans (tdef_iff_symm h₄) h₇

/-- Equivalence commuting iterated universal quantification `Pattern.forallList xs` with totality
`⌊·⌋` in `𝒯_def`: over an infinite variable supply `V`,
`Γ ⊢ Pattern.forallList xs ⌊φ⌋ ↔ ⌊Pattern.forallList xs φ⌋`
(`theorems-derived-rules-def-more.tex:51-57`). -/
theorem tdef_forallList_floor_iff_floor_forallList [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} (xs : List V) (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.forallList xs (Pattern.totality defSym φ)).iff
        (Pattern.totality defSym (Pattern.forallList xs φ))) := by
  induction xs with
  | nil =>
      rw [Pattern.forallList_nil, Pattern.forallList_nil]
      exact tdef_equiv_dnd.refl _
  | cons x xs ih =>
      rw [Pattern.forallList_cons, Pattern.forallList_cons]
      exact tdef_iff_trans (tdef_vp_dnd_psi_forall x ih)
        (tdef_forall_floor_iff_floor_forall x (Pattern.forallList xs φ))

/-- Equivalence rewriting universally quantified defined equality as totality of universally
quantified equivalence in `𝒯_def`: over an infinite variable supply `V`,
`Γ ⊢ Pattern.forallList xs (φ =_def ψ) ↔ ⌊Pattern.forallList xs (φ ↔ ψ)⌋`
(`theorems-derived-rules-def-more.tex:79-85`). -/
theorem tdef_forallList_eqdef_iff_floor_forallList_iff [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} (xs : List V) (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.forallList xs (Pattern.definedEq defSym φ ψ)).iff
        (Pattern.totality defSym (Pattern.forallList xs (φ.iff ψ)))) := by
  rw [Pattern.definedEq_def]
  exact tdef_forallList_floor_iff_floor_forallList xs (φ.iff ψ)

/-! ### Subsection 2.2.6: Application (`theorems-derived-rules-app-more.tex:1-46`) -/

/-- Left existential propagation across application under `x ∉ ψ.freeVars` in `𝒯_def`: over an
infinite variable supply `V`, `Γ ⊢ ((∃ x, φ) · ψ) → ∃ x, (φ · ψ)`
(`theorems-derived-rules-app-more.tex:5-9`). -/
theorem tdef_propagation_exists_left [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x : V} {φ ψ : Pattern Sym V} (hx : x ∉ ψ.freeVars) :
    (tdefCalculus defSym).Provable Γ (.imp (.app (.ex x φ) ψ) (.ex x (.app φ ψ))) := by
  obtain ⟨y, hyψ, hyx⟩ := Pattern.exists_fresh_for_pattern ψ {x} (Set.finite_singleton x)
  have hxy : x ≠ y := fun h ↦ hyx (h ▸ Set.mem_singleton x)
  let δ := ψ.subb x y
  have hxδ : x ∉ δ.vars := prelim_notMem_vars_subb hxy hx
  have h₁ := tdef_ax (defSym := defSym) (Γ := Γ) (.prop_ex_left x φ δ hxδ)
  have h₂ := tdef_bounded_substitution (defSym := defSym) (Γ := Γ) x hyψ
  have h₃ : (tdefCalculus defSym).Provable Γ
      ((Pattern.imp (.app (.ex x φ) ψ) (.ex x (.app φ ψ))).iff
        (.imp (.app (.ex x φ) δ) (.ex x (.app φ δ)))) :=
    tdef_replacement_dnd (.imp_both (.app_right .here) (.ex x (.app_right .here))) h₂
  exact tdef_rule2
    (prop_vpdndpsi_imp_psi_to_vp (.imp (.app (.ex x φ) ψ) (.ex x (.app φ ψ)))
      (.imp (.app (.ex x φ) δ) (.ex x (.app φ δ))))
    h₃ h₁

/-- Right existential propagation across application under `x ∉ ψ.freeVars` in `𝒯_def`: over an
infinite variable supply `V`, `Γ ⊢ (ψ · (∃ x, φ)) → ∃ x, (ψ · φ)`
(`theorems-derived-rules-app-more.tex:5-12`). -/
theorem tdef_propagation_exists_right [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {x : V} {φ ψ : Pattern Sym V} (hx : x ∉ ψ.freeVars) :
    (tdefCalculus defSym).Provable Γ (.imp (.app ψ (.ex x φ)) (.ex x (.app ψ φ))) := by
  obtain ⟨y, hyψ, hyx⟩ := Pattern.exists_fresh_for_pattern ψ {x} (Set.finite_singleton x)
  have hxy : x ≠ y := fun h ↦ hyx (h ▸ Set.mem_singleton x)
  let δ := ψ.subb x y
  have hxδ : x ∉ δ.vars := prelim_notMem_vars_subb hxy hx
  have h₁ := tdef_ax (defSym := defSym) (Γ := Γ) (.prop_ex_right x φ δ hxδ)
  have h₂ := tdef_bounded_substitution (defSym := defSym) (Γ := Γ) x hyψ
  have h₃ : (tdefCalculus defSym).Provable Γ
      ((Pattern.imp (.app ψ (.ex x φ)) (.ex x (.app ψ φ))).iff
        (.imp (.app δ (.ex x φ)) (.ex x (.app δ φ)))) :=
    tdef_replacement_dnd (.imp_both (.app_left .here) (.ex x (.app_left .here))) h₂
  exact tdef_rule2
    (prop_vpdndpsi_imp_psi_to_vp (.imp (.app ψ (.ex x φ)) (.ex x (.app ψ φ)))
      (.imp (.app δ (.ex x φ)) (.ex x (.app δ φ))))
    h₃ h₁

end TdefSubstitution

end Papers.arxiv_2506_13801
