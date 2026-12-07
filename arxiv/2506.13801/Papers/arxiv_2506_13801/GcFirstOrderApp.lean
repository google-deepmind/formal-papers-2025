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
public import Papers.arxiv_2506_13801.HDerivedRules

/-!
# First-Order and Application Rules in `𝒢ᶜ` and Equivalence `𝒢ᶜ ∼ ℋ` (`arXiv:2506.13801v3`)

Formalizes Chapter 1, Sections 1.1.2–1.1.7 and Section 1.2.2 of Laurenţiu Leuştean and Dafina
Trufaş, *"Matching logic -- a new axiomatization"* (`arXiv:2506.13801v3`), proving all first-order
and application theorems and derived rules of `𝒢ᶜ` (`gcCalculus`), the congruence and equivalence
properties of provable equivalence `Γ ⊢ φ ↔ ψ`, the context and subpattern replacement theorems,
the bounded substitution theorem, existential propagation under `x ∉ ψ.freeVars`, and the deductive
equivalence `𝒢ᶜ ∼ ℋ` (`gc_equiv_h`), all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_13801.gc_forall_quant_x`,
  `Papers.arxiv_2506_13801.gc_exists_quant_x`,
  `Papers.arxiv_2506_13801.gc_forall_vp_to_exists_vp`,
  `Papers.arxiv_2506_13801.gc_existsxvp_to_notforallxnotvp`,
  `Papers.arxiv_2506_13801.gc_forallxnegvp_to_negexistsxvp`,
  `Papers.arxiv_2506_13801.gc_existsxvp_to_psi_tto_forallx_vptopsi`: quantifier instantiation,
  duality implications, and prenex implication introduction in `𝒢ᶜ`.
- `Papers.arxiv_2506_13801.gc_vp_ra_psi_forall_vp_ra_forall_psi`,
  `Papers.arxiv_2506_13801.gc_vp_dnd_psi_forall_vp_dnd_forall_psi`,
  `Papers.arxiv_2506_13801.gc_vp_ra_psi_exists_vp_ra_exists_psi`,
  `Papers.arxiv_2506_13801.gc_vp_dnd_psi_exists_vp_dnd_exists_psi`: monotonicity and
  `↔`-compatibility of `∀` and `∃` in `𝒢ᶜ`.
- `Papers.arxiv_2506_13801.gc_forallxvp_to_notexistsxnotvp`,
  `Papers.arxiv_2506_13801.gc_forallxnegnegvpforall_dnd_negexistsxnegvp`,
  `Papers.arxiv_2506_13801.gc_axiom_forall_2_gc`,
  `Papers.arxiv_2506_13801.gc_vp_dnd_forall_vp`,
  `Papers.arxiv_2506_13801.gc_vp_dnd_exists_vp`: classical quantifier duality and vacuous
  quantification equivalences in `𝒢ᶜ`.
- `Papers.arxiv_2506_13801.gc_forallxvp_to_subfxyvp`,
  `Papers.arxiv_2506_13801.gc_subfxyvp_to_forallxvp`,
  `Papers.arxiv_2506_13801.gc_forallxvp_dnd_subfxyvp`: bound-variable α-renaming for `∀` in `𝒢ᶜ`.
- `Papers.arxiv_2506_13801.gc_rule_iff_compat_in_app`,
  `Papers.arxiv_2506_13801.gc_rule_iff_compat_in_app_left`,
  `Papers.arxiv_2506_13801.gc_rule_iff_compat_in_app_right`: compatibility of `↔` with
  application in `𝒢ᶜ`.
- `Papers.arxiv_2506_13801.gc_cong_dnd`, `Papers.arxiv_2506_13801.gc_equiv_dnd`,
  `Papers.arxiv_2506_13801.gc_cong_and_equiv_dnd`: pattern congruence and equivalence-relation
  structure of `fun φ ψ ↦ gcCalculus.Provable Γ (φ.iff ψ)`.
- `Papers.arxiv_2506_13801.gc_replacement_context`,
  `Papers.arxiv_2506_13801.gc_replacement`,
  `Papers.arxiv_2506_13801.gc_bounded_substitution`: replacement theorems and bounded
  substitution (`⊢ φ ↔ φ.subb x y`) in `𝒢ᶜ`.
- `Papers.arxiv_2506_13801.gc_propagation_exists_left`,
  `Papers.arxiv_2506_13801.gc_propagation_exists_right`: existential propagation across
  application under `x ∉ ψ.freeVars` in `𝒢ᶜ`.
- `Papers.arxiv_2506_13801.h_weaker_gc`, `Papers.arxiv_2506_13801.gc_equiv_h`: deductive
  inclusion `ℋ ≲ 𝒢ᶜ` and equivalence `𝒢ᶜ ∼ ℋ`.

## Source correspondence

- `appML-theorems-derived-rules.tex:1444-1664`.
- `appML-theorems-derived-rules-app.tex:1-41`.
- `appML-congruence.tex:1-30`: `gc_cong_dnd`, `gc_equiv_dnd`,
  `gc_cong_and_equiv_dnd`.
- `appML-replacement-thm.tex:1-25`: `gc_replacement_context`, `gc_replacement`.
- `appML-bounded-substitution-thm.tex:1-13`:
  `gc_bounded_substitution`.
- `appML-theorems-derived-rules-app-more.tex:1-46`: `gc_propagation_exists_left`,
  `gc_propagation_exists_right`.
- `Gc-equiv-H.tex:14-54,106-111`: `h_weaker_gc`,
  `gc_equiv_h`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2506_13801

open MatchingLogic

section FirstOrderConnectives

variable {Sym : Type v} {V : Type u}

/-- Self-instantiation of universal quantification in `𝒢ᶜ`: `⊢ (∀ x, φ) → φ`
(`appML-theorems-derived-rules.tex:1446`). -/
theorem gc_forall_quant_x {Γ : Set (Pattern Sym V)} (x : V) (φ : Pattern Sym V) :
    gcCalculus.Provable Γ (.imp (.all x φ) φ) := by
  have h := gc_ax (Γ := Γ) (.all_quantifier x x φ (prelim_freeFor_self x φ))
  rwa [Pattern.subf_self] at h

/-- Self-introduction of existential quantification in `𝒢ᶜ`: `⊢ φ → ∃ x, φ`
(`appML-theorems-derived-rules.tex:1447`). -/
theorem gc_exists_quant_x {Γ : Set (Pattern Sym V)} (x : V) (φ : Pattern Sym V) :
    gcCalculus.Provable Γ (.imp φ (.ex x φ)) := by
  have h := gc_ax (Γ := Γ) (.ex_quantifier x x φ (prelim_freeFor_self x φ))
  rwa [Pattern.subf_self] at h

/-- Universal quantification implies existential quantification in `𝒢ᶜ`:
`⊢ (∀ x, φ) → (∃ x, φ)` (`appML-theorems-derived-rules.tex:1448`). -/
theorem gc_forall_vp_to_exists_vp {Γ : Set (Pattern Sym V)} (x : V) (φ : Pattern Sym V) :
    gcCalculus.Provable Γ (.imp (.all x φ) (.ex x φ)) :=
  gc_syllogism (gc_forall_quant_x x φ) (gc_exists_quant_x x φ)

/-- Existential-to-negated-universal implication in `𝒢ᶜ`: `⊢ (∃ x, φ) → ¬(∀ x, ¬φ)`
(`appML-theorems-derived-rules.tex:1468`). -/
theorem gc_existsxvp_to_notforallxnotvp {Γ : Set (Pattern Sym V)} (x : V) (φ : Pattern Sym V) :
    gcCalculus.Provable Γ (.imp (.ex x φ) (.neg (.all x (.neg φ)))) := by
  have h₁ : gcCalculus.Provable Γ (.imp (.all x (.neg φ)) (.neg φ)) :=
    gc_forall_quant_x x (.neg φ)
  have h₂ : gcCalculus.Provable Γ (.imp φ (.neg (.all x (.neg φ)))) :=
    gc_gamma_vptonegpsi_implies_gamma_psitonegvp h₁
  exact gc_ex_rule (by simp) h₂

/-- Universal-of-negation to negated-existential implication in `𝒢ᶜ`:
`⊢ (∀ x, ¬φ) → ¬(∃ x, φ)` (`appML-theorems-derived-rules.tex:1469`). -/
theorem gc_forallxnegvp_to_negexistsxvp {Γ : Set (Pattern Sym V)} (x : V) (φ : Pattern Sym V) :
    gcCalculus.Provable Γ (.imp (.all x (.neg φ)) (.neg (.ex x φ))) :=
  gc_gamma_vptonegpsi_implies_gamma_psitonegvp (gc_existsxvp_to_notforallxnotvp x φ)

/-- Prenex universal introduction from an existential antecedent in `𝒢ᶜ`: whenever
`x ∉ ψ.freeVars`, `⊢ ((∃ x, φ) → ψ) → ∀ x, (φ → ψ)`
(`appML-theorems-derived-rules.tex:1470`). -/
theorem gc_existsxvp_to_psi_tto_forallx_vptopsi {Γ : Set (Pattern Sym V)} {x : V}
    {φ ψ : Pattern Sym V} (hx : x ∉ ψ.freeVars) :
    gcCalculus.Provable Γ (.imp (.imp (.ex x φ) ψ) (.all x (.imp φ ψ))) := by
  have h₁ : gcCalculus.Provable Γ (.imp φ (.ex x φ)) := gc_exists_quant_x x φ
  have h₂ : gcCalculus.Provable Γ (.imp (.imp (.ex x φ) ψ) (.imp φ ψ)) :=
    gc_vp_to_psi_imp_psi_to_chi_tto_vp_to_chi h₁
  exact gc_all_rule (by simp [hx]) h₂

/-- Monotonicity of universal quantification in `𝒢ᶜ`: `Γ ⊢ φ → ψ` implies
`Γ ⊢ (∀ x, φ) → (∀ x, ψ)` (`appML-theorems-derived-rules.tex:1500-1501`). -/
theorem gc_vp_ra_psi_forall_vp_ra_forall_psi {Γ : Set (Pattern Sym V)} {x : V}
    {φ ψ : Pattern Sym V} (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp (.all x φ) (.all x ψ)) :=
  gc_all_rule (by simp) (gc_syllogism (gc_forall_quant_x x φ) h)

/-- Compatibility of `↔` with universal quantification in `𝒢ᶜ`: `Γ ⊢ φ ↔ ψ` implies
`Γ ⊢ (∀ x, φ) ↔ (∀ x, ψ)` (`appML-theorems-derived-rules.tex:1502-1503`). -/
theorem gc_vp_dnd_psi_forall_vp_dnd_forall_psi {Γ : Set (Pattern Sym V)} {x : V}
    {φ ψ : Pattern Sym V} (h : gcCalculus.Provable Γ (φ.iff ψ)) :
    gcCalculus.Provable Γ ((Pattern.all x φ).iff (.all x ψ)) := by
  obtain ⟨h₁, h₂⟩ := gc_gamma_vptopsi_psitovp_iff_vpdndpsi.mpr h
  exact gc_gamma_vptopsi_psitovp_iff_vpdndpsi.mp
    ⟨gc_vp_ra_psi_forall_vp_ra_forall_psi h₁, gc_vp_ra_psi_forall_vp_ra_forall_psi h₂⟩

/-- Monotonicity of existential quantification in `𝒢ᶜ`: `Γ ⊢ φ → ψ` implies
`Γ ⊢ (∃ x, φ) → (∃ x, ψ)` (`appML-theorems-derived-rules.tex:1504-1505`). -/
theorem gc_vp_ra_psi_exists_vp_ra_exists_psi {Γ : Set (Pattern Sym V)} {x : V}
    {φ ψ : Pattern Sym V} (h : gcCalculus.Provable Γ (.imp φ ψ)) :
    gcCalculus.Provable Γ (.imp (.ex x φ) (.ex x ψ)) :=
  gc_ex_rule (by simp) (gc_syllogism h (gc_exists_quant_x x ψ))

/-- Compatibility of `↔` with existential quantification in `𝒢ᶜ`: `Γ ⊢ φ ↔ ψ` implies
`Γ ⊢ (∃ x, φ) ↔ (∃ x, ψ)` (`appML-theorems-derived-rules.tex:1506-1507`). -/
theorem gc_vp_dnd_psi_exists_vp_dnd_exists_psi {Γ : Set (Pattern Sym V)} {x : V}
    {φ ψ : Pattern Sym V} (h : gcCalculus.Provable Γ (φ.iff ψ)) :
    gcCalculus.Provable Γ ((Pattern.ex x φ).iff (.ex x ψ)) := by
  obtain ⟨h₁, h₂⟩ := gc_gamma_vptopsi_psitovp_iff_vpdndpsi.mpr h
  exact gc_gamma_vptopsi_psitovp_iff_vpdndpsi.mp
    ⟨gc_vp_ra_psi_exists_vp_ra_exists_psi h₁, gc_vp_ra_psi_exists_vp_ra_exists_psi h₂⟩

/-- Forward universal-existential duality in `𝒢ᶜ`: `⊢ (∀ x, φ) → ¬(∃ x, ¬φ)`
(`appML-theorems-derived-rules.tex:1553`). -/
theorem gc_forallxvp_to_notexistsxnotvp {Γ : Set (Pattern Sym V)} (x : V) (φ : Pattern Sym V) :
    gcCalculus.Provable Γ (.imp (.all x φ) (.neg (.ex x (.neg φ)))) := by
  have h₁ : gcCalculus.Provable Γ (.imp φ (.neg (.neg φ))) :=
    (gc_dni φ).mono (Set.empty_subset Γ)
  have h₂ : gcCalculus.Provable Γ (.imp (.all x φ) (.all x (.neg (.neg φ)))) :=
    gc_vp_ra_psi_forall_vp_ra_forall_psi h₁
  have h₃ : gcCalculus.Provable Γ (.imp (.all x (.neg (.neg φ))) (.neg (.ex x (.neg φ)))) :=
    gc_forallxnegvp_to_negexistsxvp x (.neg φ)
  exact gc_syllogism h₂ h₃

/-- Equivalence between `¬(∃ x, ¬φ)` and `∀ x, ¬¬φ` in `𝒢ᶜ`:
`⊢ ¬(∃ x, ¬φ) ↔ ∀ x, ¬¬φ` (`appML-theorems-derived-rules.tex:1554`). -/
theorem gc_forallxnegnegvpforall_dnd_negexistsxnegvp {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    gcCalculus.Provable Γ ((Pattern.neg (.ex x (.neg φ))).iff (.all x (.neg (.neg φ)))) := by
  have h₁ :
      gcCalculus.Provable Γ (.imp (.imp (.ex x (.neg φ)) .bot) (.all x (.imp (.neg φ) .bot))) :=
    gc_existsxvp_to_psi_tto_forallx_vptopsi (by simp)
  have h₂ : gcCalculus.Provable Γ (.imp (.neg (.ex x (.neg φ))) (.imp (.ex x (.neg φ)) .bot)) :=
    gc_ax (.prop (.axiom_not_1 (.ex x (.neg φ))))
  have h₃ := gc_syllogism h₂ h₁
  have h₄ : gcCalculus.Provable Γ (.imp (.imp (.neg φ) .bot) (.neg (.neg φ))) :=
    gc_ax (.prop (.axiom_not_2 (.neg φ)))
  have h₅ : gcCalculus.Provable Γ (.imp (.all x (.imp (.neg φ) .bot)) (.all x (.neg (.neg φ)))) :=
    gc_vp_ra_psi_forall_vp_ra_forall_psi h₄
  have h₆ := gc_syllogism h₃ h₅
  have h₇ : gcCalculus.Provable Γ (.imp (.all x (.neg (.neg φ))) (.neg (.ex x (.neg φ)))) :=
    gc_forallxnegvp_to_negexistsxvp x (.neg φ)
  exact gc_gamma_vptopsi_psitovp_iff_vpdndpsi.mp ⟨h₆, h₇⟩

/-- Converse universal-existential duality in `𝒢ᶜ`: `⊢ ¬(∃ x, ¬φ) → ∀ x, φ`
(`appML-theorems-derived-rules.tex:1555`). -/
theorem gc_axiom_forall_2_gc {Γ : Set (Pattern Sym V)} (x : V) (φ : Pattern Sym V) :
    gcCalculus.Provable Γ (.imp (.neg (.ex x (.neg φ))) (.all x φ)) := by
  have h₂ : gcCalculus.Provable Γ (.imp (.neg (.ex x (.neg φ))) (.all x (.neg (.neg φ)))) :=
    (gc_gamma_vptopsi_psitovp_iff_vpdndpsi.mpr
      (gc_forallxnegnegvpforall_dnd_negexistsxnegvp x φ)).1
  have h₃ : gcCalculus.Provable Γ (.imp (.neg (.neg φ)) φ) :=
    (gc_negnegvp_vp φ).mono (Set.empty_subset Γ)
  have h₄ : gcCalculus.Provable Γ (.imp (.all x (.neg (.neg φ))) (.all x φ)) :=
    gc_vp_ra_psi_forall_vp_ra_forall_psi h₃
  exact gc_syllogism h₂ h₄

/-- Vacuous universal quantification in `𝒢ᶜ`: whenever `x ∉ φ.freeVars`, `⊢ φ ↔ ∀ x, φ`
(`appML-theorems-derived-rules.tex:1593`). -/
theorem gc_vp_dnd_forall_vp {Γ : Set (Pattern Sym V)} {x : V} {φ : Pattern Sym V}
    (hx : x ∉ φ.freeVars) :
    gcCalculus.Provable Γ (φ.iff (.all x φ)) := by
  have h₁ : gcCalculus.Provable Γ (.imp φ φ) := (gc_vp_to_vp φ).mono (Set.empty_subset Γ)
  have h₂ : gcCalculus.Provable Γ (.imp φ (.all x φ)) := gc_all_rule hx h₁
  have h₃ : gcCalculus.Provable Γ (.imp (.all x φ) φ) := gc_forall_quant_x x φ
  exact gc_gamma_vptopsi_psitovp_iff_vpdndpsi.mp ⟨h₂, h₃⟩

/-- Vacuous existential quantification in `𝒢ᶜ`: whenever `x ∉ φ.freeVars`, `⊢ φ ↔ ∃ x, φ`
(`appML-theorems-derived-rules.tex:1594`). -/
theorem gc_vp_dnd_exists_vp {Γ : Set (Pattern Sym V)} {x : V} {φ : Pattern Sym V}
    (hx : x ∉ φ.freeVars) :
    gcCalculus.Provable Γ (φ.iff (.ex x φ)) := by
  have h₁ : gcCalculus.Provable Γ (.imp φ φ) := (gc_vp_to_vp φ).mono (Set.empty_subset Γ)
  have h₂ : gcCalculus.Provable Γ (.imp (.ex x φ) φ) := gc_ex_rule hx h₁
  have h₃ : gcCalculus.Provable Γ (.imp φ (.ex x φ)) := gc_exists_quant_x x φ
  exact gc_gamma_vptopsi_psitovp_iff_vpdndpsi.mp ⟨h₃, h₂⟩

/-- Forward bound-variable renaming for `∀` in `𝒢ᶜ`: whenever `y ∉ φ.vars` (generalizing the
shared `x ∉ φ.boundVars` preamble of `\label{forallxvp-dnd-subfxyvp-Gc}`),
`⊢ (∀ x, φ) → ∀ y, φ.subf x y` (`appML-theorems-derived-rules.tex:1617-1625`). -/
theorem gc_forallxvp_to_subfxyvp {Γ : Set (Pattern Sym V)} {x y : V} {φ : Pattern Sym V}
    (hy : y ∉ φ.vars) :
    gcCalculus.Provable Γ (.imp (.all x φ) (.all y (φ.subf x y))) := by
  have h₁ : gcCalculus.Provable Γ (.imp (.all x φ) (φ.subf x y)) :=
    gc_ax (.all_quantifier x y φ (prelim_freeFor_of_notMem_vars x hy))
  have h₂ : gcCalculus.Provable Γ (.imp (.all y (.all x φ)) (.all y (φ.subf x y))) :=
    gc_vp_ra_psi_forall_vp_ra_forall_psi h₁
  have hy_all : y ∉ (Pattern.all x φ).freeVars := by
    simp [Pattern.notMem_freeVars_of_notMem_vars hy]
  have h₃ : gcCalculus.Provable Γ (.imp (.all x φ) (.all y (.all x φ))) :=
    (gc_gamma_vptopsi_psitovp_iff_vpdndpsi.mpr (gc_vp_dnd_forall_vp hy_all)).1
  exact gc_syllogism h₃ h₂

/-- Converse bound-variable renaming for `∀` in `𝒢ᶜ`: whenever `x ∉ φ.boundVars` and
`y ∉ φ.vars`, `⊢ (∀ y, φ.subf x y) → ∀ x, φ` (`appML-theorems-derived-rules.tex:1617-1627`). -/
theorem gc_subfxyvp_to_forallxvp {Γ : Set (Pattern Sym V)} {x y : V} {φ : Pattern Sym V}
    (hxb : x ∉ φ.boundVars) (hy : y ∉ φ.vars) :
    gcCalculus.Provable Γ (.imp (.all y (φ.subf x y)) (.all x φ)) := by
  by_cases hxy : x = y
  · subst hxy
    rw [Pattern.subf_self]
    exact (gc_vp_to_vp (.all x φ)).mono (Set.empty_subset Γ)
  · have hx_subf : x ∉ (φ.subf x y).vars := prelim_subf_notMem_vars hxy hxb
    have h := gc_forallxvp_to_subfxyvp (Γ := Γ) (x := y) hx_subf
    rwa [prelim_subf_inv_of_notMem_vars x hy] at h

/-- Bound-variable α-renaming equivalence for `∀` in `𝒢ᶜ`: whenever `x ∉ φ.boundVars` and
`y ∉ φ.vars`, `⊢ (∀ x, φ) ↔ ∀ y, φ.subf x y` (`appML-theorems-derived-rules.tex:1617-1630`). -/
theorem gc_forallxvp_dnd_subfxyvp {Γ : Set (Pattern Sym V)} {x y : V} {φ : Pattern Sym V}
    (hxb : x ∉ φ.boundVars) (hy : y ∉ φ.vars) :
    gcCalculus.Provable Γ ((Pattern.all x φ).iff (.all y (φ.subf x y))) :=
  gc_gamma_vptopsi_psitovp_iff_vpdndpsi.mp
    ⟨gc_forallxvp_to_subfxyvp hy, gc_subfxyvp_to_forallxvp hxb hy⟩

private theorem gc_subfxyvp_to_existsxvp {Γ : Set (Pattern Sym V)} {x y : V} {φ : Pattern Sym V}
    (hy : y ∉ φ.vars) :
    gcCalculus.Provable Γ (.imp (.ex y (φ.subf x y)) (.ex x φ)) := by
  have h₁ : gcCalculus.Provable Γ (.imp (φ.subf x y) (.ex x φ)) :=
    gc_ax (.ex_quantifier x y φ (prelim_freeFor_of_notMem_vars x hy))
  have hy_ex : y ∉ (Pattern.ex x φ).freeVars := by
    simp [Pattern.notMem_freeVars_of_notMem_vars hy]
  exact gc_ex_rule hy_ex h₁

private theorem gc_existsxvp_to_subfxyvp {Γ : Set (Pattern Sym V)} {x y : V} {φ : Pattern Sym V}
    (hxb : x ∉ φ.boundVars) (hy : y ∉ φ.vars) :
    gcCalculus.Provable Γ (.imp (.ex x φ) (.ex y (φ.subf x y))) := by
  by_cases hxy : x = y
  · subst hxy
    rw [Pattern.subf_self]
    exact (gc_vp_to_vp (.ex x φ)).mono (Set.empty_subset Γ)
  · have hx_subf : x ∉ (φ.subf x y).vars := prelim_subf_notMem_vars hxy hxb
    have h := gc_subfxyvp_to_existsxvp (Γ := Γ) (x := y) hx_subf
    rwa [prelim_subf_inv_of_notMem_vars x hy] at h

private theorem gc_existsxvp_dnd_subfxyvp {Γ : Set (Pattern Sym V)} {x y : V} {φ : Pattern Sym V}
    (hxb : x ∉ φ.boundVars) (hy : y ∉ φ.vars) :
    gcCalculus.Provable Γ ((Pattern.ex x φ).iff (.ex y (φ.subf x y))) :=
  gc_gamma_vptopsi_psitovp_iff_vpdndpsi.mp
    ⟨gc_existsxvp_to_subfxyvp hxb hy, gc_subfxyvp_to_existsxvp hy⟩

end FirstOrderConnectives

section ApplicationCongruenceAndReplacement

variable {Sym : Type v} {V : Type u}

/-- Joint compatibility of `↔` with application in `𝒢ᶜ`: `Γ ⊢ φ ↔ ψ` and `Γ ⊢ χ ↔ γ` imply
`Γ ⊢ (φ · χ) ↔ (ψ · γ)` (`appML-theorems-derived-rules-app.tex:5-7`). -/
theorem gc_rule_iff_compat_in_app {Γ : Set (Pattern Sym V)} {φ ψ χ γ : Pattern Sym V}
    (h₁ : gcCalculus.Provable Γ (φ.iff ψ)) (h₂ : gcCalculus.Provable Γ (χ.iff γ)) :
    gcCalculus.Provable Γ ((φ.app χ).iff (ψ.app γ)) := by
  obtain ⟨hφψ, hψφ⟩ := gc_gamma_vptopsi_psitovp_iff_vpdndpsi.mpr h₁
  obtain ⟨hχγ, hγχ⟩ := gc_gamma_vptopsi_psitovp_iff_vpdndpsi.mpr h₂
  have h_fwd : gcCalculus.Provable Γ (.imp (.app φ χ) (.app ψ γ)) :=
    gc_syllogism (gc_framing_left χ hφψ) (gc_framing_right ψ hχγ)
  have h_bwd : gcCalculus.Provable Γ (.imp (.app ψ γ) (.app φ χ)) :=
    gc_syllogism (gc_framing_left γ hψφ) (gc_framing_right φ hγχ)
  exact gc_gamma_vptopsi_psitovp_iff_vpdndpsi.mp ⟨h_fwd, h_bwd⟩

/-- Left compatibility of `↔` with application in `𝒢ᶜ`: `Γ ⊢ φ ↔ ψ` implies
`Γ ⊢ (φ · χ) ↔ (ψ · χ)` (`appML-theorems-derived-rules-app.tex:8-10`). -/
theorem gc_rule_iff_compat_in_app_left {Γ : Set (Pattern Sym V)} {φ ψ χ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (φ.iff ψ)) :
    gcCalculus.Provable Γ ((φ.app χ).iff (ψ.app χ)) :=
  gc_rule_iff_compat_in_app h ((gc_sim_refl χ).mono (Set.empty_subset Γ))

/-- Right compatibility of `↔` with application in `𝒢ᶜ`: `Γ ⊢ χ ↔ γ` implies
`Γ ⊢ (φ · χ) ↔ (φ · γ)` (`appML-theorems-derived-rules-app.tex:11-13`). -/
theorem gc_rule_iff_compat_in_app_right {Γ : Set (Pattern Sym V)} {φ χ γ : Pattern Sym V}
    (h : gcCalculus.Provable Γ (χ.iff γ)) :
    gcCalculus.Provable Γ ((φ.app χ).iff (φ.app γ)) :=
  gc_rule_iff_compat_in_app ((gc_sim_refl φ).mono (Set.empty_subset Γ)) h

/-- Provable equivalence `fun φ ψ ↦ gcCalculus.Provable Γ (φ.iff ψ)` is a pattern congruence for
every hypothesis set `Γ` (`appML-congruence.tex:6-23`). -/
theorem gc_cong_dnd (Γ : Set (Pattern Sym V)) :
    IsPatternCongruence (fun φ ψ : Pattern Sym V ↦ gcCalculus.Provable Γ (φ.iff ψ)) where
  neg h := gc_gamma_dnd_cong_neg h
  imp_left h := gc_sim_pairs_to_left h
  imp_right h := gc_sim_pairs_to_right h
  and_left h := gc_sim_pairs_and_left h
  and_right h := gc_sim_pairs_and_right h
  or_left h := gc_sim_pairs_or_left h
  or_right h := gc_sim_pairs_or_right h
  app_left h := gc_rule_iff_compat_in_app_left h
  app_right h := gc_rule_iff_compat_in_app_right h
  all _ {_ _} h := gc_vp_dnd_psi_forall_vp_dnd_forall_psi h
  ex _ {_ _} h := gc_vp_dnd_psi_exists_vp_dnd_exists_psi h

/-- Provable equivalence `fun φ ψ ↦ gcCalculus.Provable Γ (φ.iff ψ)` is an equivalence relation on
patterns for every hypothesis set `Γ` (`appML-congruence.tex:6-30`). -/
theorem gc_equiv_dnd (Γ : Set (Pattern Sym V)) :
    Equivalence (fun φ ψ : Pattern Sym V ↦ gcCalculus.Provable Γ (φ.iff ψ)) where
  refl φ := (gc_sim_refl φ).mono (Set.empty_subset Γ)
  symm h := gc_sim_symm h
  trans h₁ h₂ := gc_sim_trans h₁ h₂

/-- Combined statement of `\label{cong-dnd-Gc}` (`appML-congruence.tex:6-30`): for every set of
patterns `Γ`, `fun φ ψ ↦ gcCalculus.Provable Γ (φ.iff ψ)` is both a pattern congruence and an
equivalence relation. -/
theorem gc_cong_and_equiv_dnd (Γ : Set (Pattern Sym V)) :
    IsPatternCongruence (fun φ ψ : Pattern Sym V ↦ gcCalculus.Provable Γ (φ.iff ψ)) ∧
      Equivalence (fun φ ψ : Pattern Sym V ↦ gcCalculus.Provable Γ (φ.iff ψ)) :=
  ⟨gc_cong_dnd Γ, gc_equiv_dnd Γ⟩

/-- Replacement theorem for contexts in `𝒢ᶜ`: for any single-hole context `C`, `Γ ⊢ φ ↔ ψ` implies
`Γ ⊢ C[φ] ↔ C[ψ]` (`appML-replacement-thm.tex:6-11`). -/
theorem gc_replacement_context {Γ : Set (Pattern Sym V)} (C : PatternContext Sym V)
    {φ ψ : Pattern Sym V} (h : gcCalculus.Provable Γ (φ.iff ψ)) :
    gcCalculus.Provable Γ ((C.fill φ).iff (C.fill ψ)) :=
  prelim_replacement_context (gc_cong_dnd Γ) C h

/-- Multi-occurrence replacement theorem in `𝒢ᶜ`: if `θ` is obtained from `χ` by replacing one or
more occurrences of subpattern `φ` (`hrep.isSubpattern`) with `ψ`, then `Γ ⊢ φ ↔ ψ` implies
`Γ ⊢ χ ↔ θ` (`appML-replacement-thm.tex:16-22`). -/
theorem gc_replacement {Γ : Set (Pattern Sym V)} {φ ψ χ θ : Pattern Sym V}
    (hrep : Pattern.ReplacesSome φ ψ χ θ) (h : gcCalculus.Provable Γ (φ.iff ψ)) :
    gcCalculus.Provable Γ (χ.iff θ) :=
  prelim_replacement_replacesSome (gc_cong_dnd Γ) (fun h₁ h₂ ↦ gc_sim_trans h₁ h₂) hrep h

/-- Bounded substitution theorem in `𝒢ᶜ`: whenever `V` is infinite and `y ∉ φ.vars`,
`⊢ φ ↔ φ.subb x y` (`appML-bounded-substitution-thm.tex:3-8`). -/
theorem gc_bounded_substitution [Infinite V] {Γ : Set (Pattern Sym V)} {φ : Pattern Sym V}
    (x : V) {y : V} (hy : y ∉ φ.vars) :
    gcCalculus.Provable Γ (φ.iff (φ.subb x y)) :=
  prelim_congruence_subb (gc_cong_dnd Γ) (gc_equiv_dnd Γ).refl
    (fun h₁ h₂ ↦ (gc_equiv_dnd Γ).trans h₁ h₂)
    (fun _ _ _ _ hxb hz ↦ gc_forallxvp_dnd_subfxyvp hxb hz)
    (fun _ _ _ _ hxb hz ↦ gc_existsxvp_dnd_subfxyvp hxb hz)
    φ x y hy

/-- Left existential propagation across application in `𝒢ᶜ` under `x ∉ ψ.freeVars`:
`⊢ ((∃ x, φ) · ψ) → ∃ x, (φ · ψ)` (`appML-theorems-derived-rules-app-more.tex:7-8`). -/
theorem gc_propagation_exists_left [Infinite V] {Γ : Set (Pattern Sym V)} {x : V}
    {φ ψ : Pattern Sym V} (hx : x ∉ ψ.freeVars) :
    gcCalculus.Provable Γ (.imp (.app (.ex x φ) ψ) (.ex x (.app φ ψ))) := by
  obtain ⟨y, hyψ, hyx⟩ := Pattern.exists_fresh_for_pattern ψ {x} (Set.finite_singleton x)
  have hxy : x ≠ y := fun h ↦ hyx (h ▸ Set.mem_singleton x)
  let δ := ψ.subb x y
  have hxδ : x ∉ δ.vars := prelim_notMem_vars_subb hxy hx
  have h₁ : gcCalculus.Provable Γ (.imp (.app (.ex x φ) δ) (.ex x (.app φ δ))) :=
    gc_ax (.prop_ex_left x φ δ hxδ)
  have h₂ : gcCalculus.Provable Γ (ψ.iff δ) := gc_bounded_substitution x hyψ
  have h₃ :
      gcCalculus.Provable Γ
        ((Pattern.imp (.app (.ex x φ) ψ) (.ex x (.app φ ψ))).iff
          (.imp (.app (.ex x φ) δ) (.ex x (.app φ δ)))) :=
    gc_replacement (.imp_both (.app_right .here) (.ex x (.app_right .here))) h₂
  exact (gc_vpdndpsi_imp_vp_iff_psi h₃).mpr h₁

/-- Right existential propagation across application in `𝒢ᶜ` under `x ∉ ψ.freeVars`:
`⊢ (ψ · (∃ x, φ)) → ∃ x, (ψ · φ)` (`appML-theorems-derived-rules-app-more.tex:9-10`). -/
theorem gc_propagation_exists_right [Infinite V] {Γ : Set (Pattern Sym V)} {x : V}
    {φ ψ : Pattern Sym V} (hx : x ∉ ψ.freeVars) :
    gcCalculus.Provable Γ (.imp (.app ψ (.ex x φ)) (.ex x (.app ψ φ))) := by
  obtain ⟨y, hyψ, hyx⟩ := Pattern.exists_fresh_for_pattern ψ {x} (Set.finite_singleton x)
  have hxy : x ≠ y := fun h ↦ hyx (h ▸ Set.mem_singleton x)
  let δ := ψ.subb x y
  have hxδ : x ∉ δ.vars := prelim_notMem_vars_subb hxy hx
  have h₁ : gcCalculus.Provable Γ (.imp (.app δ (.ex x φ)) (.ex x (.app δ φ))) :=
    gc_ax (.prop_ex_right x φ δ hxδ)
  have h₂ : gcCalculus.Provable Γ (ψ.iff δ) := gc_bounded_substitution x hyψ
  have h₃ :
      gcCalculus.Provable Γ
        ((Pattern.imp (.app ψ (.ex x φ)) (.ex x (.app ψ φ))).iff
          (.imp (.app δ (.ex x φ)) (.ex x (.app δ φ)))) :=
    gc_replacement (.imp_both (.app_left .here) (.ex x (.app_left .here))) h₂
  exact (gc_vpdndpsi_imp_vp_iff_psi h₃).mpr h₁

end ApplicationCongruenceAndReplacement

section EquivalenceGcAndH

variable {Sym : Type v} {V : Type u}

private theorem gc_closed_hRule {Γ : Set (Pattern Sym V)} {r : DeductionRule Sym V}
    (hr : IsHRule r) (hprem : ∀ p ∈ r.premises, gcCalculus.Provable Γ p) :
    gcCalculus.Provable Γ r.conclusion := by
  cases hr with
  | modus_ponens φ ψ =>
    exact gc_mp (hprem φ (by simp)) (hprem (.imp φ ψ) (by simp))
  | ex_rule x φ ψ hx =>
    exact gc_ex_rule hx (hprem (.imp φ ψ) (by simp))
  | app ha =>
    cases ha with
    | framing_left φ ψ χ =>
      exact gc_framing_left χ (hprem (.imp φ ψ) (by simp))
    | framing_right φ ψ χ =>
      exact gc_framing_right χ (hprem (.imp φ ψ) (by simp))

private def gcThmsWithHRules (Γ : Set (Pattern Sym V)) : HilbertCalculus Sym V where
  axioms := {φ | gcCalculus.Provable Γ φ}
  rules := hCalculus.rules

private theorem isClosedUnderRules_gc_h (Γ : Set (Pattern Sym V)) :
    IsClosedUnderRules {φ | gcCalculus.Provable Γ φ} hCalculus.rules := by
  have heq : {φ | (gcThmsWithHRules Γ).Provable ∅ φ} = {φ | gcCalculus.Provable Γ φ} := by
    ext φ
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      induction h with
      | hyp hmem => exact False.elim (Set.notMem_empty _ hmem)
      | ax hax => exact hax
      | rule hr _ ih =>
        rw [gcThmsWithHRules, rules_hCalculus] at hr
        exact gc_closed_hRule hr ih
    · intro h
      exact .ax h
  have hcl := HilbertCalculus.isClosedUnderRules_provable (gcThmsWithHRules Γ) ∅
  rwa [heq] at hcl

/-- Deductive inclusion `ℋ ≲ 𝒢ᶜ`: whenever `V` is infinite, every `Γ`-theorem of `hCalculus` is a
`Γ`-theorem of `gcCalculus` (`Gc-equiv-H.tex:14-54`). -/
theorem h_weaker_gc [Infinite V] :
    (hCalculus (Sym := Sym) (V := V)).IsWeakerThan gcCalculus := by
  refine prelim_weaker_of_axioms_and_rules ?_ isClosedUnderRules_gc_h
  intro φ hφ
  rw [axioms_hCalculus] at hφ
  cases hφ with
  | axiom_1 α β => exact gc_vp_to_psi_to_vp α β
  | axiom_2 α β γ => exact gc_vp_to_psi_to_chi_to_vp_to_psi_to_vp_to_chi α β γ
  | axiom_3 α => exact gc_negnegvp_vp α
  | axiom_not_1 α => exact gc_ax (.prop (.axiom_not_1 α))
  | axiom_not_2 α => exact gc_ax (.prop (.axiom_not_2 α))
  | axiom_or_1 α β => exact gc_axiom_or_1 α β
  | axiom_or_2 α β => exact gc_axiom_or_2 α β
  | axiom_and_1 α β => exact gc_axiom_and_1 α β
  | axiom_and_2 α β => exact gc_axiom_and_2 α β
  | ex_quantifier x y α hff => exact gc_ax (.ex_quantifier x y α hff)
  | axiom_forall_1 x α => exact gc_forallxvp_to_notexistsxnotvp x α
  | axiom_forall_2 x α => exact gc_axiom_forall_2_gc x α
  | prop_bot_right α => exact gc_ax (.prop_bot_right α)
  | prop_bot_left α => exact gc_ax (.prop_bot_left α)
  | prop_or_left α β γ => exact gc_ax (.prop_or_left α β γ)
  | prop_or_right α β γ => exact gc_ax (.prop_or_right α β γ)
  | prop_ex_star_left _ _ _ hx => exact gc_propagation_exists_left hx
  | prop_ex_star_right _ _ _ hx => exact gc_propagation_exists_right hx

/-- Deductive equivalence `𝒢ᶜ ∼ ℋ`: whenever `V` is infinite, `gcCalculus` and `hCalculus` prove
the exact same `Γ`-theorems for every hypothesis set `Γ` (`Gc-equiv-H.tex:106-111`). -/
theorem gc_equiv_h [Infinite V] :
    (gcCalculus (Sym := Sym) (V := V)).IsEquivCalculus hCalculus :=
  prelim_equiv_iff_weaker_and_weaker.mpr ⟨gc_weaker_h, h_weaker_gc⟩

end EquivalenceGcAndH

end Papers.arxiv_2506_13801
