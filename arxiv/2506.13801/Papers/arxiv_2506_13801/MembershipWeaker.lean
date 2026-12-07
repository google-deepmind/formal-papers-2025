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

public import Papers.arxiv_2506_13801.GcFirstOrderApp
public import Papers.arxiv_2506_13801.TdefSubstitution

/-!
# Membership Derived Connective and Deductive Inclusion `𝒢ᶜ ≲ 𝒯_def` (`arXiv:2506.13801v3`)

Formalizes Chapter 2, Subsection 2.2.10 (`membership.tex`, `membership-singleton.tex`) and
Section 2.3 (`Gc-weaker-new-system.tex`) of Laurenţiu Leuştean and Dafina Trufaş,
*"Matching logic -- a new axiomatization"* (`arXiv:2506.13801v3`), over the canonical shared
carriers `MatchingLogic.Pattern` and `MatchingLogic.HilbertCalculus`, under standard Lean axioms.

Specifically, we prove:
1. All membership (`Pattern.memPat`) theorems and derived rules in `𝒯_def` (`tdefCalculus`),
   including commutativity under definedness, monotonicity and `↔`-compatibility in both arguments,
   universal membership introduction, symmetry on variables, relation with defined equality `=_def`,
   disjunction distribution, and existential commutation under `x ≠ y` (`membership.tex:1-229`).
2. All membership theorems and derived rules in the extension of `𝒯_def` by `(Singletons)` and
   `(Existence)` (`tdefSingletonCalculus`), including singleton membership elimination, negation
   commutation (`(x ∈ ¬φ) =_def ¬(x ∈ φ)`), variable membership characterization
   (`(x ∈ y) =_def (x =_def y)`), universal membership elimination (`Γ ⊢ φ ↔ Γ ⊢ ∀ x, x ∈ φ` when
   `x ∉ φ.freeVars`), and conjunction distribution (`membership-singleton.tex:1-195`).
3. Deductive inclusion `𝒢ᶜ ≲ 𝒯_def` (`gc_weaker_tdef`) and the resulting transitivity corollary
   `ℋ ≲ 𝒯_def` (`h_weaker_tdef`) (`Gc-weaker-new-system.tex:1-53`).

## Main declarations

- `Papers.arxiv_2506_13801.tdef_mem_iff_ceil_and_var` ..
  `Papers.arxiv_2506_13801.tdef_mem_exists`: Subsection 2.2.10 membership theorems and derived
  rules in `𝒯_def` (`membership.tex:16-227`).
- `Papers.arxiv_2506_13801.tdefSing_singleton_mem_elim` ..
  `Papers.arxiv_2506_13801.tdefSing_mem_and_eqdef`: Subsection 2.2.10 membership theorems and
  derived rules using `(Singletons)` and `(Existence)` (`membership-singleton.tex:12-193`).
- `Papers.arxiv_2506_13801.gc_weaker_tdef`, `Papers.arxiv_2506_13801.h_weaker_tdef`:
  Section 2.3 deductive inclusions `𝒢ᶜ ≲ 𝒯_def` and `ℋ ≲ 𝒯_def` (`Gc-weaker-new-system.tex:7-51`).

## Source correspondence

- `membership.tex:16-20`: `tdef_mem_iff_ceil_and_var`.
- `membership.tex:30-41`:
  `tdef_mem_compat_imp`, `tdef_mem_compat_iff`, `tdef_mem_compat_var_imp`,
  `tdef_mem_compat_var_iff`, `tdef_mem_compat_both_imp`, `tdef_mem_compat_both_imp_empty`,
  `tdef_mem_compat_both_iff`, `tdef_mem_compat_both_iff_empty`.
- `membership.tex:81-85`: `tdef_mem_intro`.
- `membership.tex:102-107`:
  `tdef_mem_var_comm`, `tdef_eqdef_imp_mem_var`.
- `membership.tex:135-139`:
  `tdef_eqdef_var_iff_neg_mem_neg`.
- `membership.tex:161-169`: `tdef_mem_or_mem_neg`, `tdef_neg_mem_imp_mem_neg`,
  `tdef_neg_mem_neg_imp_mem`, `tdef_mem_or_iff`, `tdef_mem_or_eqdef`.
- `membership.tex:211-215`: `tdef_mem_exists`.
- `membership-singleton.tex:12-18`:
  `tdefSing_singleton_mem_elim`, `tdefSing_singleton_mem_elim_2`, `tdefSing_mem_and_var_imp`.
- `membership-singleton.tex:57-66`:
  `tdefSing_not_mem_and_mem_neg`, `tdefSing_mem_neg_imp_neg_mem`, `tdefSing_mem_neg_iff_neg_mem`,
  `tdefSing_mem_neg_eqdef_neg_mem`, `tdefSing_mem_iff_neg_mem_neg`,
  `tdefSing_mem_eqdef_neg_mem_neg`.
- `membership-singleton.tex:103-108`:
  `tdefSing_mem_var_iff_eqdef`, `tdefSing_mem_var_eqdef_eqdef`.
- `membership-singleton.tex:128-135`:
  `tdefSing_forall_mem_imp_var_imp`, `tdefSing_provable_iff_forall_mem`.
- `membership-singleton.tex:166-171`: `tdefSing_mem_and_iff`, `tdefSing_mem_and_eqdef`.
- `Gc-weaker-new-system.tex:7-9`: `gc_weaker_tdef`, `h_weaker_tdef`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2506_13801

open MatchingLogic

/-! ### Subsection 2.2.10a: Membership in `𝒯_def` (`membership.tex:1-229`) -/

section MembershipTdef

variable {Sym : Type v} {V : Type u}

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

/-- Commuted-conjunction characterization of membership in `𝒯_def`:
`Γ ⊢ (x ∈ φ) ↔ ⌈φ ∧ x⌉` (`membership.tex:16-20`). -/
theorem tdef_mem_iff_ceil_and_var {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.memPat defSym x φ).iff (Pattern.definedness defSym (.and φ (.var x)))) := by
  rw [Pattern.memPat_def]
  exact tdef_iff_compat_ceil (tdef_of_prop (prop_si_comm (.var x) φ))

/-- Right monotonicity of membership in `𝒯_def`: `Γ ⊢ φ → ψ` implies `Γ ⊢ (x ∈ φ) → (x ∈ ψ)`
(`membership.tex:30-32`). -/
theorem tdef_mem_compat_imp {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    {φ ψ : Pattern Sym V} (h : (tdefCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.memPat defSym x φ) (Pattern.memPat defSym x ψ)) := by
  rw [Pattern.memPat_def, Pattern.memPat_def]
  exact tdef_imp_compat_ceil
    (tdef_rule1 (prop_gamma_vp_to_psi_imp_gamma_vp_si_chi_to_psi_si_chi_right φ ψ (.var x)) h)

/-- Right `↔`-compatibility of membership in `𝒯_def`: `Γ ⊢ φ ↔ ψ` implies
`Γ ⊢ (x ∈ φ) ↔ (x ∈ ψ)` (`membership.tex:30-33`). -/
theorem tdef_mem_compat_iff {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    {φ ψ : Pattern Sym V} (h : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.memPat defSym x φ).iff (Pattern.memPat defSym x ψ)) :=
  tdef_iff_intro (tdef_mem_compat_imp x (tdef_iff_mp h)) (tdef_mem_compat_imp x (tdef_iff_mpr h))

/-- Left variable monotonicity of membership in `𝒯_def`: `Γ ⊢ x → y` implies
`Γ ⊢ (x ∈ φ) → (y ∈ φ)` (`membership.tex:30-34`). -/
theorem tdef_mem_compat_var_imp {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    (φ : Pattern Sym V) (h : (tdefCalculus defSym).Provable Γ (.imp (.var x) (.var y))) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.memPat defSym x φ) (Pattern.memPat defSym y φ)) := by
  rw [Pattern.memPat_def, Pattern.memPat_def]
  exact tdef_imp_compat_ceil
    (tdef_rule1 (prop_gamma_vp_to_psi_imp_gamma_vp_si_chi_to_psi_si_chi_left (.var x) (.var y) φ) h)

/-- Left variable `↔`-compatibility of membership in `𝒯_def`: `Γ ⊢ x ↔ y` implies
`Γ ⊢ (x ∈ φ) ↔ (y ∈ φ)` (`membership.tex:30-35`). -/
theorem tdef_mem_compat_var_iff {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    (φ : Pattern Sym V) (h : (tdefCalculus defSym).Provable Γ ((Pattern.var x).iff (.var y))) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.memPat defSym x φ).iff (Pattern.memPat defSym y φ)) :=
  tdef_iff_intro (tdef_mem_compat_var_imp φ (tdef_iff_mp h))
    (tdef_mem_compat_var_imp φ (tdef_iff_mpr h))

/-- Joint monotonicity of membership in `𝒯_def`: `Γ ⊢ x → y` and `Γ ⊢ φ → ψ` imply
`Γ ⊢ (x ∈ φ) → (y ∈ ψ)` (`membership.tex:36-37,59-66`). -/
theorem tdef_mem_compat_both_imp {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ ψ : Pattern Sym V}
    (hxy : (tdefCalculus defSym).Provable Γ (.imp (.var x) (.var y)))
    (hφψ : (tdefCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.memPat defSym x φ) (Pattern.memPat defSym y ψ)) :=
  tdef_syllogism (tdef_mem_compat_imp x hφψ) (tdef_mem_compat_var_imp ψ hxy)

/-- Joint monotonicity of membership in `𝒯_def` with an `∅`-provable pattern implication:
`Γ ⊢ x → y` and `⊢ φ → ψ` imply `Γ ⊢ (x ∈ φ) → (y ∈ ψ)` (`membership.tex:36-37`). -/
theorem tdef_mem_compat_both_imp_empty {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ ψ : Pattern Sym V}
    (hxy : (tdefCalculus defSym).Provable Γ (.imp (.var x) (.var y)))
    (hφψ : (tdefCalculus defSym).Provable ∅ (.imp φ ψ)) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.memPat defSym x φ) (Pattern.memPat defSym y ψ)) :=
  tdef_mem_compat_both_imp hxy (hφψ.mono (Set.empty_subset Γ))

/-- Joint `↔`-compatibility of membership in `𝒯_def`: `Γ ⊢ x ↔ y` and `Γ ⊢ φ ↔ ψ` imply
`Γ ⊢ (x ∈ φ) ↔ (y ∈ ψ)` (`membership.tex:38-39,68-75`). -/
theorem tdef_mem_compat_both_iff {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ ψ : Pattern Sym V}
    (hxy : (tdefCalculus defSym).Provable Γ ((Pattern.var x).iff (.var y)))
    (hφψ : (tdefCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.memPat defSym x φ).iff (Pattern.memPat defSym y ψ)) :=
  tdef_iff_trans (tdef_mem_compat_iff x hφψ) (tdef_mem_compat_var_iff ψ hxy)

/-- Joint `↔`-compatibility of membership in `𝒯_def` with an `∅`-provable pattern equivalence:
`Γ ⊢ x ↔ y` and `⊢ φ ↔ ψ` imply `Γ ⊢ (x ∈ φ) ↔ (y ∈ ψ)` (`membership.tex:38-39`). -/
theorem tdef_mem_compat_both_iff_empty {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    {φ ψ : Pattern Sym V}
    (hxy : (tdefCalculus defSym).Provable Γ ((Pattern.var x).iff (.var y)))
    (hφψ : (tdefCalculus defSym).Provable ∅ (φ.iff ψ)) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.memPat defSym x φ).iff (Pattern.memPat defSym y ψ)) :=
  tdef_mem_compat_both_iff hxy (hφψ.mono (Set.empty_subset Γ))

/-- Universal membership introduction rule in `𝒯_def`: `Γ ⊢ φ` implies `Γ ⊢ ∀ x, (x ∈ φ)`
(`membership.tex:81-85`). -/
theorem tdef_mem_intro {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V) {φ : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ φ) :
    (tdefCalculus defSym).Provable Γ (.all x (Pattern.memPat defSym x φ)) := by
  have h₃ := tdef_mp h (tdef_of_prop (prop_vp_to_psi_to_vp φ (.var x)))
  have h₄ := tdef_of_prop (defSym := defSym) (Γ := Γ) (prop_vp_to_vp (.var x))
  have h₅ := tdef_rule2
    (prop_vp_to_psi_si_vp_to_chi_implies_vp_to_psi_si_chi_mp (.var x) (.var x) φ) h₄ h₃
  have h₆ : (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedness defSym (.var x)) (Pattern.memPat defSym x φ)) := by
    rw [Pattern.memPat_def]
    exact tdef_imp_compat_ceil h₅
  exact tdef_gen x (tdef_mp (tdef_ax (.definedness_var x)) h₆)

/-- Symmetry of membership between element variables in `𝒯_def`: `Γ ⊢ (x ∈ y) ↔ (y ∈ x)`
(`membership.tex:102-104`). -/
theorem tdef_mem_var_comm {defSym : Sym} {Γ : Set (Pattern Sym V)} (x y : V) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.memPat defSym x (.var y)).iff (Pattern.memPat defSym y (.var x))) := by
  rw [Pattern.memPat_def defSym y (.var x)]
  exact tdef_mem_iff_ceil_and_var x (.var y)

/-- Defined equality of element variables implies variable membership in `𝒯_def`:
`Γ ⊢ (x =_def y) → (x ∈ y)` (`membership.tex:102-106`). -/
theorem tdef_eqdef_imp_mem_var {defSym : Sym} {Γ : Set (Pattern Sym V)} (x y : V) :
    (tdefCalculus defSym).Provable Γ
      (.imp (Pattern.definedEq defSym (.var x) (.var y))
        (Pattern.memPat defSym x (.var y))) := by
  have h₁ := tdef_useful_mem_intro (defSym := defSym) (Γ := Γ) (.var x) (.var y)
  have h₄ := tdef_mp (tdef_ceil_var_or x (.var y)) (tdef_imp_compat_ceil h₁)
  have h₆ := tdef_mp h₄
    (tdef_ceil_or_imp (.neg ((Pattern.var x).iff (.var y))) (.and (.var x) (.var y)))
  have h₇ := tdef_iff_mp
    (tdef_of_prop (defSym := defSym) (Γ := Γ)
      (prop_vpsaupsi_negvptopsi
        (Pattern.definedness defSym (.neg ((Pattern.var x).iff (.var y))))
        (Pattern.definedness defSym (.and (.var x) (.var y)))))
  rw [Pattern.definedEq_def, Pattern.totality_def, Pattern.memPat_def]
  exact tdef_mp h₆ h₇

/-- Characterization of defined equality of element variables via negated membership in negated
variables in `𝒯_def`: `Γ ⊢ (x =_def y) ↔ ¬(x ∈ ¬y) ∧ ¬(y ∈ ¬x)` (`membership.tex:135-139`). -/
theorem tdef_eqdef_var_iff_neg_mem_neg {defSym : Sym} {Γ : Set (Pattern Sym V)} (x y : V) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.definedEq defSym (.var x) (.var y)).iff
        (.and (.neg (Pattern.memPat defSym x (.neg (.var y))))
          (.neg (Pattern.memPat defSym y (.neg (.var x)))))) := by
  have h₂ := tdef_iff_compat_ceil
    (tdef_useful_mem_neg_2 (defSym := defSym) (Γ := Γ) (.var x) (.var y))
  have h₃ : (tdefCalculus defSym).Provable Γ
      ((Pattern.definedness defSym
          (.or (.and (.var x) (.neg (.var y))) (.and (.neg (.var x)) (.var y)))).iff
        (.or (Pattern.memPat defSym x (.neg (.var y)))
          (Pattern.definedness defSym (.and (.neg (.var x)) (.var y))))) := by
    rw [Pattern.memPat_def]
    exact tdef_ceil_or_iff (.and (.var x) (.neg (.var y))) (.and (.neg (.var x)) (.var y))
  have h₄ := tdef_cong_dnd.or_right (χ := Pattern.memPat defSym x (.neg (.var y)))
    (tdef_iff_symm (tdef_mem_iff_ceil_and_var (defSym := defSym) (Γ := Γ) y (.neg (.var x))))
  have h₆ := tdef_iff_trans h₂ (tdef_iff_trans h₃ h₄)
  have h₇ : (tdefCalculus defSym).Provable Γ
      ((Pattern.definedEq defSym (.var x) (.var y)).iff
        (.neg (.or (Pattern.memPat defSym x (.neg (.var y)))
          (Pattern.memPat defSym y (.neg (.var x)))))) := by
    rw [Pattern.definedEq_def, Pattern.totality_def]
    exact tdef_cong_dnd.neg h₆
  exact tdef_iff_trans h₇
    (tdef_iff_symm (tdef_of_prop (prop_de_morgan_and_dnd
      (Pattern.memPat defSym x (.neg (.var y))) (Pattern.memPat defSym y (.neg (.var x))))))

/-- Exhaustiveness of membership in `φ` or `¬φ` in `𝒯_def`: `Γ ⊢ (x ∈ φ) ∨ (x ∈ ¬φ)`
(`membership.tex:161-163`). -/
theorem tdef_mem_or_mem_neg {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      (.or (Pattern.memPat defSym x φ) (Pattern.memPat defSym x (.neg φ))) := by
  have h₁ := tdef_psi_topsisivp_sau_psisinegvp (defSym := defSym) (Γ := Γ) φ (.var x)
  have h₄ := tdef_mp (tdef_ax (.definedness_var x)) (tdef_imp_compat_ceil h₁)
  rw [Pattern.memPat_def, Pattern.memPat_def]
  exact tdef_mp h₄ (tdef_ceil_or_imp (.and (.var x) φ) (.and (.var x) (.neg φ)))

/-- Negated membership implies membership in the negated pattern in `𝒯_def`:
`Γ ⊢ ¬(x ∈ φ) → (x ∈ ¬φ)` (`membership.tex:161-164`). -/
theorem tdef_neg_mem_imp_mem_neg {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      (.imp (.neg (Pattern.memPat defSym x φ)) (Pattern.memPat defSym x (.neg φ))) :=
  tdef_mp (tdef_mem_or_mem_neg x φ)
    (tdef_iff_mp (tdef_of_prop (prop_vpsaupsi_negvptopsi
      (Pattern.memPat defSym x φ) (Pattern.memPat defSym x (.neg φ)))))

/-- Negated membership in `¬φ` implies membership in `φ` in `𝒯_def`:
`Γ ⊢ ¬(x ∈ ¬φ) → (x ∈ φ)` (`membership.tex:161-165`). -/
theorem tdef_neg_mem_neg_imp_mem {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      (.imp (.neg (Pattern.memPat defSym x (.neg φ))) (Pattern.memPat defSym x φ)) :=
  tdef_syllogism (tdef_neg_mem_imp_mem_neg x (.neg φ))
    (tdef_mem_compat_imp x (tdef_iff_mp (tdef_of_prop (prop_negnegvp_dnd_vp φ))))

/-- Equivalence distributing membership over disjunction in `𝒯_def`:
`Γ ⊢ (x ∈ (φ ∨ ψ)) ↔ (x ∈ φ) ∨ (x ∈ ψ)` (`membership.tex:161-166`). -/
theorem tdef_mem_or_iff {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      ((Pattern.memPat defSym x (.or φ ψ)).iff
        (.or (Pattern.memPat defSym x φ) (Pattern.memPat defSym x ψ))) := by
  have h₁ := tdef_ceil_or_iff (defSym := defSym) (Γ := Γ) (.and (.var x) φ) (.and (.var x) ψ)
  have h₃ := tdef_iff_compat_ceil
    (tdef_of_prop (defSym := defSym) (Γ := Γ) (prop_distrib_si_sau (.var x) φ ψ))
  rw [Pattern.memPat_def, Pattern.memPat_def, Pattern.memPat_def]
  exact tdef_iff_trans h₃ h₁

/-- Defined equality distributing membership over disjunction in `𝒯_def`:
`Γ ⊢ (x ∈ (φ ∨ ψ)) =_def ((x ∈ φ) ∨ (x ∈ ψ))` (`membership.tex:161-168`). -/
theorem tdef_mem_or_eqdef {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ ψ : Pattern Sym V) :
    (tdefCalculus defSym).Provable Γ
      (Pattern.definedEq defSym (Pattern.memPat defSym x (.or φ ψ))
        (.or (Pattern.memPat defSym x φ) (Pattern.memPat defSym x ψ))) :=
  tdef_dnd_iff_equal.mp (tdef_mem_or_iff x φ ψ)

/-- Commutation of membership with existential quantification for distinct variables `x ≠ y` in
`𝒯_def`: over an infinite variable supply `V`, `Γ ⊢ (x ∈ ∃ y, φ) =_def ∃ y, (x ∈ φ)`
(`membership.tex:211-215`). -/
theorem tdef_mem_exists [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)} {x y : V}
    (φ : Pattern Sym V) (hne : x ≠ y) :
    (tdefCalculus defSym).Provable Γ
      (Pattern.definedEq defSym (Pattern.memPat defSym x (.ex y φ))
        (.ex y (Pattern.memPat defSym x φ))) := by
  have hy : y ∉ (Pattern.var x : Pattern Sym V).freeVars := by simp [Ne.symm hne]
  have h₁ := tdef_and_exists_iff_exists_and (defSym := defSym) (Γ := Γ) (ψ := φ) hy
  have h₂ : (tdefCalculus defSym).Provable Γ
      ((Pattern.memPat defSym x (.ex y φ)).iff
        (Pattern.definedness defSym (.ex y (.and (.var x) φ)))) := by
    rw [Pattern.memPat_def]
    exact tdef_iff_compat_ceil h₁
  have h₃ : (tdefCalculus defSym).Provable Γ
      ((Pattern.definedness defSym (.ex y (.and (.var x) φ))).iff
        (.ex y (Pattern.memPat defSym x φ))) := by
    rw [Pattern.memPat_def]
    exact tdef_iff_symm (tdef_exists_ceil_iff_ceil_exists y (.and (.var x) φ))
  exact tdef_dnd_iff_equal.mp (tdef_iff_trans h₂ h₃)

end MembershipTdef

/-! ### Subsection 2.2.10b: Membership with `(Singletons)` and `(Existence)`
(`membership-singleton.tex:1-195`) -/

section MembershipSingleton

variable {Sym : Type v} {V : Type u}

private theorem tdefSing_of_tdef {defSym : Sym} {Γ : Set (Pattern Sym V)} {β : Pattern Sym V}
    (h : (tdefCalculus defSym).Provable Γ β) :
    (tdefSingletonCalculus defSym).Provable Γ β :=
  (HilbertCalculus.isWeakerThan_def _ _ ▸ tdef_weaker_tdefSingleton defSym) Γ β h

private theorem tdefSing_of_prop {defSym : Sym} {Γ : Set (Pattern Sym V)} {β : Pattern Sym V}
    (h : propGcCalculus.Provable ∅ β) :
    (tdefSingletonCalculus defSym).Provable Γ β :=
  liftThm (propGc_weaker_tdefSingleton defSym) h

private theorem tdefSing_rule1 {defSym : Sym} {Γ : Set (Pattern Sym V)} {α β : Pattern Sym V}
    (hr : propGcCalculus.Provable {α} β)
    (hα : (tdefSingletonCalculus defSym).Provable Γ α) :
    (tdefSingletonCalculus defSym).Provable Γ β :=
  liftRule1 (propGc_weaker_tdefSingleton defSym) hr hα

private theorem tdefSing_rule2 {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {α₁ α₂ β : Pattern Sym V} (hr : propGcCalculus.Provable {α₁, α₂} β)
    (h₁ : (tdefSingletonCalculus defSym).Provable Γ α₁)
    (h₂ : (tdefSingletonCalculus defSym).Provable Γ α₂) :
    (tdefSingletonCalculus defSym).Provable Γ β :=
  liftRule2 (propGc_weaker_tdefSingleton defSym) hr h₁ h₂

private theorem tdefSing_iff_intro {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {φ ψ : Pattern Sym V}
    (h₁ : (tdefSingletonCalculus defSym).Provable Γ (.imp φ ψ))
    (h₂ : (tdefSingletonCalculus defSym).Provable Γ (.imp ψ φ)) :
    (tdefSingletonCalculus defSym).Provable Γ (φ.iff ψ) :=
  tdefSing_rule2 (prop_imp_and_imp_to_iff φ ψ) h₁ h₂

private theorem tdefSing_iff_mp {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefSingletonCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefSingletonCalculus defSym).Provable Γ (.imp φ ψ) :=
  tdefSing_rule1 (prop_iff_to_imp_left φ ψ) h

private theorem tdefSing_iff_symm {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (h : (tdefSingletonCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefSingletonCalculus defSym).Provable Γ (ψ.iff φ) :=
  tdefSing_rule1 (prop_sim_symm φ ψ) h

private theorem tdefSing_iff_trans {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {φ ψ χ : Pattern Sym V}
    (h₁ : (tdefSingletonCalculus defSym).Provable Γ (φ.iff ψ))
    (h₂ : (tdefSingletonCalculus defSym).Provable Γ (ψ.iff χ)) :
    (tdefSingletonCalculus defSym).Provable Γ (φ.iff χ) :=
  tdefSing_rule2 (prop_sim_trans φ ψ χ) h₁ h₂

private theorem tdefSing_mp_iff {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (hiff : (tdefSingletonCalculus defSym).Provable Γ (φ.iff ψ))
    (hφ : (tdefSingletonCalculus defSym).Provable Γ φ) :
    (tdefSingletonCalculus defSym).Provable Γ ψ :=
  tdefSing_rule2 (prop_vpdndpsi_imp_vp_to_psi φ ψ) hiff hφ

private theorem tdefSing_mpr_iff {defSym : Sym} {Γ : Set (Pattern Sym V)} {φ ψ : Pattern Sym V}
    (hiff : (tdefSingletonCalculus defSym).Provable Γ (φ.iff ψ))
    (hψ : (tdefSingletonCalculus defSym).Provable Γ ψ) :
    (tdefSingletonCalculus defSym).Provable Γ φ :=
  tdefSing_rule2 (prop_vpdndpsi_imp_psi_to_vp φ ψ) hiff hψ

private theorem tdefSing_contrapos {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {φ ψ : Pattern Sym V} (h : (tdefSingletonCalculus defSym).Provable Γ (.imp φ ψ)) :
    (tdefSingletonCalculus defSym).Provable Γ (.imp (.neg ψ) (.neg φ)) :=
  tdefSing_rule1 (prop_rec_ax3_rule φ ψ) h

private theorem tdefSing_dnd_to_eqdef {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {φ ψ : Pattern Sym V}
    (h : (tdefSingletonCalculus defSym).Provable Γ (φ.iff ψ)) :
    (tdefSingletonCalculus defSym).Provable Γ (Pattern.definedEq defSym φ ψ) :=
  liftRule1 (tdef_weaker_tdefSingleton defSym)
    (tdef_dnd_iff_equal.mp (.hyp (Set.mem_singleton (φ.iff ψ)))) h

/-- Disjunctive membership elimination in `tdefSingletonCalculus`:
`Γ ⊢ ¬(x ∈ φ) ∨ (¬x ∨ φ)` (`membership-singleton.tex:12-14`). -/
theorem tdefSing_singleton_mem_elim {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefSingletonCalculus defSym).Provable Γ
      (.or (.neg (Pattern.memPat defSym x φ)) (.or (.neg (.var x)) φ)) := by
  have h₁ := tdefSing_ax (defSym := defSym) (Γ := Γ) (.singletons x φ)
  have h₂ : (tdefSingletonCalculus defSym).Provable Γ
      (.imp (.and (.var x) (.neg φ)) (Pattern.memPat defSym x (.neg φ))) := by
    rw [Pattern.memPat_def]
    exact tdefSing_ax (.base (.imp_definedness (.and (.var x) (.neg φ))))
  have h₃ := tdefSing_contrapos h₂
  have h₄ := tdefSing_iff_mp (defSym := defSym) (Γ := Γ)
    (tdefSing_of_tdef (tdef_neg_psisinegvp_dnd_negpsisauvp φ (.var x)))
  have h₆ := tdefSing_expansion (.neg (Pattern.memPat defSym x φ)) (tdefSing_syllogism h₃ h₄)
  exact tdefSing_mp h₁ h₆

/-- Negated conjunction of membership and negated pattern witness in `tdefSingletonCalculus`:
`Γ ⊢ ¬((x ∈ φ) ∧ (x ∧ ¬φ))` (`membership-singleton.tex:12-15`). -/
theorem tdefSing_singleton_mem_elim_2 {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefSingletonCalculus defSym).Provable Γ
      (.neg (.and (Pattern.memPat defSym x φ) (.and (.var x) (.neg φ)))) := by
  have h₁ := tdefSing_singleton_mem_elim (defSym := defSym) (Γ := Γ) x φ
  have h₂ := tdefSing_of_tdef
    (tdef_neg_psisinegvp_dnd_negpsisauvp (defSym := defSym) (Γ := Γ) φ (.var x))
  have h₃ := tdefSing_rule1 (prop_sim_pairs_or_right _ _ (.neg (Pattern.memPat defSym x φ))) h₂
  have h₄ := tdefSing_mpr_iff h₃ h₁
  exact tdefSing_mp_iff
    (tdefSing_of_prop (prop_de_morgan_or_dnd (Pattern.memPat defSym x φ) (.and (.var x) (.neg φ))))
    h₄

/-- Membership-and-variable elimination in `tdefSingletonCalculus`: `Γ ⊢ (x ∈ φ) ∧ x → φ`
(`membership-singleton.tex:12-17`). -/
theorem tdefSing_mem_and_var_imp {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefSingletonCalculus defSym).Provable Γ
      (.imp (.and (Pattern.memPat defSym x φ) (.var x)) φ) := by
  have h₁ := tdefSing_singleton_mem_elim (defSym := defSym) (Γ := Γ) x φ
  have h₂ := tdefSing_mp_iff
    (tdefSing_of_prop (prop_sau_assoc (.neg (Pattern.memPat defSym x φ)) (.neg (.var x)) φ)) h₁
  have h₃ := tdefSing_of_prop (defSym := defSym) (Γ := Γ)
    (prop_de_morgan_or_dnd (Pattern.memPat defSym x φ) (.var x))
  have h₄ := tdefSing_rule1 (prop_sim_pairs_or_left _ _ φ) h₃
  have h₅ := tdefSing_mp_iff h₄ h₂
  exact tdefSing_mpr_iff
    (tdefSing_of_prop (prop_def_imp_or (.and (Pattern.memPat defSym x φ) (.var x)) φ)) h₅

/-- Disjointness of membership in `φ` and `¬φ` in `tdefSingletonCalculus`:
`Γ ⊢ ¬((x ∈ φ) ∧ (x ∈ ¬φ))` (`membership-singleton.tex:57-59`). -/
theorem tdefSing_not_mem_and_mem_neg {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefSingletonCalculus defSym).Provable Γ
      (.neg (.and (Pattern.memPat defSym x φ) (Pattern.memPat defSym x (.neg φ)))) :=
  tdefSing_mp (tdefSing_ax (.singletons x φ))
    (tdefSing_iff_mp (tdefSing_of_prop
      (prop_de_morgan_or_dnd (Pattern.memPat defSym x φ) (Pattern.memPat defSym x (.neg φ)))))

/-- Membership in `¬φ` implies negated membership in `φ` in `tdefSingletonCalculus`:
`Γ ⊢ (x ∈ ¬φ) → ¬(x ∈ φ)` (`membership-singleton.tex:57-60`). -/
theorem tdefSing_mem_neg_imp_neg_mem {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefSingletonCalculus defSym).Provable Γ
      (.imp (Pattern.memPat defSym x (.neg φ)) (.neg (Pattern.memPat defSym x φ))) :=
  tdefSing_mp (tdefSing_ax (.singletons x φ))
    (tdefSing_iff_mp (tdefSing_of_tdef
      (tdef_negvp_sau_negpsi_dnd_psi_to_negvp
        (Pattern.memPat defSym x φ) (Pattern.memPat defSym x (.neg φ)))))

/-- Equivalence commuting membership with negation in `tdefSingletonCalculus`:
`Γ ⊢ (x ∈ ¬φ) ↔ ¬(x ∈ φ)` (`membership-singleton.tex:57-61`). -/
theorem tdefSing_mem_neg_iff_neg_mem {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefSingletonCalculus defSym).Provable Γ
      ((Pattern.memPat defSym x (.neg φ)).iff (.neg (Pattern.memPat defSym x φ))) :=
  tdefSing_iff_intro (tdefSing_mem_neg_imp_neg_mem x φ)
    (tdefSing_of_tdef (tdef_neg_mem_imp_mem_neg x φ))

/-- Defined equality commuting membership with negation in `tdefSingletonCalculus`:
`Γ ⊢ (x ∈ ¬φ) =_def ¬(x ∈ φ)` (`membership-singleton.tex:57-62`). -/
theorem tdefSing_mem_neg_eqdef_neg_mem {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefSingletonCalculus defSym).Provable Γ
      (Pattern.definedEq defSym (Pattern.memPat defSym x (.neg φ))
        (.neg (Pattern.memPat defSym x φ))) :=
  tdefSing_dnd_to_eqdef (tdefSing_mem_neg_iff_neg_mem x φ)

/-- Equivalence expressing membership via negated membership in `¬φ` in `tdefSingletonCalculus`:
`Γ ⊢ (x ∈ φ) ↔ ¬(x ∈ ¬φ)` (`membership-singleton.tex:57-63`). -/
theorem tdefSing_mem_iff_neg_mem_neg {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefSingletonCalculus defSym).Provable Γ
      ((Pattern.memPat defSym x φ).iff (.neg (Pattern.memPat defSym x (.neg φ)))) := by
  have h₁ := tdefSing_mem_neg_iff_neg_mem (defSym := defSym) (Γ := Γ) x (.neg φ)
  have h₃ := tdefSing_of_tdef
    (tdef_mem_compat_iff (defSym := defSym) (Γ := Γ) x
      (tdef_rule1 (prop_sim_symm (.neg (.neg φ)) φ)
        (liftThm (propGc_weaker_tdef defSym) (prop_negnegvp_dnd_vp φ))))
  exact tdefSing_iff_trans h₃ h₁

/-- Defined equality expressing membership via negated membership in `¬φ` in
`tdefSingletonCalculus`: `Γ ⊢ (x ∈ φ) =_def ¬(x ∈ ¬φ)` (`membership-singleton.tex:57-65`). -/
theorem tdefSing_mem_eqdef_neg_mem_neg {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ : Pattern Sym V) :
    (tdefSingletonCalculus defSym).Provable Γ
      (Pattern.definedEq defSym (Pattern.memPat defSym x φ)
        (.neg (Pattern.memPat defSym x (.neg φ)))) :=
  tdefSing_dnd_to_eqdef (tdefSing_mem_iff_neg_mem_neg x φ)

/-- Equivalence between variable membership and defined variable equality in
`tdefSingletonCalculus`: `Γ ⊢ (x ∈ y) ↔ (x =_def y)` (`membership-singleton.tex:103-105`). -/
theorem tdefSing_mem_var_iff_eqdef {defSym : Sym} {Γ : Set (Pattern Sym V)} (x y : V) :
    (tdefSingletonCalculus defSym).Provable Γ
      ((Pattern.memPat defSym x (.var y)).iff (Pattern.definedEq defSym (.var x) (.var y))) := by
  have h₁ := tdefSing_of_tdef (tdef_eqdef_var_iff_neg_mem_neg (defSym := defSym) (Γ := Γ) x y)
  have h₂ := tdefSing_mem_iff_neg_mem_neg (defSym := defSym) (Γ := Γ) x (.var y)
  have h₃ := tdefSing_mem_iff_neg_mem_neg (defSym := defSym) (Γ := Γ) y (.var x)
  have h₄ := tdefSing_rule2 (prop_sim_pairs_and _ _ _ _) h₂ h₃
  have h₅ := tdefSing_rule2 (prop_sim_trans_2 _ _ _) h₄ h₁
  have h₆ := tdefSing_of_tdef (tdef_mem_var_comm (defSym := defSym) (Γ := Γ) x y)
  have h₇ := tdefSing_rule1 (prop_sim_pairs_and_right _ _ (Pattern.memPat defSym x (.var y))) h₆
  have h₈ := tdefSing_iff_symm (defSym := defSym) (Γ := Γ)
    (tdefSing_of_prop (prop_si_idemp (Pattern.memPat defSym x (.var y))))
  exact tdefSing_iff_trans (tdefSing_iff_trans h₈ h₇) h₅

/-- Defined equality between variable membership and defined variable equality in
`tdefSingletonCalculus`: `Γ ⊢ (x ∈ y) =_def (x =_def y)` (`membership-singleton.tex:103-107`). -/
theorem tdefSing_mem_var_eqdef_eqdef {defSym : Sym} {Γ : Set (Pattern Sym V)} (x y : V) :
    (tdefSingletonCalculus defSym).Provable Γ
      (Pattern.definedEq defSym (Pattern.memPat defSym x (.var y))
        (Pattern.definedEq defSym (.var x) (.var y))) :=
  tdefSing_dnd_to_eqdef (tdefSing_mem_var_iff_eqdef x y)

/-- Universal membership implies variable-to-pattern implication in `tdefSingletonCalculus`: over
an infinite variable supply `V`, `Γ ⊢ ∀ x, (x ∈ φ)` implies `Γ ⊢ x → φ`
(`membership-singleton.tex:128-131`). -/
theorem tdefSing_forall_mem_imp_var_imp [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} {x : V} {φ : Pattern Sym V}
    (h : (tdefSingletonCalculus defSym).Provable Γ (.all x (Pattern.memPat defSym x φ))) :
    (tdefSingletonCalculus defSym).Provable Γ (.imp (.var x) φ) := by
  have h₂ := tdefSing_of_tdef
    (tdef_forall_quant_x (defSym := defSym) (Γ := Γ) x (Pattern.memPat defSym x φ))
  have h₃ := tdefSing_mp h h₂
  have h₄ := tdefSing_singleton_mem_elim (defSym := defSym) (Γ := Γ) x φ
  have h₆ := tdefSing_mpr_iff
    (tdefSing_of_prop (prop_def_imp_or (Pattern.memPat defSym x φ) (.or (.neg (.var x)) φ))) h₄
  have h₇ := tdefSing_mp h₃ h₆
  exact tdefSing_mpr_iff (tdefSing_of_prop (prop_def_imp_or (.var x) φ)) h₇

/-- Universal membership introduction and elimination characterization in `tdefSingletonCalculus`:
over an infinite variable supply `V`, whenever `x ∉ φ.freeVars`, `Γ ⊢ φ` holds if and only if
`Γ ⊢ ∀ x, (x ∈ φ)` (`membership-singleton.tex:128-134`). -/
theorem tdefSing_provable_iff_forall_mem [Infinite V] {defSym : Sym}
    {Γ : Set (Pattern Sym V)} {x : V} {φ : Pattern Sym V} (hx : x ∉ φ.freeVars) :
    (tdefSingletonCalculus defSym).Provable Γ φ ↔
      (tdefSingletonCalculus defSym).Provable Γ (.all x (Pattern.memPat defSym x φ)) := by
  constructor
  · intro h
    exact liftRule1 (tdef_weaker_tdefSingleton defSym)
      (tdef_mem_intro x (.hyp (Set.mem_singleton φ))) h
  · intro h
    have h₂ := tdefSing_forall_mem_imp_var_imp h
    have h₃ := liftRule1 (tdef_weaker_tdefSingleton defSym)
      (tdef_exists_quant_rule hx (.hyp (Set.mem_singleton (Pattern.imp (.var x) φ)))) h₂
    exact tdefSing_mp (tdefSing_ax (.existence x)) h₃

/-- Equivalence distributing membership over conjunction in `tdefSingletonCalculus`:
`Γ ⊢ (x ∈ (φ ∧ ψ)) ↔ (x ∈ φ) ∧ (x ∈ ψ)` (`membership-singleton.tex:166-168`). -/
theorem tdefSing_mem_and_iff {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ ψ : Pattern Sym V) :
    (tdefSingletonCalculus defSym).Provable Γ
      ((Pattern.memPat defSym x (.and φ ψ)).iff
        (.and (Pattern.memPat defSym x φ) (Pattern.memPat defSym x ψ))) := by
  have h₁ := tdefSing_of_tdef
    (tdef_mem_compat_iff (defSym := defSym) (Γ := Γ) x
      (liftThm (propGc_weaker_tdef defSym) (prop_vpsipsi_demorgan φ ψ)))
  have h₂ := tdefSing_mem_neg_iff_neg_mem (defSym := defSym) (Γ := Γ) x (.or (.neg φ) (.neg ψ))
  have h₃ := tdefSing_iff_trans h₁ h₂
  have h₄ := tdefSing_of_tdef (tdef_mem_or_iff (defSym := defSym) (Γ := Γ) x (.neg φ) (.neg ψ))
  have h₅ := tdefSing_rule1 (prop_gamma_dnd_cong_neg _ _) h₄
  have h₆ := tdefSing_iff_trans h₃ h₅
  have h₇ := tdefSing_iff_symm (defSym := defSym) (Γ := Γ)
    (tdefSing_of_prop (prop_de_morgan_and_dnd
      (Pattern.memPat defSym x (.neg φ)) (Pattern.memPat defSym x (.neg ψ))))
  have h₈ := tdefSing_iff_trans h₆ h₇
  exact tdefSing_iff_trans h₈
    (tdefSing_rule2 (prop_sim_pairs_and _ _ _ _)
      (tdefSing_iff_symm (tdefSing_mem_iff_neg_mem_neg x φ))
      (tdefSing_iff_symm (tdefSing_mem_iff_neg_mem_neg x ψ)))

/-- Defined equality distributing membership over conjunction in `tdefSingletonCalculus`:
`Γ ⊢ (x ∈ (φ ∧ ψ)) =_def ((x ∈ φ) ∧ (x ∈ ψ))` (`membership-singleton.tex:166-170`). -/
theorem tdefSing_mem_and_eqdef {defSym : Sym} {Γ : Set (Pattern Sym V)} (x : V)
    (φ ψ : Pattern Sym V) :
    (tdefSingletonCalculus defSym).Provable Γ
      (Pattern.definedEq defSym (Pattern.memPat defSym x (.and φ ψ))
        (.and (Pattern.memPat defSym x φ) (Pattern.memPat defSym x ψ))) :=
  tdefSing_dnd_to_eqdef (tdefSing_mem_and_iff x φ ψ)

end MembershipSingleton

/-! ### Section 2.3: `𝒢ᶜ` is Weaker than `𝒯_def` (`Gc-weaker-new-system.tex:1-53`) -/

section GcWeakerTdef

variable {Sym : Type v} {V : Type u}

private theorem tdef_closed_gcRule [Infinite V] {defSym : Sym} {Γ : Set (Pattern Sym V)}
    {r : DeductionRule Sym V} (hr : IsGcRule r)
    (hprem : ∀ p ∈ r.premises, (tdefCalculus defSym).Provable Γ p) :
    (tdefCalculus defSym).Provable Γ r.conclusion := by
  cases hr with
  | prop hp => exact .rule (by rw [rules_tdefCalculus]; exact .prop hp) hprem
  | ex_rule x φ ψ hx => exact tdef_exists_quant_rule hx (hprem (.imp φ ψ) (by simp))
  | all_rule x φ ψ hx => exact tdef_forall_quant_rule hx (hprem (.imp φ ψ) (by simp))
  | app ha => exact .rule (by rw [rules_tdefCalculus]; exact .app ha) hprem

private def tdefThmsWithGcRules (defSym : Sym) (Γ : Set (Pattern Sym V)) :
    HilbertCalculus Sym V where
  axioms := {φ | (tdefCalculus defSym).Provable Γ φ}
  rules := gcCalculus.rules

private theorem isClosedUnderRules_tdef_gc [Infinite V] (defSym : Sym)
    (Γ : Set (Pattern Sym V)) :
    IsClosedUnderRules {φ | (tdefCalculus defSym).Provable Γ φ} gcCalculus.rules := by
  have heq :
      {φ | (tdefThmsWithGcRules defSym Γ).Provable ∅ φ} =
        {φ | (tdefCalculus defSym).Provable Γ φ} := by
    ext φ
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      induction h with
      | hyp hmem => exact False.elim (Set.notMem_empty _ hmem)
      | ax hax => exact hax
      | rule hr _ ih =>
        rw [tdefThmsWithGcRules, rules_gcCalculus] at hr
        exact tdef_closed_gcRule hr ih
    · intro h
      exact .ax h
  have hcl := HilbertCalculus.isClosedUnderRules_provable (tdefThmsWithGcRules defSym Γ) ∅
  rwa [heq] at hcl

/-- Deductive inclusion `𝒢ᶜ ≲ 𝒯_def`: over an infinite variable supply `V`, every `Γ`-theorem of
`gcCalculus` is a `Γ`-theorem of `tdefCalculus defSym` (`Gc-weaker-new-system.tex:7-9`). -/
theorem gc_weaker_tdef [Infinite V] (defSym : Sym) :
    (gcCalculus (Sym := Sym) (V := V)).IsWeakerThan (tdefCalculus defSym) := by
  refine prelim_weaker_of_axioms_and_rules ?_ (isClosedUnderRules_tdef_gc defSym)
  intro φ hφ
  rw [axioms_gcCalculus] at hφ
  cases hφ with
  | prop hp => exact tdef_ax (.prop hp)
  | ex_quantifier x y α hff => exact tdef_existential_specification hff
  | all_quantifier x y α hff => exact tdef_universal_specification hff
  | prop_bot_right α => exact tdef_propagation_bot_right α
  | prop_bot_left α => exact tdef_propagation_bot_left α
  | prop_or_left α β γ => exact tdef_ax (.prop_or_left α β γ)
  | prop_or_right α β γ => exact tdef_ax (.prop_or_right α β γ)
  | prop_ex_left x α β hx => exact tdef_ax (.prop_ex_left x α β hx)
  | prop_ex_right x α β hx => exact tdef_ax (.prop_ex_right x α β hx)

/-- Deductive inclusion `ℋ ≲ 𝒯_def`: over an infinite variable supply `V`, every `Γ`-theorem of
the standard Hilbert system `hCalculus` is a `Γ`-theorem of `tdefCalculus defSym`, combining
`\label{P-weaker-Gc}` (`Gc-equiv-H.tex:14-16`) and `\label{Gc-weaker-MGc}`
(`Gc-weaker-new-system.tex:7-9`). -/
theorem h_weaker_tdef [Infinite V] (defSym : Sym) :
    (hCalculus (Sym := Sym) (V := V)).IsWeakerThan (tdefCalculus defSym) :=
  h_weaker_gc.trans (gc_weaker_tdef defSym)

end GcWeakerTdef

end Papers.arxiv_2506_13801
