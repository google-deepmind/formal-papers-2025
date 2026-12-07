module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Benzmüller, "Faithful Logic
   Embeddings in HOL -- Deep and Shallow", arXiv:2502.19311 (v3),
   https://arxiv.org/abs/2502.19311. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19311.Embeddings

/-!
# Faithfulness and Soundness Between Deep and Shallow Modal Embeddings

Formalization of the mutual faithfulness theorems, minimal-shallow surjectivity (soundness)
theorems, maximal-shallow surjectivity counterexamples, and S5 faithfulness results for the deep,
maximal shallow, and minimal shallow embeddings of propositional modal logic in HOL from
Christoph Benzmüller, *Faithful Logic Embeddings in HOL -- Deep and Shallow*
(`arXiv:2502.19311v3`).

## Main declarations

- `dpToShMax`, `dpToShMin`: recursive translations from `PmlFormula` to `MaxShallowFormula` and
  `MinShallowFormula`, with `_def`, `@[simp, grind =]` constructor equations, and derived
  connective equations.
- `faithful1a`, `faithful1a_forall`, `faithful1b_on`, `faithful1b`: mutual faithfulness between
  deep and maximal shallow embeddings.
- `faithful2`, `faithful2_forall`, `faithful3`, `faithful3_forall`: faithfulness between the deep
  / maximal shallow embeddings (on `Set.univ`) and the minimal shallow embedding.
- `sound1`, `sound1_on`, `sound2`: surjectivity / soundness characterizations for `ValM` in terms
  of `dpToShMin` and `ValD` / `ValDOn` / `ValM`.
- `not_sound3_maxShallow`, `not_sound4_maxShallow`: refutation of the analogous surjectivity
  claims for `MaxShallowFormula` whenever `Nonempty w`.
- `ValDS5On`, `ValDS5`, `ValSS5On`, `ValSS5`, `ValMS5`, `valDS5On_iff_valSS5On`,
  `valDS5_iff_valSS5`, `valDS5On_imp_valMS5`, `valDS5_imp_valMS5`,
  `not_valMS5_forall_val_imp_valDS5On`, `not_valMS5_imp_valDS5On`: S5 faithfulness equivalences,
  implications, and the counterexample to the converse from `ValMS5` to `ValDS5On`.

## Source correspondence

Section 7 (`\label{sec:pmlinhol_faithfulness}`, `final.tex` lines 200–223),
`PMLinHOL_faithfulness.thy`, `PMLinHOL_faithfulness_tests.thy`, and `PMLinHOL_joint_tests.thy`
(lines 54–72) of Christoph Benzmüller, "Faithful Logic Embeddings in HOL -- Deep and Shallow",
`arXiv:2502.19311v3`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_19311

universe u v

/-! ### Translation functions from deep to shallow embeddings -/

section Translations

/-- Translation $\llparenthesis \varphi \rrparenthesis$ from deeply embedded formulas
`PmlFormula S` to maximal shallow formulas `MaxShallowFormula S w`. -/
def dpToShMax {S : Type u} {w : Type v} : PmlFormula S → MaxShallowFormula S w
  | .atm a => atmS a
  | .neg φ => negS (dpToShMax φ)
  | .imp φ ψ => impS (dpToShMax φ) (dpToShMax ψ)
  | .box φ => boxS (dpToShMax φ)

/-- Definitional match expansion of `dpToShMax`. -/
lemma dpToShMax_def {S : Type u} {w : Type v} (φ : PmlFormula S) :
    (dpToShMax φ : MaxShallowFormula S w) = match φ with
      | .atm a => atmS a
      | .neg ψ => negS (dpToShMax ψ)
      | .imp ψ χ => impS (dpToShMax ψ) (dpToShMax χ)
      | .box ψ => boxS (dpToShMax ψ) := by
  cases φ <;> rfl
/-- `dpToShMax` maps deep atoms to `atmS`. -/
@[simp, grind =] theorem dpToShMax_atm {S : Type u} {w : Type v} (a : S) :
    (dpToShMax (.atm a) : MaxShallowFormula S w) = atmS a := by rfl
/-- `dpToShMax` commutes with negation. -/
@[simp, grind =] theorem dpToShMax_neg {S : Type u} {w : Type v} (φ : PmlFormula S) :
    (dpToShMax (.neg φ) : MaxShallowFormula S w) = negS (dpToShMax φ) := by rfl
/-- `dpToShMax` maps deep implication to `impS`. -/
@[simp, grind =] theorem dpToShMax_imp {S : Type u} {w : Type v} (φ ψ : PmlFormula S) :
    (dpToShMax (.imp φ ψ) : MaxShallowFormula S w) = impS (dpToShMax φ) (dpToShMax ψ) := by rfl
/-- `dpToShMax` commutes with necessity. -/
@[simp, grind =] theorem dpToShMax_box {S : Type u} {w : Type v} (φ : PmlFormula S) :
    (dpToShMax (.box φ) : MaxShallowFormula S w) = boxS (dpToShMax φ) := by rfl
/-- `dpToShMax` maps derived deep disjunction `orD` to `orS`. -/
@[simp, grind =] theorem dpToShMax_orD {S : Type u} {w : Type v} (φ ψ : PmlFormula S) :
    (dpToShMax (orD φ ψ) : MaxShallowFormula S w) = orS (dpToShMax φ) (dpToShMax ψ) := by
  rw [orD_def, dpToShMax_imp, dpToShMax_neg, orS_def]
/-- `dpToShMax` maps derived deep conjunction `andD` to `andS`. -/
@[simp, grind =] theorem dpToShMax_andD {S : Type u} {w : Type v} (φ ψ : PmlFormula S) :
    (dpToShMax (andD φ ψ) : MaxShallowFormula S w) = andS (dpToShMax φ) (dpToShMax ψ) := by
  rw [andD_def, dpToShMax_neg, dpToShMax_imp, dpToShMax_neg, andS_def]
/-- `dpToShMax` maps derived deep possibility `diaD` to `diaS`. -/
@[simp, grind =] theorem dpToShMax_diaD {S : Type u} {w : Type v} (φ : PmlFormula S) :
    (dpToShMax (diaD φ) : MaxShallowFormula S w) = diaS (dpToShMax φ) := by
  rw [diaD_def, dpToShMax_neg, dpToShMax_box, dpToShMax_neg, diaS_def]
/-- `dpToShMax` maps derived deep verum `topD` to `topS`. -/
@[simp, grind =] theorem dpToShMax_topD {S : Type u} {w : Type v} (p₀ : S) :
    (dpToShMax (topD p₀) : MaxShallowFormula S w) = topS p₀ := by
  rw [topD_def, dpToShMax_imp, dpToShMax_atm, topS_def]
/-- `dpToShMax` maps derived deep falsum `botD` to `botS`. -/
@[simp, grind =] theorem dpToShMax_botD {S : Type u} {w : Type v} (p₀ : S) :
    (dpToShMax (botD p₀) : MaxShallowFormula S w) = botS p₀ := by
  rw [botD_def, dpToShMax_neg, dpToShMax_topD, botS_def]

/-- Translation $\llbracket \varphi \rrbracket$ from deeply embedded formulas `PmlFormula S` to
minimal shallow formulas `MinShallowFormula w` relative to accessibility `R` and valuation `V`. -/
def dpToShMin {S : Type u} {w : Type v} (R : w → w → Prop) (V : S → Set w) :
    PmlFormula S → MinShallowFormula w
  | .atm a => atmM V a
  | .neg φ => negM (dpToShMin R V φ)
  | .imp φ ψ => impM (dpToShMin R V φ) (dpToShMin R V ψ)
  | .box φ => boxM R (dpToShMin R V φ)

/-- Definitional match expansion of `dpToShMin`. -/
lemma dpToShMin_def {S : Type u} {w : Type v} (R : w → w → Prop) (V : S → Set w)
    (φ : PmlFormula S) :
    dpToShMin R V φ = match φ with
      | .atm a => atmM V a
      | .neg ψ => negM (dpToShMin R V ψ)
      | .imp ψ χ => impM (dpToShMin R V ψ) (dpToShMin R V χ)
      | .box ψ => boxM R (dpToShMin R V ψ) := by
  cases φ <;> rfl
/-- `dpToShMin` maps deep atoms to `atmM`. -/
@[simp, grind =] theorem dpToShMin_atm {S : Type u} {w : Type v} (R : w → w → Prop)
    (V : S → Set w) (a : S) : dpToShMin R V (.atm a) = atmM V a := by rfl
/-- `dpToShMin` commutes with negation. -/
@[simp, grind =] theorem dpToShMin_neg {S : Type u} {w : Type v} (R : w → w → Prop)
    (V : S → Set w) (φ : PmlFormula S) :
    dpToShMin R V (.neg φ) = negM (dpToShMin R V φ) := by rfl
/-- `dpToShMin` maps deep implication to `impM`. -/
@[simp, grind =] theorem dpToShMin_imp {S : Type u} {w : Type v} (R : w → w → Prop)
    (V : S → Set w) (φ ψ : PmlFormula S) :
    dpToShMin R V (.imp φ ψ) = impM (dpToShMin R V φ) (dpToShMin R V ψ) := by rfl
/-- `dpToShMin` commutes with necessity. -/
@[simp, grind =] theorem dpToShMin_box {S : Type u} {w : Type v} (R : w → w → Prop)
    (V : S → Set w) (φ : PmlFormula S) :
    dpToShMin R V (.box φ) = boxM R (dpToShMin R V φ) := by rfl
/-- `dpToShMin` maps derived deep disjunction `orD` to `orM`. -/
@[simp, grind =] theorem dpToShMin_orD {S : Type u} {w : Type v} (R : w → w → Prop)
    (V : S → Set w) (φ ψ : PmlFormula S) :
    dpToShMin R V (orD φ ψ) = orM (dpToShMin R V φ) (dpToShMin R V ψ) := by
  rw [orD_def, dpToShMin_imp, dpToShMin_neg, orM_def]
/-- `dpToShMin` maps derived deep conjunction `andD` to `andM`. -/
@[simp, grind =] theorem dpToShMin_andD {S : Type u} {w : Type v} (R : w → w → Prop)
    (V : S → Set w) (φ ψ : PmlFormula S) :
    dpToShMin R V (andD φ ψ) = andM (dpToShMin R V φ) (dpToShMin R V ψ) := by
  rw [andD_def, dpToShMin_neg, dpToShMin_imp, dpToShMin_neg, andM_def]
/-- `dpToShMin` maps derived deep possibility `diaD` to `diaM`. -/
@[simp, grind =] theorem dpToShMin_diaD {S : Type u} {w : Type v} (R : w → w → Prop)
    (V : S → Set w) (φ : PmlFormula S) :
    dpToShMin R V (diaD φ) = diaM R (dpToShMin R V φ) := by
  rw [diaD_def, dpToShMin_neg, dpToShMin_box, dpToShMin_neg, diaM_def]
/-- `dpToShMin` maps derived deep verum `topD` to `topM`. -/
@[simp, grind =] theorem dpToShMin_topD {S : Type u} {w : Type v} (R : w → w → Prop)
    (V : S → Set w) (p₀ : S) : dpToShMin R V (topD p₀) = topM V p₀ := by
  rw [topD_def, dpToShMin_imp, dpToShMin_atm, topM_def]
/-- `dpToShMin` maps derived deep falsum `botD` to `botM`. -/
@[simp, grind =] theorem dpToShMin_botD {S : Type u} {w : Type v} (R : w → w → Prop)
    (V : S → Set w) (p₀ : S) : dpToShMin R V (botD p₀) = botM V p₀ := by
  rw [botD_def, dpToShMin_neg, dpToShMin_topD, botM_def]

end Translations

/-! ### Mutual faithfulness theorems -/

section FaithfulnessTheorems

/-- Pointwise faithfulness between deep and maximal shallow relative truth for any world
$x \in W$ in any model $\langle W, R, V \rangle$. -/
theorem faithful1a {S : Type u} {w : Type v} (φ : PmlFormula S) (W : Set w) (R : w → w → Prop)
    (V : S → Set w) (x : w) (hx : x ∈ W) :
    relativeTruthD W R V x φ ↔ relativeTruthS W R V x (dpToShMax φ) := by
  induction φ generalizing x with
  | atm a =>
    rw [relativeTruthD_atm, dpToShMax_atm, relativeTruthS_iff, atmS_apply]
  | neg φ ih =>
    rw [relativeTruthD_neg, dpToShMax_neg, relativeTruthS_iff, negS_apply, ih x hx,
      relativeTruthS_iff]
  | imp φ ψ ihφ ihψ =>
    rw [relativeTruthD_imp, dpToShMax_imp, relativeTruthS_iff, impS_apply, ihφ x hx, ihψ x hx]
    simp only [relativeTruthS_iff]
  | box φ ih =>
    rw [relativeTruthD_box, dpToShMax_box, relativeTruthS_iff, boxS_apply]
    refine ⟨fun h v hv hxv ↦ ?_, fun h v hv hxv ↦ ?_⟩
    · exact relativeTruthS_iff.mp ((ih v hv).mp (h v hv hxv))
    · exact (ih v hv).mpr (relativeTruthS_iff.mpr (h v hv hxv))

/-- Universally quantified faithfulness between deep and maximal shallow relative truth across
all models $\langle W, R, V \rangle$ and worlds $x \in W$. -/
theorem faithful1a_forall {S : Type u} {w : Type v} (φ : PmlFormula S) :
    ∀ (W : Set w) (R : w → w → Prop) (V : S → Set w), ∀ x ∈ W,
      relativeTruthD W R V x φ ↔ relativeTruthS W R V x (dpToShMax φ) :=
  fun W R V x hx ↦ faithful1a φ W R V x hx

/-- Faithfulness of deep validity `ValDOn` and maximal shallow validity `ValSOn` on a fixed
world type `w`. -/
theorem faithful1b_on {S : Type u} (w : Type v) (φ : PmlFormula S) :
    ValDOn w φ ↔ ValSOn w (dpToShMax φ) := by
  rw [valDOn_iff, valSOn_iff]
  exact ⟨fun h W R V x hx ↦ (faithful1a φ W R V x hx).mp (h W R V x hx),
    fun h W R V x hx ↦ (faithful1a φ W R V x hx).mpr (h W R V x hx)⟩

/-- Faithfulness between universal deep validity `ValD` and universal maximal shallow validity
`ValS` across all world types `w : Type v`. -/
theorem faithful1b {S : Type u} (φ : PmlFormula S) :
    ValD.{u, v} φ ↔ ValS.{u, v} (fun {w : Type v} ↦ dpToShMax (w := w) φ) := by
  rw [valD_iff, valS_iff]
  exact ⟨fun h w ↦ (faithful1b_on w φ).mp (h w), fun h w ↦ (faithful1b_on w φ).mpr (h w)⟩

/-- Pointwise faithfulness between deep relative truth on the full universe `Set.univ` and
minimal shallow relative truth. -/
theorem faithful2 {S : Type u} {w : Type v} (R : w → w → Prop) (V : S → Set w)
    (φ : PmlFormula S) (x : w) :
    relativeTruthD Set.univ R V x φ ↔ relativeTruthM x (dpToShMin R V φ) := by
  induction φ generalizing x with
  | atm a =>
    rw [relativeTruthD_atm, dpToShMin_atm, relativeTruthM_iff, atmM_apply]
  | neg φ ih =>
    rw [relativeTruthD_neg, dpToShMin_neg, relativeTruthM_iff, negM_apply, ih x,
      relativeTruthM_iff]
  | imp φ ψ ihφ ihψ =>
    rw [relativeTruthD_imp, dpToShMin_imp, relativeTruthM_iff, impM_apply, ihφ x, ihψ x]
    simp only [relativeTruthM_iff]
  | box φ ih =>
    rw [relativeTruthD_box, dpToShMin_box, relativeTruthM_iff, boxM_apply]
    refine ⟨fun h v hxv ↦ ?_, fun h v _ hxv ↦ ?_⟩
    · exact relativeTruthM_iff.mp ((ih v).mp (h v trivial hxv))
    · exact (ih v).mpr (relativeTruthM_iff.mpr (h v hxv))

/-- Universally quantified faithfulness between deep relative truth on `Set.univ` and minimal
shallow relative truth across all worlds `x : w`. -/
theorem faithful2_forall {S : Type u} {w : Type v} (R : w → w → Prop) (V : S → Set w)
    (φ : PmlFormula S) :
    ∀ x : w, relativeTruthD Set.univ R V x φ ↔ relativeTruthM x (dpToShMin R V φ) :=
  faithful2 R V φ

/-- Pointwise faithfulness between maximal shallow relative truth on `Set.univ` and minimal
shallow relative truth. -/
theorem faithful3 {S : Type u} {w : Type v} (R : w → w → Prop) (V : S → Set w)
    (φ : PmlFormula S) (x : w) :
    relativeTruthS Set.univ R V x (dpToShMax φ) ↔ relativeTruthM x (dpToShMin R V φ) :=
  (faithful1a φ Set.univ R V x trivial).symm.trans (faithful2 R V φ x)

/-- Universally quantified faithfulness between maximal shallow relative truth on `Set.univ` and
minimal shallow relative truth across all worlds `x : w`. -/
theorem faithful3_forall {S : Type u} {w : Type v} (R : w → w → Prop) (V : S → Set w)
    (φ : PmlFormula S) :
    ∀ x : w,
      relativeTruthS Set.univ R V x (dpToShMax φ) ↔ relativeTruthM x (dpToShMin R V φ) :=
  faithful3 R V φ

end FaithfulnessTheorems

/-! ### Minimal-shallow soundness and maximal-shallow counterexamples -/

section SoundnessAndSurjectivity

/-- Minimal shallow validity `ValM ψ` holds iff `ψ` is the minimal shallow image of a universally
deep-valid formula `φ` (assuming `Nonempty S` so a deep tautology exists). -/
theorem sound1 {S : Type u} [Nonempty S] {w : Type v} (R : w → w → Prop) (V : S → Set w)
    (ψ : MinShallowFormula w) :
    ValM ψ ↔ ∃ φ : PmlFormula S, ψ = dpToShMin R V φ ∧ ValD.{u, v} φ := by
  refine ⟨fun hψ ↦ ?_, fun ⟨φ, hψ, hφ⟩ ↦ ?_⟩
  · let a : S := Classical.arbitrary S
    refine ⟨.imp (.atm a) (.atm a), ?_, ?_⟩
    · funext x
      apply propext
      rw [dpToShMin_imp, dpToShMin_atm, impM_apply, atmM_apply]
      have hx : ψ x := relativeTruthM_iff.mp (valM_iff.mp hψ x)
      exact ⟨fun _ h ↦ h, fun _ ↦ hx⟩
    · rw [valD_iff]
      intro w'
      rw [valDOn_iff]
      intro W R' V' x' _
      rw [relativeTruthD_imp, relativeTruthD_atm]
      exact id
  · rw [hψ, valM_iff]
    intro x
    exact (faithful2 R V φ x).mp (valDOn_iff.mp (valDOn_of_valD hφ w) Set.univ R V x trivial)

/-- Minimal shallow validity `ValM ψ` holds iff `ψ` is the minimal shallow image of a formula `φ`
that is deep-valid on `w` (`ValDOn w φ`). -/
theorem sound1_on {S : Type u} [Nonempty S] {w : Type v} (R : w → w → Prop) (V : S → Set w)
    (ψ : MinShallowFormula w) :
    ValM ψ ↔ ∃ φ : PmlFormula S, ψ = dpToShMin R V φ ∧ ValDOn w φ := by
  refine ⟨fun hψ ↦ ?_, fun ⟨φ, hψ, hφ⟩ ↦ ?_⟩
  · obtain ⟨φ, h1, h2⟩ := (sound1 R V ψ).mp hψ
    exact ⟨φ, h1, valDOn_of_valD h2 w⟩
  · rw [hψ, valM_iff]
    intro x
    exact (faithful2 R V φ x).mp (valDOn_iff.mp hφ Set.univ R V x trivial)

/-- Minimal shallow validity `ValM ψ` holds iff `ψ` is the minimal shallow image of some deep
formula whose minimal shallow translation is valid. -/
theorem sound2 {S : Type u} [Nonempty S] {w : Type v} (R : w → w → Prop) (V : S → Set w)
    (ψ : MinShallowFormula w) :
    ValM ψ ↔ ∃ φ : PmlFormula S, ψ = dpToShMin R V φ ∧ ValM (dpToShMin R V φ) := by
  refine ⟨fun hψ ↦ ?_, fun ⟨φ, hψ, hφ⟩ ↦ hψ ▸ hφ⟩
  · obtain ⟨φ, h1, _⟩ := (sound1_on R V ψ).mp hψ
    exact ⟨φ, h1, h1 ▸ hψ⟩

private lemma dpToShMax_false_rel_indep {S : Type u} {w : Type v} (φ : PmlFormula S)
    (W₁ W₂ : Set w) (V : S → Set w) (x : w) :
    (dpToShMax φ : MaxShallowFormula S w) W₁ (fun _ _ ↦ False) V x ↔
      (dpToShMax φ : MaxShallowFormula S w) W₂ (fun _ _ ↦ False) V x := by
  induction φ generalizing x with
  | atm a =>
    rw [dpToShMax_atm, atmS_apply, atmS_apply]
  | neg φ ih =>
    rw [dpToShMax_neg, negS_apply, negS_apply, ih x]
  | imp φ ψ ihφ ihψ =>
    rw [dpToShMax_imp, impS_apply, impS_apply, ihφ x, ihψ x]
  | box φ _ =>
    rw [dpToShMax_box, boxS_apply, boxS_apply]
    exact ⟨fun _ _ _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h⟩

private lemma exists_valSOn_not_range_dpToShMax {S : Type u} {w : Type v} [Nonempty w] :
    ∃ ψ : MaxShallowFormula S w, ValSOn w ψ ∧ ∀ φ : PmlFormula S, ψ ≠ dpToShMax φ := by
  let ψ : MaxShallowFormula S w := fun W _ _ x ↦ x ∈ W
  refine ⟨ψ, ?_, fun φ hφ ↦ ?_⟩
  · rw [valSOn_iff]
    intro W R V x hx
    rw [relativeTruthS_iff]
    exact hx
  · let x₀ : w := Classical.arbitrary w
    have h1 : ψ Set.univ (fun _ _ ↦ False) (fun _ ↦ ∅) x₀ := trivial
    have h2 : (dpToShMax φ : MaxShallowFormula S w) Set.univ (fun _ _ ↦ False) (fun _ ↦ ∅) x₀ :=
      hφ ▸ h1
    have h3 : (dpToShMax φ : MaxShallowFormula S w) ∅ (fun _ _ ↦ False) (fun _ ↦ ∅) x₀ :=
      (dpToShMax_false_rel_indep φ ∅ Set.univ (fun _ ↦ ∅) x₀).mpr h2
    have h4 : ψ ∅ (fun _ _ ↦ False) (fun _ ↦ ∅) x₀ := hφ ▸ h3
    exact h4

/-- The maximal shallow analogue of `sound1_on` fails whenever `Nonempty w`: the guard-testing
formula `fun W _ _ x ↦ x ∈ W` satisfies `ValSOn w` yet is not in the range of `dpToShMax`. -/
theorem not_sound3_maxShallow {S : Type u} {w : Type v} [Nonempty w] :
    ¬ (∀ ψ : MaxShallowFormula S w,
      ValSOn w ψ → ∃ φ : PmlFormula S, ψ = dpToShMax φ ∧ ValDOn w φ) := by
  intro h
  obtain ⟨ψ, hψ, hnot⟩ := exists_valSOn_not_range_dpToShMax (S := S) (w := w)
  obtain ⟨φ, hφ, _⟩ := h ψ hψ
  exact hnot φ hφ

/-- The maximal shallow analogue of `sound2` fails whenever `Nonempty w`: `ValSOn w ψ` does not
imply that `ψ` lies in the range of `dpToShMax`. -/
theorem not_sound4_maxShallow {S : Type u} {w : Type v} [Nonempty w] :
    ¬ (∀ ψ : MaxShallowFormula S w,
      ValSOn w ψ → ∃ φ : PmlFormula S, ψ = dpToShMax φ ∧ ValSOn w (dpToShMax φ)) := by
  intro h
  obtain ⟨ψ, hψ, hnot⟩ := exists_valSOn_not_range_dpToShMax (S := S) (w := w)
  obtain ⟨φ, hφ, _⟩ := h ψ hψ
  exact hnot φ hφ

end SoundnessAndSurjectivity

/-! ### S5 validity and faithfulness -/

section S5Faithfulness

/-- Deep S5 validity of `φ` on a fixed world type `w`: truth across all equivalence relations
`R`, world domains `W`, valuations `V`, and worlds `x ∈ W`. -/
def ValDS5On {S : Type u} (w : Type v) (φ : PmlFormula S) : Prop :=
  ∀ (W : Set w) (R : w → w → Prop) (V : S → Set w),
    ∀ x ∈ W, EquivalenceRel R → relativeTruthD W R V x φ
/-- Definitional expansion of `ValDS5On`. -/
lemma valDS5On_def {S : Type u} (w : Type v) (φ : PmlFormula S) :
    ValDS5On w φ =
      ∀ (W : Set w) (R : w → w → Prop) (V : S → Set w),
        ∀ x ∈ W, EquivalenceRel R → relativeTruthD W R V x φ := by rfl
/-- Unfolding characterization of `ValDS5On`. -/
@[simp, grind =] theorem valDS5On_iff {S : Type u} {w : Type v} {φ : PmlFormula S} :
    ValDS5On w φ ↔
      ∀ (W : Set w) (R : w → w → Prop) (V : S → Set w),
        ∀ x ∈ W, EquivalenceRel R → relativeTruthD W R V x φ := Iff.rfl

/-- Universal deep S5 validity across all world types `w : Type v`. -/
def ValDS5.{u₀, v₀} {S : Type u₀} (φ : PmlFormula S) : Prop := ∀ (w : Type v₀), ValDS5On w φ
/-- Definitional expansion of `ValDS5`. -/
lemma valDS5_def {S : Type u} (φ : PmlFormula S) :
    ValDS5.{u, v} φ = ∀ (w : Type v), ValDS5On w φ := by rfl
/-- Unfolding characterization of `ValDS5`. -/
@[simp, grind =] theorem valDS5_iff {S : Type u} {φ : PmlFormula S} :
    ValDS5.{u, v} φ ↔ ∀ (w : Type v), ValDS5On w φ := Iff.rfl
/-- Specializing universal deep S5 validity `ValDS5` to any world type `w`. -/
theorem valDS5On_of_valDS5 {S : Type u} {φ : PmlFormula S} (h : ValDS5.{u, v} φ)
    (w : Type v) : ValDS5On w φ := h w

/-- Maximal shallow S5 validity of `φ` on a fixed world type `w`. -/
def ValSS5On {S : Type u} (w : Type v) (φ : MaxShallowFormula S w) : Prop :=
  ∀ (W : Set w) (R : w → w → Prop) (V : S → Set w),
    ∀ x ∈ W, EquivalenceRel R → relativeTruthS W R V x φ
/-- Definitional expansion of `ValSS5On`. -/
lemma valSS5On_def {S : Type u} (w : Type v) (φ : MaxShallowFormula S w) :
    ValSS5On w φ =
      ∀ (W : Set w) (R : w → w → Prop) (V : S → Set w),
        ∀ x ∈ W, EquivalenceRel R → relativeTruthS W R V x φ := by rfl
/-- Unfolding characterization of `ValSS5On`. -/
@[simp, grind =] theorem valSS5On_iff {S : Type u} {w : Type v} {φ : MaxShallowFormula S w} :
    ValSS5On w φ ↔
      ∀ (W : Set w) (R : w → w → Prop) (V : S → Set w),
        ∀ x ∈ W, EquivalenceRel R → relativeTruthS W R V x φ := Iff.rfl

/-- Universal maximal shallow S5 validity across all world types `w : Type v`. -/
def ValSS5.{u₀, v₀} {S : Type u₀} (φ : ∀ {w : Type v₀}, MaxShallowFormula S w) : Prop :=
  ∀ (w : Type v₀), ValSS5On w φ
/-- Definitional expansion of `ValSS5`. -/
lemma valSS5_def {S : Type u} (φ : ∀ {w : Type v}, MaxShallowFormula S w) :
    ValSS5.{u, v} φ = ∀ (w : Type v), ValSS5On w φ := by rfl
/-- Unfolding characterization of `ValSS5`. -/
@[simp, grind =] theorem valSS5_iff {S : Type u} {φ : ∀ {w : Type v}, MaxShallowFormula S w} :
    ValSS5.{u, v} φ ↔ ∀ (w : Type v), ValSS5On w φ := Iff.rfl
/-- Specializing universal maximal shallow S5 validity `ValSS5` to any world type `w`. -/
theorem valSS5On_of_valSS5 {S : Type u} {φ : ∀ {w : Type v}, MaxShallowFormula S w}
    (h : ValSS5.{u, v} φ) (w : Type v) : ValSS5On w φ := h w

/-- Minimal shallow S5 validity of `φ` relative to accessibility relation `R`. -/
def ValMS5 {w : Type v} (R : w → w → Prop) (φ : MinShallowFormula w) : Prop :=
  ∀ x : w, EquivalenceRel R → relativeTruthM x φ
/-- Definitional expansion of `ValMS5`. -/
lemma valMS5_def {w : Type v} (R : w → w → Prop) (φ : MinShallowFormula w) :
    ValMS5 R φ = ∀ x : w, EquivalenceRel R → relativeTruthM x φ := by rfl
/-- Unfolding characterization of `ValMS5`. -/
@[simp, grind =] theorem valMS5_iff {w : Type v} {R : w → w → Prop} {φ : MinShallowFormula w} :
    ValMS5 R φ ↔ ∀ x : w, EquivalenceRel R → relativeTruthM x φ := Iff.rfl

/-- Equivalence between deep S5 validity `ValDS5On` and maximal shallow S5 validity
`ValSS5On` on fixed world type `w`. -/
theorem valDS5On_iff_valSS5On {S : Type u} (w : Type v) (φ : PmlFormula S) :
    ValDS5On w φ ↔ ValSS5On w (dpToShMax φ) := by
  rw [valDS5On_iff, valSS5On_iff]
  exact ⟨fun h W R V x hx hR ↦ (faithful1a φ W R V x hx).mp (h W R V x hx hR),
    fun h W R V x hx hR ↦ (faithful1a φ W R V x hx).mpr (h W R V x hx hR)⟩

/-- Equivalence between universal deep S5 validity `ValDS5` and universal maximal shallow S5
validity `ValSS5`. -/
theorem valDS5_iff_valSS5 {S : Type u} (φ : PmlFormula S) :
    ValDS5.{u, v} φ ↔ ValSS5.{u, v} (fun {w : Type v} ↦ dpToShMax (w := w) φ) := by
  rw [valDS5_iff, valSS5_iff]
  exact ⟨fun h w ↦ (valDS5On_iff_valSS5On w φ).mp (h w),
    fun h w ↦ (valDS5On_iff_valSS5On w φ).mpr (h w)⟩

/-- Deep S5 validity on `w` implies minimal shallow S5 validity for every `R` and `V`. -/
theorem valDS5On_imp_valMS5 {S : Type u} {w : Type v} {R : w → w → Prop} {V : S → Set w}
    {φ : PmlFormula S} (h : ValDS5On w φ) : ValMS5 R (dpToShMin R V φ) := by
  rw [valMS5_iff]
  intro x hR
  exact (faithful2 R V φ x).mp (valDS5On_iff.mp h Set.univ R V x trivial hR)

/-- Universal deep S5 validity implies minimal shallow S5 validity for every `R` and `V`. -/
theorem valDS5_imp_valMS5 {S : Type u} {w : Type v} {R : w → w → Prop} {V : S → Set w}
    {φ : PmlFormula S} (h : ValDS5.{u, v} φ) : ValMS5 R (dpToShMin R V φ) :=
  valDS5On_imp_valMS5 (valDS5On_of_valDS5 h w)

/-- Counterexample showing that minimal shallow S5 validity across all valuations `V` on a fixed
equivalence relation `R` does not imply deep S5 validity `ValDS5On`: on `(Bool, Eq)` the
collapse schema `a → □a` satisfies `ValMS5` for every `V`, yet fails on the total equivalence
relation on `Bool`. -/
theorem not_valMS5_forall_val_imp_valDS5On {S : Type u} [Nonempty S] :
    ∃ (w : Type) (R : w → w → Prop) (φ : PmlFormula S),
      EquivalenceRel R ∧ (∀ V : S → Set w, ValMS5 R (dpToShMin R V φ)) ∧
        ¬ ValDS5On w φ := by
  let a : S := Classical.arbitrary S
  refine ⟨Bool, Eq, .imp (.atm a) (.box (.atm a)), ?_, ?_, ?_⟩
  · rw [equivalenceRel_iff_forall]
    exact ⟨fun _ ↦ rfl, fun _ _ h ↦ h.symm, fun _ _ _ h1 h2 ↦ h1.trans h2⟩
  · intro V
    rw [valMS5_iff]
    intro x _
    simp only [relativeTruthM_iff, dpToShMin_imp, dpToShMin_box, dpToShMin_atm,
      impM_apply, boxM_apply, atmM_apply]
    intro hx v hxv
    exact hxv ▸ hx
  · intro h
    have hR : EquivalenceRel (fun _ _ : Bool ↦ True) := by
      rw [equivalenceRel_iff_forall]
      exact ⟨fun _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩
    have h1 := valDS5On_iff.mp h Set.univ (fun _ _ ↦ True) (fun _ ↦ {true}) true trivial hR
    simp only [relativeTruthD_imp, relativeTruthD_box, relativeTruthD_atm] at h1
    exact Bool.false_ne_true (h1 (Set.mem_singleton true) false trivial trivial)

/-- Counterexample showing that minimal shallow S5 validity on a fixed model `(w, R, V)` with
`EquivalenceRel R` does not imply deep S5 validity `ValDS5On`. -/
theorem not_valMS5_imp_valDS5On {S : Type u} [Nonempty S] :
    ∃ (w : Type) (R : w → w → Prop) (V : S → Set w) (φ : PmlFormula S),
      EquivalenceRel R ∧ ValMS5 R (dpToShMin R V φ) ∧ ¬ ValDS5On w φ := by
  obtain ⟨w, R, φ, hR, hV, hnot⟩ := not_valMS5_forall_val_imp_valDS5On (S := S)
  exact ⟨w, R, fun _ ↦ ∅, φ, hR, hV (fun _ ↦ ∅), hnot⟩

end S5Faithfulness

end Papers.arxiv_2502_19311
