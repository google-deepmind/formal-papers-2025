module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Mojtahedi, Borja Sierra Miranda,
   "Provability Models", arXiv:2510.06696, https://arxiv.org/abs/2510.06696. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.VeltmanCompleteness
public import Papers.arxiv_2510_06696.Defs

/-!
# Provability Models for the Interpretability Logic ILM

Formalization of §5.1–§5.2 (*Veltman models for $\mathbf{ILM}$* and *Provability models for
$\mathbf{ILM}$*) of *Provability Models* by Mojtaba Mojtahedi and Borja Sierra Miranda
(`arXiv:2510.06696`):

- **Veltman models, finite falsum characterization, and local tabularity (§5.1)**:
  `ilm_models_sound_complete` (Theorem `ILM-models`), `finfals_ILM` (Corollary `finfals`),
  `ilm_local_tabularity` (Lemma `ilm-local-tabularity`), and `veltman_cwf_omission_counterexample`
  showing that omitting converse well-foundedness from the Veltman-model conditions refutes Löb's
  axiom on a 1-world reflexive frame.
- **Conservativity and provability models for $\mathbf{ILM}$ (§5.2)**: `Preserves`, `PiSet`,
  `IsPurelyModalILM`, `mpRuleILM`, `necRuleILM`, `mpOnlyRulesILM`, `ILMProvabilityPreModel`,
  satisfaction `Satisfies` (recovering box satisfaction under necessitation), `SatisfiesPlus`,
  `IsProvabilityModel`, `HasNec`, and `soundness_ILM` (Theorem `Soundness-ILM`).
- **Veltman unravelling and finite-tree completeness (§5.2)**: `VeltmanUnravWorld`, `unravRel`,
  `unravSrel`, `unravSatisfies`, `lem_unrav` (Lemma `lem-unrav`), `lem_unrav2` (Remark
  `lem-unrav2`), `ofVeltmanUnrav`, and `completeness_ILM` (Theorem `completeness-ILM`).

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_06696

universe u v

open ModalLogic ModalLogic.InterpretabilityFormula

/-! ### Veltman models, finite falsum characterization, and local tabularity (§5.1) -/

section VeltmanModels

variable {P : Type u}

/-- Theorem `ILM-models` (`K-seman.tex:1502-1505`): $\mathbf{ILM}$ is sound and complete for
converse well-founded Veltman models, and indeed for finite converse well-founded Veltman models. -/
theorem ilm_models_sound_complete {φ : InterpretabilityFormula P} :
    DerivesILM ∅ φ ↔ ∀ (W : Type v) [Finite W] (M : ValuedVeltmanFrame W P), M.Valid φ :=
  complete_ILM_finite_veltman.{u, v}

/-- Soundness and completeness of $\mathbf{ILM}$ for arbitrary (not necessarily finite) converse
well-founded Veltman models. -/
theorem ilm_models_sound_complete_all {φ : InterpretabilityFormula P} :
    DerivesILM ∅ φ ↔ ∀ (W : Type v) (M : ValuedVeltmanFrame W P), M.Valid φ :=
  ⟨fun h _ M ↦ sound_ILM_veltman M h,
    fun h ↦ complete_ILM_finite_veltman.{u, v}.mpr fun W _ M ↦ h W M⟩

/-- Corollary `finfals` (`K-seman.tex:1512-1515`): $\mathbf{ILM} \vdash A$ iff
$\mathbf{ILM} \vdash \Box^k \bot \to A$ for all $k \in \mathbb{N}$. -/
theorem finfals_ILM {φ : InterpretabilityFormula P} :
    DerivesILM ∅ φ ↔ ∀ k : ℕ, DerivesILM ∅ ((boxIter k .bot).imp φ) :=
  derivesILM_empty_iff_forall_boxIter_bot_imp

/-- Lemma `ilm-local-tabularity` (`K-seman.tex:1519-1525`): over a finite set of atoms `P`, for
every `n`, $\mathbf{ILM}_n := \mathbf{ILM} + \Box^n \bot$ is locally tabular. -/
theorem ilm_local_tabularity [Finite P] (n : ℕ) :
    ∃ X : Finset (InterpretabilityFormula P),
      ∀ φ : InterpretabilityFormula P, ∃ ψ ∈ X, DerivesILM {boxIter n .bot} (φ.iff ψ) :=
  exists_finset_equiv_ILMn n

/-- Satisfaction of an interpretability formula on a raw relational tuple `(W, R, S, V)` without
assuming converse well-foundedness of `R`. -/
@[expose] def RawVeltmanSatisfies {W : Type*} (R : W → W → Prop) (S : W → W → W → Prop)
    (V : P → Set W) : W → InterpretabilityFormula P → Prop
  | w, .var p => w ∈ V p
  | _, .bot => False
  | w, .imp φ ψ => RawVeltmanSatisfies R S V w φ → RawVeltmanSatisfies R S V w ψ
  | w, .rhd φ ψ => ∀ v, R w v → RawVeltmanSatisfies R S V v φ →
      ∃ z, S w v z ∧ RawVeltmanSatisfies R S V z ψ

/-- Counterexample showing that the literal 6-bullet Veltman-model definition in `K-seman.tex`
(lines 1472–1481), which omits converse well-foundedness of `⊏`, admits a 1-world reflexive model
refuting Löb's axiom `□(□⊥ → ⊥) → □⊥`. -/
theorem veltman_cwf_omission_counterexample :
    let R : Unit → Unit → Prop := fun _ _ ↦ True
    let S : Unit → Unit → Unit → Prop := fun _ _ _ ↦ True
    let V : P → Set Unit := fun _ ↦ ∅
    (∀ w u, R w u → S w u u) ∧
    (∀ w u v z, S w u v → S w v z → S w u z) ∧
    (∀ w u v, R w u → R u v → S w u v) ∧
    (∀ w u v z, S w u v → R v z → R u z) ∧
    DerivesILM (∅ : Set (InterpretabilityFormula P))
      ((box ((box .bot).imp .bot)).imp (box .bot)) ∧
    ¬ RawVeltmanSatisfies R S V () ((box ((box .bot).imp .bot)).imp (box .bot)) := by
  refine ⟨fun _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial,
    fun _ _ _ _ _ _ ↦ trivial, DerivesILM.axLoeb .bot, fun h ↦ ?_⟩
  have hnotBoxBot : ¬ RawVeltmanSatisfies (fun _ _ : Unit ↦ True) (fun _ _ _ ↦ True)
      (fun _ : P ↦ (∅ : Set Unit)) () (box .bot) := fun hb ↦ by
    rcases hb () trivial (fun hb' ↦ hb') with ⟨_, _, hbot⟩
    exact hbot
  have hPrem : RawVeltmanSatisfies (fun _ _ : Unit ↦ True) (fun _ _ _ ↦ True)
      (fun _ : P ↦ (∅ : Set Unit)) () (box ((box .bot).imp .bot)) := fun _ _ hneg ↦
    False.elim (hneg fun hb ↦ hnotBoxBot hb)
  exact hnotBoxBot (h hPrem)

end VeltmanModels

/-! ### Conservativity, purely modal formulas, and `ILM` provability pre-models (§5.2) -/

section ILMProvabilityModels

variable {W P : Type*}

/-- `X`-conservativity `A ▷_X^T B` (`K-seman.tex:1554-1557`): every `E ∈ X` provable from `B`
in `T` is also provable from `A` in `T`. -/
@[expose] def Preserves (X : Set (InterpretabilityFormula P))
    (T : PropTheory (InterpretabilityFormula P)) (A B : InterpretabilityFormula P) : Prop :=
  ∀ E ∈ X, T.Proves (B.imp E) → T.Proves (A.imp E)

lemma preserves_def (X : Set (InterpretabilityFormula P))
    (T : PropTheory (InterpretabilityFormula P)) (A B : InterpretabilityFormula P) :
    Preserves X T A B = (∀ E ∈ X, T.Proves (B.imp E) → T.Proves (A.imp E)) := rfl

lemma preserves_iff {X : Set (InterpretabilityFormula P)}
    {T : PropTheory (InterpretabilityFormula P)} {A B : InterpretabilityFormula P} :
    Preserves X T A B ↔ ∀ E ∈ X, T.Proves (B.imp E) → T.Proves (A.imp E) := Iff.rfl

/-- The propositional `Π_1`-analogue set `Π := {◇E | E ∈ L_▷}` (`K-seman.tex:1560-1561`). -/
@[expose] def PiSet (P : Type*) : Set (InterpretabilityFormula P) :=
  {φ | ∃ E : InterpretabilityFormula P, φ = E.diamond}

lemma piSet_def (P : Type*) :
    PiSet P = {φ | ∃ E : InterpretabilityFormula P, φ = E.diamond} := rfl

@[simp, grind =] lemma mem_piSet_iff {φ : InterpretabilityFormula P} :
    φ ∈ PiSet P ↔ ∃ E : InterpretabilityFormula P, φ = E.diamond := Iff.rfl

lemma preserves_piSet_iff {T : PropTheory (InterpretabilityFormula P)}
    {A B : InterpretabilityFormula P} :
    Preserves (PiSet P) T A B ↔
      ∀ E : InterpretabilityFormula P, T.Proves (B.imp E.diamond) → T.Proves (A.imp E.diamond) :=
  ⟨fun h E hB ↦ h E.diamond ⟨E, rfl⟩ hB, fun h _ ⟨E, hEq⟩ hB ↦ hEq ▸ h E (hEq ▸ hB)⟩

/-- Purely modal formula in the interpretability language `L_▷` (`K-seman.tex:1590-1593`): every
propositional variable occurs inside the scope of some `▷` modality. -/
@[expose] def IsPurelyModalILM : InterpretabilityFormula P → Prop
  | .var _ => False
  | .bot => True
  | .imp φ ψ => IsPurelyModalILM φ ∧ IsPurelyModalILM ψ
  | .rhd _ _ => True

lemma isPurelyModalILM_def (φ : InterpretabilityFormula P) :
    IsPurelyModalILM φ = InterpretabilityFormula.casesOn φ (fun _ ↦ False) True
      (fun ψ χ ↦ IsPurelyModalILM ψ ∧ IsPurelyModalILM χ) (fun _ _ ↦ True) := by
  cases φ <;> rfl

@[simp, grind =] lemma isPurelyModalILM_var (p : P) :
    IsPurelyModalILM (var p : InterpretabilityFormula P) ↔ False := Iff.rfl
@[simp, grind =] lemma isPurelyModalILM_bot :
    IsPurelyModalILM (bot : InterpretabilityFormula P) ↔ True := Iff.rfl
@[simp, grind =] lemma isPurelyModalILM_imp (φ ψ : InterpretabilityFormula P) :
    IsPurelyModalILM (imp φ ψ) ↔ IsPurelyModalILM φ ∧ IsPurelyModalILM ψ := Iff.rfl
@[simp, grind =] lemma isPurelyModalILM_rhd (φ ψ : InterpretabilityFormula P) :
    IsPurelyModalILM (rhd φ ψ) ↔ True := Iff.rfl
@[simp] lemma isPurelyModalILM_neg (φ : InterpretabilityFormula P) :
    IsPurelyModalILM φ.neg ↔ IsPurelyModalILM φ := by rw [neg_def]; simp
@[simp] lemma isPurelyModalILM_top :
    IsPurelyModalILM (top : InterpretabilityFormula P) ↔ True := by rw [top_def]; simp
@[simp] lemma isPurelyModalILM_or (φ ψ : InterpretabilityFormula P) :
    IsPurelyModalILM (φ.or ψ) ↔ IsPurelyModalILM φ ∧ IsPurelyModalILM ψ := by rw [or_def]; simp
@[simp] lemma isPurelyModalILM_and (φ ψ : InterpretabilityFormula P) :
    IsPurelyModalILM (φ.and ψ) ↔ IsPurelyModalILM φ ∧ IsPurelyModalILM ψ := by rw [and_def]; simp
@[simp] lemma isPurelyModalILM_iff (φ ψ : InterpretabilityFormula P) :
    IsPurelyModalILM (φ.iff ψ) ↔ IsPurelyModalILM φ ∧ IsPurelyModalILM ψ := by
  rw [InterpretabilityFormula.iff_def]; simp [and_comm]
@[simp] lemma isPurelyModalILM_box (φ : InterpretabilityFormula P) :
    IsPurelyModalILM φ.box ↔ True := by rw [box_def]; simp
@[simp] lemma isPurelyModalILM_diamond (φ : InterpretabilityFormula P) :
    IsPurelyModalILM φ.diamond ↔ True := by rw [diamond_def]; simp
@[simp] lemma isPurelyModalILM_boxdot (φ : InterpretabilityFormula P) :
    IsPurelyModalILM φ.boxdot ↔ IsPurelyModalILM φ := by rw [boxdot_def]; simp
@[simp] lemma isPurelyModalILM_conjList (l : List (InterpretabilityFormula P)) :
    IsPurelyModalILM (conjList l) ↔ ∀ φ ∈ l, IsPurelyModalILM φ := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]
@[simp] lemma isPurelyModalILM_disjList (l : List (InterpretabilityFormula P)) :
    IsPurelyModalILM (disjList l) ↔ ∀ φ ∈ l, IsPurelyModalILM φ := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

lemma isPurelyModalILM_boxIter_succ (n : ℕ) (φ : InterpretabilityFormula P) :
    IsPurelyModalILM (boxIter (n + 1) φ) := by
  rw [boxIter_succ]; simp

lemma isPurelyModalILM_boxIter_bot :
    ∀ n : ℕ, IsPurelyModalILM (boxIter n (bot : InterpretabilityFormula P))
  | 0 => by simp
  | n + 1 => isPurelyModalILM_boxIter_succ n bot

/-- Modus ponens rule on interpretability formulas. -/
@[expose] noncomputable def mpRuleILM (φ ψ : InterpretabilityFormula P) :
    InferenceRule (InterpretabilityFormula P) := by
  classical exact ⟨{φ, φ.imp ψ}, ψ⟩

@[simp] lemma mem_mpRuleILM_premises_iff (φ ψ χ : InterpretabilityFormula P) :
    χ ∈ (mpRuleILM φ ψ).premises ↔ χ = φ ∨ χ = φ.imp ψ := by
  classical simp [mpRuleILM]

@[simp] lemma mpRuleILM_conclusion (φ ψ : InterpretabilityFormula P) :
    (mpRuleILM φ ψ).conclusion = ψ := by
  classical rfl

/-- Necessitation rule `φ / □φ` on interpretability formulas. -/
@[expose] def necRuleILM (φ : InterpretabilityFormula P) :
    InferenceRule (InterpretabilityFormula P) :=
  ⟨{φ}, φ.box⟩

/-- Rule set containing precisely modus ponens on interpretability formulas. -/
@[expose] def mpOnlyRulesILM (P : Type*) : Set (InferenceRule (InterpretabilityFormula P)) :=
  {r | ∃ φ ψ, r = mpRuleILM φ ψ}

lemma mpOnlyRulesILM_def (P : Type*) :
    mpOnlyRulesILM P = {r | ∃ φ ψ, r = mpRuleILM φ ψ} := rfl

@[simp, grind =] lemma mem_mpOnlyRulesILM_iff {r : InferenceRule (InterpretabilityFormula P)} :
    r ∈ mpOnlyRulesILM P ↔ ∃ φ ψ, r = mpRuleILM φ ψ := Iff.rfl

/-- Admissibility of modus ponens for a theory over interpretability formulas. -/
@[expose] def PropTheory.HasMPILM (T : PropTheory (InterpretabilityFormula P)) : Prop :=
  ∀ φ ψ : InterpretabilityFormula P, T.Proves (φ.imp ψ) → T.Proves φ → T.Proves ψ

/-- Admissibility of necessitation (`T ⊢ φ → T ⊢ □φ`) for a theory over `L_▷`. -/
@[expose] def PropTheory.HasNecILM (T : PropTheory (InterpretabilityFormula P)) : Prop :=
  ∀ φ : InterpretabilityFormula P, T.Proves φ → T.Proves φ.box

/-- Classicality of a theory over interpretability formulas: closed under MP and containing all
classical propositional tautologies. -/
@[expose] def PropTheory.IsClassicILM (T : PropTheory (InterpretabilityFormula P)) : Prop :=
  T.HasMPILM ∧ ∀ φ : InterpretabilityFormula P, IsTautology φ → T.Proves φ

lemma PropTheory.IsClassicILM.proves_of_derivesCL {T : PropTheory (InterpretabilityFormula P)}
    (hT : T.IsClassicILM) {Γ : Set (InterpretabilityFormula P)} {φ : InterpretabilityFormula P}
    (hd : DerivesCL Γ φ) (hΓ : ∀ ψ ∈ Γ, T.Proves ψ) : T.Proves φ := by
  induction hd with
  | hyp h => exact hΓ _ h
  | axK φ ψ => exact hT.2 _ (.axK φ ψ)
  | axS φ ψ χ => exact hT.2 _ (.axS φ ψ χ)
  | axDNE φ => exact hT.2 _ (.axDNE φ)
  | mp _ _ ih₁ ih₂ => exact hT.1 _ _ ih₁ ih₂

lemma PropTheory.IsClassicILM.proves_of_propEval {T : PropTheory (InterpretabilityFormula P)}
    (hT : T.IsClassicILM) {φ : InterpretabilityFormula P}
    (h : ∀ vVar vRhd, propEval vVar vRhd φ = true) : T.Proves φ :=
  hT.2 φ ((isTautology_iff_forall_propEval φ).mpr h)

lemma derivesCL_of_proves_mpOnlyILM {T : PropTheory (InterpretabilityFormula P)}
    (hr : T.rules = mpOnlyRulesILM P) {φ : InterpretabilityFormula P} (h : T.Proves φ) :
    DerivesCL T.axioms φ := by
  have hgen : ∀ {Γ : Set (InterpretabilityFormula P)} {ψ : InterpretabilityFormula P},
      T.Derives Γ ψ → DerivesCL (T.axioms ∪ Γ) ψ := by
    intro Γ ψ hd
    induction hd with
    | ax hax => exact .hyp (Or.inl hax)
    | hyp hhyp => exact .hyp (Or.inr hhyp)
    | rule hrul _ ih =>
      rw [hr] at hrul
      rcases hrul with ⟨α, β, rfl⟩
      exact .mp (ih (α.imp β) (by simp [mpRuleILM])) (ih α (by simp [mpRuleILM]))
  simpa using hgen h

/-- A provability pre-model `(W, ⊏, {T_w}_{w ∈ W}, V)` in the interpretability language `L_▷`
(`K-seman.tex:1567-1593`). -/
structure ILMProvabilityPreModel (W : Type*) (P : Type*) where
  /-- The domain of worlds is nonempty. -/
  nonempty : Nonempty W
  /-- Accessibility relation `w ⊏ u` stored as a set of ordered pairs. -/
  relSet : Set (W × W)
  /-- Propositional theory `T_w` assigned to each world `w`. -/
  theory : W → PropTheory (InterpretabilityFormula P)
  /-- Propositional valuation assigning to each atom its truth set. -/
  val : P → Set W

namespace ILMProvabilityPreModel

/-- Accessibility relation `w ⊏ u` of an `ILM` provability pre-model `M`. -/
@[expose] def rel (M : ILMProvabilityPreModel W P) (w u : W) : Prop :=
  (w, u) ∈ M.relSet

/-- A world `w` is accessible if it has at least one `rel`-predecessor. -/
@[expose] def Accessible (M : ILMProvabilityPreModel W P) (w : W) : Prop :=
  ∃ u : W, M.rel u w

lemma accessible_def (M : ILMProvabilityPreModel W P) (w : W) :
    M.Accessible w = ∃ u : W, M.rel u w := rfl

lemma accessible_iff {M : ILMProvabilityPreModel W P} {w : W} :
    M.Accessible w ↔ ∃ u : W, M.rel u w := Iff.rfl

/-- Satisfaction `M, w ||⊨ φ` in an `ILM` provability pre-model (`K-seman.tex:1572-1583`). -/
@[expose] def Satisfies (M : ILMProvabilityPreModel W P) : W → InterpretabilityFormula P → Prop
  | w, .var p => w ∈ M.val p
  | _, .bot => False
  | w, .imp φ ψ => M.Satisfies w φ → M.Satisfies w ψ
  | w, .rhd φ ψ => ∀ u : W, M.rel w u → Preserves (PiSet P) (M.theory u) φ ψ

lemma satisfies_def (M : ILMProvabilityPreModel W P) (w : W) (φ : InterpretabilityFormula P) :
    M.Satisfies w φ = InterpretabilityFormula.casesOn φ (fun p ↦ w ∈ M.val p) False
      (fun ψ χ ↦ M.Satisfies w ψ → M.Satisfies w χ)
      (fun ψ χ ↦ ∀ u : W, M.rel w u → Preserves (PiSet P) (M.theory u) ψ χ) := by
  cases φ with
  | var p => exact Eq.refl (w ∈ M.val p)
  | bot => rfl
  | imp _ _ => rfl
  | rhd _ _ => rfl

@[simp, grind =] lemma satisfies_var (M : ILMProvabilityPreModel W P) (w : W) (p : P) :
    M.Satisfies w (var p) ↔ w ∈ M.val p := Iff.rfl
@[simp, grind =] lemma satisfies_bot (M : ILMProvabilityPreModel W P) (w : W) :
    M.Satisfies w bot ↔ False := Iff.rfl
@[simp, grind =] lemma satisfies_imp (M : ILMProvabilityPreModel W P) (w : W)
    (φ ψ : InterpretabilityFormula P) :
    M.Satisfies w (imp φ ψ) ↔ (M.Satisfies w φ → M.Satisfies w ψ) := Iff.rfl
@[simp, grind =] lemma satisfies_rhd (M : ILMProvabilityPreModel W P) (w : W)
    (φ ψ : InterpretabilityFormula P) :
    M.Satisfies w (rhd φ ψ) ↔ ∀ u : W, M.rel w u → Preserves (PiSet P) (M.theory u) φ ψ :=
  Iff.rfl
@[simp] lemma satisfies_neg (M : ILMProvabilityPreModel W P) (w : W)
    (φ : InterpretabilityFormula P) : M.Satisfies w φ.neg ↔ ¬ M.Satisfies w φ :=
  (Iff.rfl : M.Satisfies w φ.neg ↔ ¬ M.Satisfies w φ)
@[simp] lemma satisfies_top (M : ILMProvabilityPreModel W P) (w : W) :
    M.Satisfies w top ↔ True := by simp [M.satisfies_neg, top_def]
@[simp] lemma satisfies_or (M : ILMProvabilityPreModel W P) (w : W)
    (φ ψ : InterpretabilityFormula P) :
    M.Satisfies w (φ.or ψ) ↔ M.Satisfies w φ ∨ M.Satisfies w ψ := by
  rw [or_def]; simp [M.satisfies_imp, M.satisfies_neg]; tauto
@[simp] lemma satisfies_and (M : ILMProvabilityPreModel W P) (w : W)
    (φ ψ : InterpretabilityFormula P) :
    M.Satisfies w (φ.and ψ) ↔ M.Satisfies w φ ∧ M.Satisfies w ψ := by
  rw [and_def]; simp [M.satisfies_neg, M.satisfies_imp]
@[simp] lemma satisfies_iff (M : ILMProvabilityPreModel W P) (w : W)
    (φ ψ : InterpretabilityFormula P) :
    M.Satisfies w (φ.iff ψ) ↔ (M.Satisfies w φ ↔ M.Satisfies w ψ) := by
  rw [InterpretabilityFormula.iff_def]
  simp [M.satisfies_and, M.satisfies_imp, iff_iff_implies_and_implies]
@[simp] lemma satisfies_conjList (M : ILMProvabilityPreModel W P) (w : W)
    (l : List (InterpretabilityFormula P)) :
    M.Satisfies w (conjList l) ↔ ∀ φ ∈ l, M.Satisfies w φ := by
  induction l with
  | nil => simp [M.satisfies_top]
  | cons _ _ ih => simp [M.satisfies_and, ih]

/-- Classical propositional consequence preserves satisfaction at every world. -/
theorem satisfies_of_derivesCL (M : ILMProvabilityPreModel W P) (w : W)
    {Γ : Set (InterpretabilityFormula P)} {φ : InterpretabilityFormula P}
    (h : DerivesCL Γ φ) (hΓ : ∀ ψ ∈ Γ, M.Satisfies w ψ) : M.Satisfies w φ := by
  induction h with
  | hyp hm => exact (hΓ _ hm : M.Satisfies w _)
  | axK _ _ => intro h1 _; exact h1
  | axS _ _ _ => intro h1 h2 h3; exact h1 h3 (h2 h3)
  | axDNE _ => intro hnn; exact Classical.byContradiction hnn
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

/-- Global validity `M ||⊨ φ`. -/
@[expose] def Valid (M : ILMProvabilityPreModel W P) (φ : InterpretabilityFormula P) : Prop :=
  ∀ w : W, M.Satisfies w φ

lemma valid_def (M : ILMProvabilityPreModel W P) (φ : InterpretabilityFormula P) :
    M.Valid φ = ∀ w : W, M.Satisfies w φ := rfl
lemma valid_iff {M : ILMProvabilityPreModel W P} {φ : InterpretabilityFormula P} :
    M.Valid φ ↔ ∀ w : W, M.Satisfies w φ := Iff.rfl

/-- Predecessor-cone satisfaction `M, w ||⊨⁺ φ` (`K-seman.tex:375-380`). -/
@[expose] def SatisfiesPlus (M : ILMProvabilityPreModel W P) (w : W)
    (φ : InterpretabilityFormula P) : Prop :=
  ∃ u : W, M.rel u w ∧ ∀ v : W, relPlus M.rel u v → M.Satisfies v φ

lemma satisfiesPlus_def (M : ILMProvabilityPreModel W P) (w : W)
    (φ : InterpretabilityFormula P) :
    M.SatisfiesPlus w φ = (∃ u : W, M.rel u w ∧ ∀ v : W, relPlus M.rel u v → M.Satisfies v φ) :=
  rfl

lemma satisfiesPlus_iff {M : ILMProvabilityPreModel W P} {w : W}
    {φ : InterpretabilityFormula P} :
    M.SatisfiesPlus w φ ↔ ∃ u : W, M.rel u w ∧ ∀ v : W, relPlus M.rel u v → M.Satisfies v φ :=
  Iff.rfl

lemma SatisfiesPlus.satisfies {M : ILMProvabilityPreModel W P} {w : W}
    {φ : InterpretabilityFormula P} (h : M.SatisfiesPlus w φ) : M.Satisfies w φ := by
  rcases h with ⟨u, huw, hall⟩
  exact hall w (relPlus_single huw)

lemma Valid.satisfiesPlus {M : ILMProvabilityPreModel W P} {φ : InterpretabilityFormula P}
    (h : M.Valid φ) {w : W} (hw : M.Accessible w) : M.SatisfiesPlus w φ := by
  rcases hw with ⟨u, huw⟩
  exact ⟨u, huw, fun v _ ↦ h v⟩

/-- On a converse well-founded frame, `SatisfiesPlus` is witnessed by an immediate predecessor. -/
theorem satisfiesPlus_iff_immediatePred {M : ILMProvabilityPreModel W P}
    (hCwf : IsConverseWellFounded M.rel) {w : W} {φ : InterpretabilityFormula P} :
    M.SatisfiesPlus w φ ↔
      ∃ p : W, ImmediatePred M.rel p w ∧ ∀ v : W, relPlus M.rel p v → M.Satisfies v φ := by
  refine ⟨fun ⟨u, huw, hall⟩ ↦ ?_, fun ⟨p, hpw, hall⟩ ↦ ⟨p, hpw.1, hall⟩⟩
  obtain ⟨p, hpw, hup⟩ := exists_immediatePred_of_rel hCwf huw
  refine ⟨p, hpw, fun v hpv ↦ hall v ?_⟩
  rcases hup with rfl | hup
  · exact hpv
  · exact relPlus_trans hup hpv

/-- Every accessible world has a classical theory. -/
@[expose] def IsClassic (M : ILMProvabilityPreModel W P) : Prop :=
  ∀ w : W, M.Accessible w → (M.theory w).IsClassicILM

/-- Modal completeness for `L_▷`: every purely modal formula valid on a predecessor cone of `w`
is provable in `M.theory w`. -/
@[expose] def IsModalComplete (M : ILMProvabilityPreModel W P) : Prop :=
  ∀ w : W, ∀ φ : InterpretabilityFormula P,
    IsPurelyModalILM φ → M.SatisfiesPlus w φ → (M.theory w).Proves φ

/-- An `ILM` provability model is a classical, modally complete `ILM` provability pre-model. -/
@[expose] def IsProvabilityModel (M : ILMProvabilityPreModel W P) : Prop :=
  M.IsClassic ∧ M.IsModalComplete

lemma isProvabilityModel_def (M : ILMProvabilityPreModel W P) :
    M.IsProvabilityModel = (M.IsClassic ∧ M.IsModalComplete) := rfl
lemma isProvabilityModel_iff {M : ILMProvabilityPreModel W P} :
    M.IsProvabilityModel ↔ M.IsClassic ∧ M.IsModalComplete := Iff.rfl

/-- Necessitation property: every accessible world's theory is closed under necessitation. -/
@[expose] def HasNec (M : ILMProvabilityPreModel W P) : Prop :=
  ∀ w : W, M.Accessible w → (M.theory w).HasNecILM

lemma hasNec_def (M : ILMProvabilityPreModel W P) :
    M.HasNec = ∀ w : W, M.Accessible w → (M.theory w).HasNecILM := rfl
lemma hasNec_iff {M : ILMProvabilityPreModel W P} :
    M.HasNec ↔ ∀ w : W, M.Accessible w → (M.theory w).HasNecILM := Iff.rfl

/-- Submodel ordering `M₁ ⊆ M₂` (`K-seman.tex:422-426`). -/
@[expose] def IsSubmodel (M₁ M₂ : ILMProvabilityPreModel W P) : Prop :=
  M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧ ∀ w : W, (M₁.theory w).TheorySub (M₂.theory w)

lemma isSubmodel_def (M₁ M₂ : ILMProvabilityPreModel W P) :
    M₁.IsSubmodel M₂ = (M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧
      ∀ w : W, (M₁.theory w).TheorySub (M₂.theory w)) := rfl
lemma isSubmodel_iff {M₁ M₂ : ILMProvabilityPreModel W P} :
    M₁.IsSubmodel M₂ ↔ M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧
      ∀ w : W, (M₁.theory w).TheorySub (M₂.theory w) := Iff.rfl

/-- L-isomorphism `M₁ ≅ M₂`: identical frame and valuation, theory-equivalent at every world. -/
@[expose] def IsLIsomorphic (M₁ M₂ : ILMProvabilityPreModel W P) : Prop :=
  M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧ ∀ w : W, (M₁.theory w).TheoryEquiv (M₂.theory w)

lemma isLIsomorphic_def (M₁ M₂ : ILMProvabilityPreModel W P) :
    M₁.IsLIsomorphic M₂ = (M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧
      ∀ w : W, (M₁.theory w).TheoryEquiv (M₂.theory w)) := rfl
lemma isLIsomorphic_iff {M₁ M₂ : ILMProvabilityPreModel W P} :
    M₁.IsLIsomorphic M₂ ↔ M₁.rel = M₂.rel ∧ M₁.val = M₂.val ∧
      ∀ w : W, (M₁.theory w).TheoryEquiv (M₂.theory w) := Iff.rfl

theorem IsLIsomorphic.refl (M : ILMProvabilityPreModel W P) : M.IsLIsomorphic M :=
  ⟨rfl, rfl, fun w ↦ PropTheory.TheoryEquiv.refl (M.theory w)⟩

/-- Bi-finiteness: finite domain `W`, and at each world finite axiom set and empty rules. -/
@[expose] def IsBiFinite (M : ILMProvabilityPreModel W P) : Prop :=
  Finite W ∧ ∀ w : W, (M.theory w).axioms.Finite ∧ (M.theory w).rules = ∅

lemma isBiFinite_def (M : ILMProvabilityPreModel W P) :
    M.IsBiFinite = (Finite W ∧ ∀ w : W, (M.theory w).axioms.Finite ∧ (M.theory w).rules = ∅) := rfl
lemma isBiFinite_iff {M : ILMProvabilityPreModel W P} :
    M.IsBiFinite ↔ Finite W ∧ ∀ w : W, (M.theory w).axioms.Finite ∧ (M.theory w).rules = ∅ :=
  Iff.rfl

/-- Compatibility of `□A := ¬A ▷ ⊥` with unimodal box satisfaction (`K-seman.tex:1585-1588`):
for any classical `ILM` pre-model with necessitation, `M, w ||⊨ □A ↔ ∀ u ⊐ w, T_u ⊢ A`. -/
theorem satisfies_box_iff_of_hasNec {M : ILMProvabilityPreModel W P}
    (hCl : M.IsClassic) (hNec : M.HasNec) (w : W) (A : InterpretabilityFormula P) :
    M.Satisfies w A.box ↔ ∀ u : W, M.rel w u → (M.theory u).Proves A := by
  rw [box_def, satisfies_rhd]
  refine forall₂_congr fun u hwu ↦ ?_
  rw [preserves_piSet_iff]
  have hclU := hCl u ⟨w, hwu⟩
  have hnecU := hNec u ⟨w, hwu⟩
  constructor
  · intro hpres
    have hbotImp : (M.theory u).Proves (bot.imp bot.diamond) :=
      hclU.proves_of_propEval fun _ _ ↦ by simp
    have hnegImp : (M.theory u).Proves (A.neg.imp bot.diamond) := hpres bot hbotImp
    have hboxTop : (M.theory u).Proves (bot.neg.box) :=
      hnecU bot.neg (hclU.proves_of_propEval fun _ _ ↦ by simp)
    exact hclU.proves_of_derivesCL (Γ := {A.neg.imp bot.diamond, bot.neg.box})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        have h1 := hΓ (A.neg.imp bot.diamond) (by simp)
        have h2 := hΓ bot.neg.box (by simp)
        rw [diamond_def] at h1
        simp only [propEval_imp, propEval_neg] at h1
        cases hA : propEval v r A <;> simp_all)
      (fun _ hm ↦ hm.elim (fun heq ↦ heq ▸ hnegImp) (fun heq ↦ heq ▸ hboxTop))
  · intro hA E _
    exact hclU.proves_of_derivesCL (Γ := {A})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        have h1 := hΓ A (by simp)
        simp only [propEval_imp, propEval_neg, h1, Bool.not_true, Bool.not_false, Bool.true_or])
      (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hA)

/-- Diamond satisfaction under classicality and necessitation. -/
theorem satisfies_diamond_iff_of_hasNec {M : ILMProvabilityPreModel W P}
    (hCl : M.IsClassic) (hNec : M.HasNec) (w : W) (A : InterpretabilityFormula P) :
    M.Satisfies w A.diamond ↔ ∃ u : W, M.rel w u ∧ ¬ (M.theory u).Proves A.neg := by
  rw [diamond_def, satisfies_neg, satisfies_box_iff_of_hasNec hCl hNec]
  push Not; rfl

/-- Purely modal satisfaction depends only on `rel` and theory equivalence at `rel`-successors. -/
theorem satisfies_congr_of_isPurelyModal {M₁ M₂ : ILMProvabilityPreModel W P} {w : W}
    (hrel : ∀ u, M₁.rel w u ↔ M₂.rel w u)
    (hth : ∀ u, M₁.rel w u → (M₁.theory u).TheoryEquiv (M₂.theory u))
    {φ : InterpretabilityFormula P} (hpm : IsPurelyModalILM φ) :
    M₁.Satisfies w φ ↔ M₂.Satisfies w φ := by
  induction φ with
  | var _ => exact False.elim hpm
  | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ hpm.1) (ih₂ hpm.2)
  | rhd A B =>
    simp only [satisfies_rhd, preserves_piSet_iff]
    refine forall_congr' fun u ↦ ?_
    by_cases hwu : M₁.rel w u
    · have hwu2 : M₂.rel w u := (hrel u).mp hwu
      simp only [hwu, hwu2, forall_true_left]
      exact forall_congr' fun E ↦ imp_congr
        ⟨fun hp ↦ (hth u hwu).1 _ hp, fun hp ↦ (hth u hwu).2 _ hp⟩
        ⟨fun hp ↦ (hth u hwu).1 _ hp, fun hp ↦ (hth u hwu).2 _ hp⟩
    · have hwu2 : ¬ M₂.rel w u := fun h ↦ hwu ((hrel u).mpr h)
      simp [hwu, hwu2]

/-- L-isomorphic `ILM` provability pre-models satisfy the exact same formulas at every world. -/
theorem IsLIsomorphic.satisfies_iff {M₁ M₂ : ILMProvabilityPreModel W P}
    (h : M₁.IsLIsomorphic M₂) (w : W) (φ : InterpretabilityFormula P) :
    M₁.Satisfies w φ ↔ M₂.Satisfies w φ := by
  induction φ with
  | var p => simp [h.2.1]
  | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr ih₁ ih₂
  | rhd A B =>
    simp only [satisfies_rhd, preserves_piSet_iff, h.1]
    exact forall₂_congr fun u _ ↦ forall_congr' fun E ↦ imp_congr
      ⟨fun hp ↦ (h.2.2 u).1 _ hp, fun hp ↦ (h.2.2 u).2 _ hp⟩
      ⟨fun hp ↦ (h.2.2 u).1 _ hp, fun hp ↦ (h.2.2 u).2 _ hp⟩

end ILMProvabilityPreModel

end ILMProvabilityModels

/-! ### Soundness of $\mathbf{ILM}$ for converse well-founded provability models (§5.2) -/

section SoundnessILM

variable {W P : Type*}

private lemma valid_axK_ilm {M : ILMProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (hNec : M.HasNec) (φ ψ : InterpretabilityFormula P) :
    M.Valid ((box (φ.imp ψ)).imp ((box φ).imp (box ψ))) := fun w h1 h2 ↦ by
  rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hM.1 hNec] at h1 h2 ⊢
  exact fun u hwu ↦ (hM.1 u ⟨w, hwu⟩).1 φ ψ (h1 u hwu) (h2 u hwu)

private lemma valid_ax4_ilm {M : ILMProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (hNec : M.HasNec) (φ : InterpretabilityFormula P) :
    M.Valid ((box φ).imp (box (box φ))) := fun w h1 ↦ by
  rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hM.1 hNec] at h1 ⊢
  exact fun u hwu ↦ hNec u ⟨w, hwu⟩ φ (h1 u hwu)

private lemma valid_axLoeb_ilm {M : ILMProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (hNec : M.HasNec) (hCwf : IsConverseWellFounded M.rel) (φ : InterpretabilityFormula P) :
    M.Valid ((box ((box φ).imp φ)).imp (box φ)) := fun w ↦ by
  refine WellFounded.induction
    (C := fun w ↦ M.Satisfies w ((box ((box φ).imp φ)).imp (box φ))) hCwf.transGen w ?_
  intro w ih hbox
  rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hM.1 hNec] at hbox ⊢
  intro u hwu
  have hloeb_u : (M.theory u).Proves ((box ((box φ).imp φ)).imp (box φ)) :=
    hM.2 u _ (by simp) ⟨w, hwu, fun v hwv ↦ ih v hwv⟩
  have himp_u : (M.theory u).Proves ((box φ).imp φ) := hbox u hwu
  have hbox_imp_u : (M.theory u).Proves (box ((box φ).imp φ)) := hNec u ⟨w, hwu⟩ _ himp_u
  exact (hM.1 u ⟨w, hwu⟩).1 _ _ himp_u ((hM.1 u ⟨w, hwu⟩).1 _ _ hloeb_u hbox_imp_u)

private lemma proves_boxIter_of_valid {M : ILMProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (hNec : M.HasNec) {φ : InterpretabilityFormula P} (hval : M.Valid φ)
    (hacc : ∀ w, M.Accessible w → (M.theory w).Proves φ) :
    ∀ n : ℕ, M.Valid (boxIter n φ)
  | 0 => hval
  | n + 1 => fun w ↦ by
    rw [boxIter_succ, ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hM.1 hNec]
    intro u hwu
    cases n with
    | zero => exact hacc u ⟨w, hwu⟩
    | succ k =>
      exact hM.2 u _ (isPurelyModalILM_boxIter_succ k φ)
        ((proves_boxIter_of_valid hM hNec hval hacc (k + 1)).satisfiesPlus ⟨w, hwu⟩)

private lemma proves_axK_accessible {M : ILMProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (hNec : M.HasNec) {u : W} (hu : M.Accessible u) (φ ψ : InterpretabilityFormula P) :
    (M.theory u).Proves ((box (φ.imp ψ)).imp ((box φ).imp (box ψ))) :=
  hM.2 u _ (by simp) ((valid_axK_ilm hM hNec φ ψ).satisfiesPlus hu)

private lemma proves_ax4_accessible {M : ILMProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (hNec : M.HasNec) {u : W} (hu : M.Accessible u) (φ : InterpretabilityFormula P) :
    (M.theory u).Proves ((box φ).imp (box (box φ))) :=
  hM.2 u _ (by simp) ((valid_ax4_ilm hM hNec φ).satisfiesPlus hu)

private lemma proves_box_mono_accessible {M : ILMProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hNec : M.HasNec) {u : W} (hu : M.Accessible u)
    {φ ψ : InterpretabilityFormula P} (h : (M.theory u).Proves (φ.imp ψ)) :
    (M.theory u).Proves ((box φ).imp (box ψ)) :=
  (hM.1 u hu).1 _ _ (proves_axK_accessible hM hNec hu φ ψ) (hNec u hu _ h)

private lemma proves_diamond_mono_accessible {M : ILMProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hNec : M.HasNec) {u : W} (hu : M.Accessible u)
    {φ ψ : InterpretabilityFormula P} (h : (M.theory u).Proves (φ.imp ψ)) :
    (M.theory u).Proves (φ.diamond.imp ψ.diamond) := by
  have hcl := hM.1 u hu
  have hcontra : (M.theory u).Proves (ψ.neg.imp φ.neg) :=
    hcl.proves_of_derivesCL (Γ := {φ.imp ψ})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        have h1 := hΓ (φ.imp ψ) (by simp)
        simp only [propEval_imp, propEval_neg] at h1 ⊢
        cases hφ : propEval v r φ <;> cases hψ : propEval v r ψ <;> simp_all)
      (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact h)
  have hbm := proves_box_mono_accessible hM hNec hu hcontra
  exact hcl.proves_of_derivesCL (Γ := {(box ψ.neg).imp (box φ.neg)})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have h1 := hΓ ((box ψ.neg).imp (box φ.neg)) (by simp)
      rw [diamond_def, diamond_def]
      simp only [propEval_imp, propEval_neg] at h1 ⊢
      cases hψ : propEval v r (box ψ.neg) <;> cases hφ : propEval v r (box φ.neg) <;> simp_all)
    (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hbm)

private lemma proves_diamond_or_iff_accessible {M : ILMProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hNec : M.HasNec) {u : W} (hu : M.Accessible u)
    (φ ψ : InterpretabilityFormula P) :
    (M.theory u).Proves ((φ.diamond.or ψ.diamond).iff (φ.or ψ).diamond) := by
  have hcl := hM.1 u hu
  have hL1 := proves_diamond_mono_accessible hM hNec hu
    (hcl.proves_of_propEval (φ := φ.imp (φ.or ψ)) fun v r ↦ by
      simp only [propEval_imp, propEval_or]; cases propEval v r φ <;> simp)
  have hL2 := proves_diamond_mono_accessible hM hNec hu
    (hcl.proves_of_propEval (φ := ψ.imp (φ.or ψ)) fun v r ↦ by
      simp only [propEval_imp, propEval_or]; cases propEval v r ψ <;> simp)
  have hR1 := proves_box_mono_accessible hM hNec hu
    (hcl.proves_of_propEval (φ := φ.neg.imp (ψ.neg.imp (φ.or ψ).neg)) fun v r ↦ by
      simp only [propEval_imp, propEval_neg, propEval_or]
      cases propEval v r φ <;> cases propEval v r ψ <;> rfl)
  have hR2 := proves_axK_accessible hM hNec hu ψ.neg (φ.or ψ).neg
  exact hcl.proves_of_derivesCL
    (Γ := {φ.diamond.imp (φ.or ψ).diamond, ψ.diamond.imp (φ.or ψ).diamond,
      (box φ.neg).imp (box (ψ.neg.imp (φ.or ψ).neg)),
      (box (ψ.neg.imp (φ.or ψ).neg)).imp ((box ψ.neg).imp (box (φ.or ψ).neg))})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e1 := hΓ (φ.diamond.imp (φ.or ψ).diamond) (by simp)
      have e2 := hΓ (ψ.diamond.imp (φ.or ψ).diamond) (by simp)
      have e3 := hΓ ((box φ.neg).imp (box (ψ.neg.imp (φ.or ψ).neg))) (by simp)
      have e4 := hΓ ((box (ψ.neg.imp (φ.or ψ).neg)).imp ((box ψ.neg).imp (box (φ.or ψ).neg)))
        (by simp)
      have hd1 : propEval v r φ.diamond = !propEval v r (box φ.neg) := by rw [diamond_def]; simp
      have hd2 : propEval v r ψ.diamond = !propEval v r (box ψ.neg) := by rw [diamond_def]; simp
      have hd3 : propEval v r (φ.or ψ).diamond = !propEval v r (box (φ.or ψ).neg) := by
        rw [diamond_def]; simp
      simp only [propEval_iff, propEval_or, propEval_imp, hd1, hd2, hd3] at e1 e2 e3 e4 ⊢
      cases h1 : propEval v r (box φ.neg) <;> cases h2 : propEval v r (box ψ.neg) <;>
        cases h3 : propEval v r (box (φ.or ψ).neg) <;>
        cases h4 : propEval v r (box (ψ.neg.imp (φ.or ψ).neg)) <;> simp_all)
    (fun _ hm ↦ by
      rcases hm with rfl | rfl | rfl | rfl
      · exact hL1
      · exact hL2
      · exact hR1
      · exact hR2)

private lemma valid_axJ1_ilm {M : ILMProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (hNec : M.HasNec) (φ ψ : InterpretabilityFormula P) :
    M.Valid ((box (φ.imp ψ)).imp (φ.rhd ψ)) := fun w hbox ↦ by
  rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hM.1 hNec] at hbox
  intro u hwu E _ hψE
  have hcl := hM.1 u ⟨w, hwu⟩
  have hφψ := hbox u hwu
  exact hcl.proves_of_derivesCL (Γ := {φ.imp ψ, ψ.imp E})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e1 := hΓ (φ.imp ψ) (by simp)
      have e2 := hΓ (ψ.imp E) (by simp)
      simp only [propEval_imp] at e1 e2 ⊢
      cases h1 : propEval v r φ <;> cases h2 : propEval v r ψ <;>
        cases h3 : propEval v r E <;> simp_all)
    (fun _ hm ↦ hm.elim (fun heq ↦ heq ▸ hφψ) (fun heq ↦ heq ▸ hψE))

private lemma valid_axJ2_ilm (M : ILMProvabilityPreModel W P)
    (φ ψ χ : InterpretabilityFormula P) :
    M.Valid (((φ.rhd ψ).and (ψ.rhd χ)).imp (φ.rhd χ)) := fun w hand ↦ by
  rw [ILMProvabilityPreModel.satisfies_and] at hand
  intro u hwu E hE hχE
  exact hand.1 u hwu E hE (hand.2 u hwu E hE hχE)

private lemma valid_axJ3_ilm {M : ILMProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (φ ψ χ : InterpretabilityFormula P) :
    M.Valid (((φ.rhd χ).and (ψ.rhd χ)).imp ((φ.or ψ).rhd χ)) := fun w hand ↦ by
  rw [ILMProvabilityPreModel.satisfies_and] at hand
  intro u hwu E hE hχE
  have h1 := hand.1 u hwu E hE hχE
  have h2 := hand.2 u hwu E hE hχE
  exact (hM.1 u ⟨w, hwu⟩).proves_of_derivesCL (Γ := {φ.imp E, ψ.imp E})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e1 := hΓ (φ.imp E) (by simp)
      have e2 := hΓ (ψ.imp E) (by simp)
      simp only [propEval_imp, propEval_or] at e1 e2 ⊢
      cases h1 : propEval v r φ <;> cases h2 : propEval v r ψ <;>
        cases h3 : propEval v r E <;> simp_all)
    (fun _ hm ↦ hm.elim (fun heq ↦ heq ▸ h1) (fun heq ↦ heq ▸ h2))

private lemma valid_axJ5_ilm {M : ILMProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (hNec : M.HasNec) (φ : InterpretabilityFormula P) :
    M.Valid (φ.diamond.rhd φ) := fun w u hwu _ ⟨E, hEq⟩ hφE ↦ by
  subst hEq
  have hu : M.Accessible u := ⟨w, hwu⟩
  have hcl := hM.1 u hu
  have h1 := proves_diamond_mono_accessible hM hNec hu hφE
  have h4 := proves_ax4_accessible hM hNec hu E.neg
  have hdn : (M.theory u).Proves ((box E.neg).imp E.diamond.neg) :=
    hcl.proves_of_propEval fun v r ↦ by
      rw [diamond_def]; simp only [propEval_imp, propEval_neg]
      cases propEval v r (box E.neg) <;> rfl
  have hbox_dn := proves_box_mono_accessible hM hNec hu hdn
  exact hcl.proves_of_derivesCL
    (Γ := {φ.diamond.imp E.diamond.diamond, (box E.neg).imp (box (box E.neg)),
      (box (box E.neg)).imp (box E.diamond.neg)})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e1 := hΓ (φ.diamond.imp E.diamond.diamond) (by simp)
      have e2 := hΓ ((box E.neg).imp (box (box E.neg))) (by simp)
      have e3 := hΓ ((box (box E.neg)).imp (box E.diamond.neg)) (by simp)
      have hdE : propEval v r E.diamond = !propEval v r (box E.neg) := by
        rw [diamond_def]; simp
      have hdEE : propEval v r E.diamond.diamond = !propEval v r (box E.diamond.neg) := by
        rw [diamond_def]; simp
      simp only [propEval_imp, hdE, hdEE] at e1 e2 e3 ⊢
      cases hA : propEval v r φ.diamond <;> cases hB : propEval v r (box E.neg) <;>
        cases hC : propEval v r (box (box E.neg)) <;>
        cases hD : propEval v r (box E.diamond.neg) <;> simp_all)
    (fun _ hm ↦ by
      rcases hm with rfl | rfl | rfl
      · exact h1
      · exact h4
      · exact hbox_dn)

private lemma valid_axM_ilm {M : ILMProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (hNec : M.HasNec) (φ ψ χ : InterpretabilityFormula P) :
    M.Valid ((φ.rhd ψ).imp ((χ.box.and φ).rhd (χ.box.and ψ))) := fun w hrhd u hwu _ ⟨E, hEq⟩ hE ↦ by
  subst hEq
  have hu : M.Accessible u := ⟨w, hwu⟩
  have hcl := hM.1 u hu
  have hboxdn1 := proves_box_mono_accessible hM hNec hu
    (hcl.proves_of_propEval (φ := χ.neg.neg.imp χ) fun v r ↦ by
      simp only [propEval_imp, propEval_neg]; cases propEval v r χ <;> rfl)
  have hboxdn2 := proves_box_mono_accessible hM hNec hu
    (hcl.proves_of_propEval (φ := χ.imp χ.neg.neg) fun v r ↦ by
      simp only [propEval_imp, propEval_neg]; cases propEval v r χ <;> rfl)
  have hdor := proves_diamond_or_iff_accessible hM hNec hu E χ.neg
  have hψ_or : (M.theory u).Proves (ψ.imp (E.or χ.neg).diamond) :=
    hcl.proves_of_derivesCL
      (Γ := {(χ.box.and ψ).imp E.diamond, (E.diamond.or χ.neg.diamond).iff (E.or χ.neg).diamond,
        (box χ.neg.neg).imp (box χ)})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        have e1 := hΓ ((χ.box.and ψ).imp E.diamond) (by simp)
        have e2 := hΓ ((E.diamond.or χ.neg.diamond).iff (E.or χ.neg).diamond) (by simp)
        have e3 := hΓ ((box χ.neg.neg).imp (box χ)) (by simp)
        have hdχ : propEval v r χ.neg.diamond = !propEval v r (box χ.neg.neg) := by
          rw [diamond_def]; simp
        simp only [propEval_imp, propEval_and, propEval_iff, propEval_or, hdχ] at e1 e2 e3 ⊢
        cases h1 : propEval v r χ.box <;> cases h2 : propEval v r ψ <;>
          cases h3 : propEval v r E.diamond <;> cases h4 : propEval v r (box χ.neg.neg) <;>
          cases h5 : propEval v r (E.or χ.neg).diamond <;> simp_all)
      (fun _ hm ↦ by
        rcases hm with rfl | rfl | rfl
        · exact hE
        · exact hdor
        · exact hboxdn1)
  have hφ_or : (M.theory u).Proves (φ.imp (E.or χ.neg).diamond) :=
    hrhd u hwu (E.or χ.neg).diamond ⟨E.or χ.neg, rfl⟩ hψ_or
  exact hcl.proves_of_derivesCL
    (Γ := {φ.imp (E.or χ.neg).diamond, (E.diamond.or χ.neg.diamond).iff (E.or χ.neg).diamond,
      (box χ).imp (box χ.neg.neg)})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e1 := hΓ (φ.imp (E.or χ.neg).diamond) (by simp)
      have e2 := hΓ ((E.diamond.or χ.neg.diamond).iff (E.or χ.neg).diamond) (by simp)
      have e3 := hΓ ((box χ).imp (box χ.neg.neg)) (by simp)
      have hdχ : propEval v r χ.neg.diamond = !propEval v r (box χ.neg.neg) := by
        rw [diamond_def]; simp
      simp only [propEval_imp, propEval_and, propEval_iff, propEval_or, hdχ] at e1 e2 e3 ⊢
      cases h1 : propEval v r χ.box <;> cases h2 : propEval v r φ <;>
        cases h3 : propEval v r E.diamond <;> cases h4 : propEval v r (box χ.neg.neg) <;>
        cases h5 : propEval v r (E.or χ.neg).diamond <;> simp_all)
    (fun _ hm ↦ by
      rcases hm with rfl | rfl | rfl
      · exact hφ_or
      · exact hdor
      · exact hboxdn2)

private lemma valid_box_of_valid_purelyModal {M : ILMProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hNec : M.HasNec) {φ : InterpretabilityFormula P}
    (hpm : IsPurelyModalILM φ) (hval : M.Valid φ) : M.Valid φ.box := fun w ↦ by
  rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hM.1 hNec]
  exact fun u hwu ↦ hM.2 u φ hpm (hval.satisfiesPlus ⟨w, hwu⟩)

/-- Theorem `Soundness-ILM` (`K-seman.tex:1595-1659`): $\mathbf{ILM}$ is sound for converse
well-founded `ILM` provability models with necessitation. -/
theorem soundness_ILM {M : ILMProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (hNec : M.HasNec) (hCwf : IsConverseWellFounded M.rel)
    {φ : InterpretabilityFormula P} (h : DerivesILM ∅ φ) : M.Valid φ := by
  induction h with
  | hyp hm => exact hm.elim
  | taut n ht =>
    exact proves_boxIter_of_valid hM hNec
      (fun w ↦ M.satisfies_of_derivesCL w ht fun _ hm ↦ hm.elim)
      (fun u hu ↦ (hM.1 u hu).2 _ ht) n
  | axK n φ ψ =>
    exact proves_boxIter_of_valid hM hNec (valid_axK_ilm hM hNec φ ψ)
      (fun u hu ↦ proves_axK_accessible hM hNec hu φ ψ) n
  | ax4 φ => exact valid_ax4_ilm hM hNec φ
  | axBox4 φ => exact valid_box_of_valid_purelyModal hM hNec (by simp) (valid_ax4_ilm hM hNec φ)
  | axLoeb φ => exact valid_axLoeb_ilm hM hNec hCwf φ
  | axBoxLoeb φ =>
    exact valid_box_of_valid_purelyModal hM hNec (by simp) (valid_axLoeb_ilm hM hNec hCwf φ)
  | axJ1 φ ψ => exact valid_axJ1_ilm hM hNec φ ψ
  | axBoxJ1 φ ψ =>
    exact valid_box_of_valid_purelyModal hM hNec (by simp) (valid_axJ1_ilm hM hNec φ ψ)
  | axJ2 φ ψ χ => exact valid_axJ2_ilm M φ ψ χ
  | axBoxJ2 φ ψ χ =>
    exact valid_box_of_valid_purelyModal hM hNec (by simp) (valid_axJ2_ilm M φ ψ χ)
  | axJ3 φ ψ χ => exact valid_axJ3_ilm hM φ ψ χ
  | axBoxJ3 φ ψ χ =>
    exact valid_box_of_valid_purelyModal hM hNec (by simp) (valid_axJ3_ilm hM φ ψ χ)
  | axJ5 φ => exact valid_axJ5_ilm hM hNec φ
  | axBoxJ5 φ => exact valid_box_of_valid_purelyModal hM hNec (by simp) (valid_axJ5_ilm hM hNec φ)
  | axM φ ψ χ => exact valid_axM_ilm hM hNec φ ψ χ
  | axBoxM φ ψ χ =>
    exact valid_box_of_valid_purelyModal hM hNec (by simp) (valid_axM_ilm hM hNec φ ψ χ)
  | mp _ _ ih₁ ih₂ => exact fun w ↦ ih₁ w (ih₂ w)

/-- Every accessible world's theory in a converse well-founded `ILM` provability model with
necessitation proves every theorem of $\mathbf{ILM}$. -/
theorem proves_of_derivesILM_of_accessible {M : ILMProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hNec : M.HasNec) (hCwf : IsConverseWellFounded M.rel)
    {u : W} (hu : M.Accessible u) {φ : InterpretabilityFormula P} (h : DerivesILM ∅ φ) :
    (M.theory u).Proves φ := by
  rcases hu with ⟨w, hwu⟩
  have hbox := soundness_ILM hM hNec hCwf h.nec w
  rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hM.1 hNec] at hbox
  exact hbox u hwu

end SoundnessILM

/-! ### Veltman unravelling and completeness of $\mathbf{ILM}$ (§5.2) -/

section VeltmanUnravelling

variable {W P : Type*}

/-- World set `W₀` of the Veltman unravelling (`K-seman.tex:1669-1670`): nonempty finite
`M.rel`-chains in `W`. -/
@[expose] def VeltmanUnravWorld (M : ValuedVeltmanFrame W P) : Type _ :=
  {l : List W // l ≠ [] ∧ l.IsChain M.rel}

namespace VeltmanUnravWorld

/-- Last element `ℓ(σ)` of a nonempty chain `σ : VeltmanUnravWorld M`. -/
@[expose] def last {M : ValuedVeltmanFrame W P} (σ : VeltmanUnravWorld M) : W :=
  σ.1.getLast σ.2.1

/-- Singleton chain `⟨w⟩ : VeltmanUnravWorld M`. -/
@[expose] def singleton (M : ValuedVeltmanFrame W P) (w : W) : VeltmanUnravWorld M :=
  ⟨[w], List.cons_ne_nil w [], List.isChain_singleton w⟩

@[simp] lemma last_singleton (M : ValuedVeltmanFrame W P) (w : W) :
    (singleton M w).last = w := rfl

/-- Appending an `M.rel`-successor `w` to a chain `σ`. -/
@[expose] def snoc {M : ValuedVeltmanFrame W P} (σ : VeltmanUnravWorld M) {w : W}
    (h : M.rel σ.last w) : VeltmanUnravWorld M :=
  ⟨σ.1 ++ [w], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil w []), by
    rw [List.isChain_append]
    refine ⟨σ.2.2, List.isChain_singleton w, fun x hx y hy ↦ ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have hx' : x = σ.last := by
      have hgl := List.getLast?_eq_some_getLast σ.2.1
      rw [Option.mem_def, hgl, Option.some.injEq] at hx
      exact hx.symm
    exact hx' ▸ h⟩

@[simp] lemma snoc_val {M : ValuedVeltmanFrame W P} (σ : VeltmanUnravWorld M) {w : W}
    (h : M.rel σ.last w) : (σ.snoc h).1 = σ.1 ++ [w] := rfl

@[simp] lemma last_snoc {M : ValuedVeltmanFrame W P} (σ : VeltmanUnravWorld M) {w : W}
    (h : M.rel σ.last w) : (σ.snoc h).last = w := by
  simp [last, snoc]

lemma nonempty_unrav (M : ValuedVeltmanFrame W P) : Nonempty (VeltmanUnravWorld M) :=
  let ⟨w⟩ := M.nonempty; ⟨singleton M w⟩

/-- Every chain in a Veltman frame has no duplicate elements. -/
lemma nodup {M : ValuedVeltmanFrame W P} (σ : VeltmanUnravWorld M) : σ.1.Nodup := by
  have hrel : ∀ {l : List W}, l.IsChain M.rel → l.Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a t ih =>
      intro hch
      rw [List.nodup_cons]
      refine ⟨fun ha ↦ ?_, ih hch.tail⟩
      have hreach : ∀ {b : W} {s : List W}, (b :: s).IsChain M.rel →
          ∀ x ∈ s, M.rel b x := by
        intro b s
        induction s generalizing b with
        | nil => intro _ _ h; simp at h
        | cons c s' ihs =>
          intro hcs x hx
          rcases List.isChain_cons_cons.mp hcs with ⟨hbc, hcs'⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hbc
          · exact M.rel_trans hbc (ihs hcs' x hx')
      exact M.rel_irrefl a (hreach hch a ha)
  exact hrel σ.2.2

/-- When `W` is finite, the unravelling world type `VeltmanUnravWorld M` is finite. -/
theorem finite_unrav [Finite W] (M : ValuedVeltmanFrame W P) :
    Finite (VeltmanUnravWorld M) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let f : VeltmanUnravWorld M → Fin (Fintype.card W + 1) × (Fin (Fintype.card W) → Option W) :=
    fun σ ↦ (⟨σ.1.length, Nat.lt_succ_of_le σ.nodup.length_le_card⟩, fun i ↦ σ.1[i.1]?)
  refine Finite.of_injective f fun σ₁ σ₂ heq ↦ ?_
  have hlen : σ₁.1.length = σ₂.1.length := congrArg (fun p ↦ p.1.1) heq
  have hfun : (fun i : Fin (Fintype.card W) ↦ σ₁.1[i.1]?) =
      (fun i : Fin (Fintype.card W) ↦ σ₂.1[i.1]?) := congrArg Prod.snd heq
  apply Subtype.ext
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hicard : i < Fintype.card W := lt_of_lt_of_le hi₁ σ₁.nodup.length_le_card
  have hget := congrFun hfun ⟨i, hicard⟩
  simpa [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using hget

end VeltmanUnravWorld

/-- Immediate-extension accessibility relation `σ ⊏₀ τ` (`K-seman.tex:1671-1673`). -/
@[expose] def unravRel (M : ValuedVeltmanFrame W P) (σ τ : VeltmanUnravWorld M) : Prop :=
  ∃ w : W, τ.1 = σ.1 ++ [w]

lemma unravRel_snoc {M : ValuedVeltmanFrame W P} (σ : VeltmanUnravWorld M) {w : W}
    (h : M.rel σ.last w) : unravRel M σ (σ.snoc h) :=
  ⟨w, rfl⟩

lemma rel_last_of_unravRel {M : ValuedVeltmanFrame W P} {σ τ : VeltmanUnravWorld M}
    (h : unravRel M σ τ) : M.rel σ.last τ.last := by
  rcases h with ⟨w, hτ⟩
  have hch := τ.2.2
  rw [hτ, List.isChain_append] at hch
  have hgl : τ.last = w := by
    simp only [VeltmanUnravWorld.last, hτ, List.getLast_append_singleton]
  rw [hgl]
  exact hch.2.2 σ.last (by rw [Option.mem_def, List.getLast?_eq_some_getLast σ.2.1]; rfl) w rfl

lemma unravRel_unique_pred {M : ValuedVeltmanFrame W P} {σ₁ σ₂ τ : VeltmanUnravWorld M}
    (h₁ : unravRel M σ₁ τ) (h₂ : unravRel M σ₂ τ) : σ₁ = σ₂ := by
  rcases h₁ with ⟨w₁, hw₁⟩; rcases h₂ with ⟨w₂, hw₂⟩
  apply Subtype.ext
  exact (List.append_inj_left' (hw₁.symm.trans hw₂) rfl)

lemma unravRel_isTreeRel (M : ValuedVeltmanFrame W P) : IsTreeRel (unravRel M) :=
  fun _ _ _ h₁ h₂ ↦ Or.inl (unravRel_unique_pred h₁ h₂)

lemma unravRel_isConverseWellFounded (M : ValuedVeltmanFrame W P) :
    IsConverseWellFounded (unravRel M) :=
  Subrelation.wf (fun h ↦ rel_last_of_unravRel h) (InvImage.wf VeltmanUnravWorld.last M.wf_inv)

/-- Unravelled sibling relation `σ ⪯₀ τ` (`K-seman.tex:1674-1679`). -/
@[expose] def unravSrel (M : ValuedVeltmanFrame W P) (σ τ : VeltmanUnravWorld M) : Prop :=
  ∃ η : VeltmanUnravWorld M, unravRel M η σ ∧ unravRel M η τ ∧ M.srel η.last σ.last τ.last

lemma unravSrel_refl_of_unravRel {M : ValuedVeltmanFrame W P} {η σ : VeltmanUnravWorld M}
    (h : unravRel M η σ) : unravSrel M σ σ :=
  ⟨η, h, h, M.srel_refl (rel_last_of_unravRel h)⟩

lemma unravSrel_trans {M : ValuedVeltmanFrame W P} {σ τ ζ : VeltmanUnravWorld M}
    (h₁ : unravSrel M σ τ) (h₂ : unravSrel M τ ζ) : unravSrel M σ ζ := by
  rcases h₁ with ⟨η₁, hη₁σ, hη₁τ, hs₁⟩
  rcases h₂ with ⟨η₂, hη₂τ, hη₂ζ, hs₂⟩
  rcases unravRel_unique_pred hη₁τ hη₂τ with rfl
  exact ⟨η₁, hη₁σ, hη₂ζ, M.srel_trans hs₁ hs₂⟩

/-- Satisfaction `V₀, σ ⊨ φ` in the unravelled Veltman model (`K-seman.tex:1680-1689`). -/
@[expose] def unravSatisfies (M : ValuedVeltmanFrame W P) :
    VeltmanUnravWorld M → InterpretabilityFormula P → Prop
  | σ, .var p => σ.last ∈ M.val p
  | _, .bot => False
  | σ, .imp φ ψ => unravSatisfies M σ φ → unravSatisfies M σ ψ
  | σ, .rhd φ ψ => ∀ τ, unravRel M σ τ →
      (∃ η, unravSrel M τ η ∧ unravSatisfies M η φ) →
      (∃ η, unravSrel M τ η ∧ unravSatisfies M η ψ)

/-- Lemma `lem-unrav` (`K-seman.tex:1694-1701`): satisfaction in the unravelling coincides with
satisfaction at the last world of the original Veltman model. -/
theorem lem_unrav (M : ValuedVeltmanFrame W P) (σ : VeltmanUnravWorld M)
    (φ : InterpretabilityFormula P) :
    unravSatisfies M σ φ ↔ M.Satisfies σ.last φ := by
  induction φ generalizing σ with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ σ) (ih₂ σ)
  | rhd A B ihA ihB =>
    rw [ValuedVeltmanFrame.satisfies_rhd_iff_exists]
    constructor
    · intro h v hσv ⟨z, hvz, hAz⟩
      have hτ : unravRel M σ (σ.snoc hσv) := unravRel_snoc σ hσv
      have hη : unravRel M σ (σ.snoc (M.srel_mem_right hvz)) := unravRel_snoc σ _
      have hs : unravSrel M (σ.snoc hσv) (σ.snoc (M.srel_mem_right hvz)) :=
        ⟨σ, hτ, hη, by simpa using hvz⟩
      rcases h (σ.snoc hσv) hτ ⟨σ.snoc (M.srel_mem_right hvz), hs,
        (ihA _).mpr (by simpa using hAz)⟩ with ⟨ζ, ⟨η', hη'τ, hη'ζ, hs'⟩, hBζ⟩
      rcases unravRel_unique_pred hτ hη'τ with rfl
      exact ⟨ζ.last, by simpa using hs', (ihB ζ).mp hBζ⟩
    · intro h τ hστ ⟨η, ⟨η', hη'τ, hη'η, hs'⟩, hAη⟩
      rcases unravRel_unique_pred hστ hη'τ with rfl
      rcases h τ.last (rel_last_of_unravRel hστ) ⟨η.last, hs', (ihA η).mp hAη⟩ with
        ⟨z, htz, hBz⟩
      have hζ := unravRel_snoc σ (M.srel_mem_right htz)
      exact ⟨σ.snoc (M.srel_mem_right htz), ⟨σ, hστ, hζ, by simpa using htz⟩,
        (ihB _).mpr (by simpa using hBz)⟩

/-- Remark `lem-unrav2` (`K-seman.tex:1703-1709`): asymmetric characterization of `rhd` in `V₀`. -/
theorem lem_unrav2 (M : ValuedVeltmanFrame W P) (σ : VeltmanUnravWorld M)
    (C D : InterpretabilityFormula P) :
    unravSatisfies M σ (C.rhd D) ↔
      ∀ τ, unravRel M σ τ → unravSatisfies M τ C →
        ∃ η, unravSrel M τ η ∧ unravSatisfies M η D := by
  constructor
  · intro h τ hστ hC
    exact h τ hστ ⟨τ, unravSrel_refl_of_unravRel hστ, hC⟩
  · intro h τ hστ ⟨η, hτη, hCη⟩
    rcases hτη with ⟨ξ, hξτ, hξη, hs⟩
    rcases unravRel_unique_pred hστ hξτ with rfl
    rcases h η hξη hCη with ⟨ζ, hηζ, hDζ⟩
    exact ⟨ζ, unravSrel_trans ⟨σ, hστ, hξη, hs⟩ hηζ, hDζ⟩

/-- Provability model associated to the Veltman unravelling (`K-seman.tex:1723-1730`). -/
@[expose] def ofVeltmanUnrav (M : ValuedVeltmanFrame W P) :
    ILMProvabilityPreModel (VeltmanUnravWorld M) P where
  nonempty := VeltmanUnravWorld.nonempty_unrav M
  relSet := {p | unravRel M p.1 p.2}
  theory σ :=
    { axioms := {B | ∀ τ, unravSrel M σ τ → unravSatisfies M τ B}
      rules := ∅ }
  val p := {σ | σ.last ∈ M.val p}

lemma ofVeltmanUnrav_proves_iff (M : ValuedVeltmanFrame W P) (σ : VeltmanUnravWorld M)
    (B : InterpretabilityFormula P) :
    ((ofVeltmanUnrav M).theory σ).Proves B ↔ ∀ τ, unravSrel M σ τ → unravSatisfies M τ B :=
  PropTheory.proves_iff_of_rules_empty rfl

/-- Claim 1 of Theorem `completeness-ILM` (`K-seman.tex:1731-1763`): satisfaction in
`ofVeltmanUnrav M` coincides with satisfaction in `V₀` (and hence in `M` at `σ.last`). -/
theorem ofVeltmanUnrav_satisfies_iff (M : ValuedVeltmanFrame W P) (σ : VeltmanUnravWorld M)
    (B : InterpretabilityFormula P) :
    (ofVeltmanUnrav M).Satisfies σ B ↔ unravSatisfies M σ B := by
  induction B generalizing σ with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ σ) (ih₂ σ)
  | rhd C D ihC ihD =>
    rw [ILMProvabilityPreModel.satisfies_rhd, lem_unrav2]
    constructor
    · intro h τ hστ hCτ
      have hpres := (preserves_piSet_iff.mp (h τ hστ)) bot
      by_contra hno
      push Not at hno
      have hD : ((ofVeltmanUnrav M).theory τ).Proves (D.imp bot.diamond) := by
        rw [ofVeltmanUnrav_proves_iff]
        intro η hτη hDη
        exact False.elim (hno η hτη hDη)
      have hC := (ofVeltmanUnrav_proves_iff M τ (C.imp bot.diamond)).mp (hpres hD)
      have hbot := (lem_unrav M τ bot.diamond).mp (hC τ (unravSrel_refl_of_unravRel hστ) hCτ)
      rw [ValuedVeltmanFrame.satisfies_diamond] at hbot
      rcases hbot with ⟨_, _, hf⟩
      exact hf
    · intro h τ hστ _ ⟨E, hEq⟩ hDE
      subst hEq
      rw [ofVeltmanUnrav_proves_iff] at hDE ⊢
      intro η hτη hCη
      by_contra hnotE
      have hboxNegE : M.Satisfies η.last (box E.neg) := by
        have h1 : unravSatisfies M η E.diamond.neg := hnotE
        have h2 := (lem_unrav M η E.diamond.neg).mp h1
        simpa [diamond_def] using h2
      have hMont : M.Satisfies σ.last ((E.neg.box.and C).rhd (E.neg.box.and D)) :=
        sound_ILM_veltman M (DerivesILM.axM C D E.neg) σ.last
          ((lem_unrav M σ (C.rhd D)).mp ((lem_unrav2 M σ C D).mpr h))
      rcases hτη with ⟨ξ, hξτ, hξη, hs⟩
      rcases unravRel_unique_pred hστ hξτ with rfl
      have hPrem : M.Satisfies η.last (E.neg.box.and C) :=
        (ValuedVeltmanFrame.satisfies_and M η.last _ _).mpr ⟨hboxNegE, (lem_unrav M η C).mp hCη⟩
      rcases hMont η.last (rel_last_of_unravRel hξη) hPrem with ⟨z, hηz, hConc⟩
      rw [ValuedVeltmanFrame.satisfies_and] at hConc
      have hζ := unravRel_snoc σ (M.srel_mem_right hηz)
      have hτζ : unravSrel M τ (σ.snoc (M.srel_mem_right hηz)) :=
        ⟨σ, hστ, hζ, M.srel_trans hs (by simpa using hηz)⟩
      have hDEζ := hDE (σ.snoc (M.srel_mem_right hηz)) hτζ
        ((lem_unrav M _ D).mpr (by simpa using hConc.2))
      have hDiam := (lem_unrav M _ E.diamond).mp hDEζ
      rw [ValuedVeltmanFrame.satisfies_diamond] at hDiam
      rcases hDiam with ⟨z', hzz', hEz'⟩
      have hboxZ := (ValuedVeltmanFrame.satisfies_box M z E.neg).mp hConc.1
      exact hboxZ z' (by simpa using hzz') hEz'

/-- Claim 2a of Theorem `completeness-ILM` (`K-seman.tex:1765-1785`): `ofVeltmanUnrav M` is an
`ILM` provability model. -/
theorem ofVeltmanUnrav_isProvabilityModel (M : ValuedVeltmanFrame W P) :
    (ofVeltmanUnrav M).IsProvabilityModel := by
  refine ⟨fun σ _ ↦ ⟨fun φ ψ himp hφ ↦ ?_, fun φ ht ↦ ?_⟩, fun σ B _ hplus ↦ ?_⟩
  · rw [ofVeltmanUnrav_proves_iff] at himp hφ ⊢
    exact fun τ hστ ↦ himp τ hστ (hφ τ hστ)
  · rw [ofVeltmanUnrav_proves_iff]
    intro τ _
    exact (lem_unrav M τ φ).mpr
      (sound_ILM_veltman M ht.toILM τ.last)
  · rw [ofVeltmanUnrav_proves_iff]
    rcases hplus with ⟨u, huσ, hall⟩
    intro σ' hσσ'
    rcases hσσ' with ⟨ξ, hξσ, hξσ', _⟩
    rcases unravRel_unique_pred huσ hξσ with rfl
    exact (ofVeltmanUnrav_satisfies_iff M σ' B).mp (hall σ' (relPlus_single hξσ'))

/-- Claim 2b of Theorem `completeness-ILM` (`K-seman.tex:1770-1772`): `ofVeltmanUnrav M` has
necessitation. -/
theorem ofVeltmanUnrav_hasNec (M : ValuedVeltmanFrame W P) :
    (ofVeltmanUnrav M).HasNec := fun σ _ B hB ↦ by
  rw [ofVeltmanUnrav_proves_iff] at hB ⊢
  intro τ hστ
  rw [lem_unrav, ValuedVeltmanFrame.satisfies_box]
  intro z hτz
  rcases hστ with ⟨η, hησ, hητ, hs⟩
  have hσz : M.rel σ.last z := M.srel_rel_trans hs hτz
  have hηz : M.rel η.last z := M.rel_trans (rel_last_of_unravRel hησ) hσz
  have hσs : M.srel η.last σ.last z := M.rel_trans_srel (rel_last_of_unravRel hησ) hσz
  have hζ : unravRel M η (η.snoc hηz) := unravRel_snoc η hηz
  have hσζ : unravSrel M σ (η.snoc hηz) := ⟨η, hησ, hζ, by simpa using hσs⟩
  have := (lem_unrav M (η.snoc hηz) B).mp (hB (η.snoc hηz) hσζ)
  simpa using this

/-- Transport of an `ILM` provability pre-model along an equivalence of world types. -/
@[expose] def ILMProvabilityPreModel.mapEquiv {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (M : ILMProvabilityPreModel W₁ P) : ILMProvabilityPreModel W₂ P where
  nonempty := ⟨e M.nonempty.some⟩
  relSet := {p | M.rel (e.symm p.1) (e.symm p.2)}
  theory x := M.theory (e.symm x)
  val p := e.symm ⁻¹' M.val p

@[simp] lemma ILMProvabilityPreModel.mapEquiv_rel {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (M : ILMProvabilityPreModel W₁ P) (x y : W₂) :
    (M.mapEquiv e).rel x y ↔ M.rel (e.symm x) (e.symm y) :=
  (Iff.rfl : (M.mapEquiv e).rel x y ↔ M.rel (e.symm x) (e.symm y))

@[simp] lemma ILMProvabilityPreModel.mapEquiv_theory {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (M : ILMProvabilityPreModel W₁ P) (x : W₂) :
    (M.mapEquiv e).theory x = M.theory (e.symm x) := rfl

@[simp] lemma ILMProvabilityPreModel.mapEquiv_val {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (M : ILMProvabilityPreModel W₁ P) (p : P) :
    (M.mapEquiv e).val p = e.symm ⁻¹' M.val p := rfl

/-- Satisfaction is preserved and reflected under `ILMProvabilityPreModel.mapEquiv`. -/
theorem ILMProvabilityPreModel.mapEquiv_satisfies_iff {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (M : ILMProvabilityPreModel W₁ P) (w : W₁) (φ : InterpretabilityFormula P) :
    (M.mapEquiv e).Satisfies (e w) φ ↔ M.Satisfies w φ := by
  induction φ generalizing w with
  | var p => simp
  | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ w) (ih₂ w)
  | rhd A B =>
    simp only [satisfies_rhd, mapEquiv_rel, mapEquiv_theory, Equiv.symm_apply_apply]
    exact ⟨fun h u hwu ↦ by simpa using h (e u) (by simpa using hwu),
      fun h u hwu ↦ h (e.symm u) hwu⟩

/-- Theorem `completeness-ILM` (`K-seman.tex:1711-1788`): $\mathbf{ILM}$ is complete for finite
tree converse well-founded `ILM` provability models with necessitation. -/
theorem completeness_ILM {P : Type u} {φ : InterpretabilityFormula P}
    (h : ∀ (W : Type v) [Finite W] (M : ILMProvabilityPreModel W P),
      M.IsProvabilityModel → M.HasNec → IsTreeRel M.rel →
      IsConverseWellFounded M.rel → M.Valid φ) :
    DerivesILM ∅ φ := by
  by_contra hnot
  obtain ⟨m, M, w₀, hnsat⟩ := exists_fin_countermodel_of_not_derivesILM hnot
  have : Finite (VeltmanUnravWorld M) := VeltmanUnravWorld.finite_unrav M
  let e : VeltmanUnravWorld M ≃ ULift.{v} (VeltmanUnravWorld M) := Equiv.ulift.symm
  let P₀ := ofVeltmanUnrav M
  let P₁ := P₀.mapEquiv e
  have hlift : ∀ {a b}, relPlus P₀.rel a b → relPlus P₁.rel (e a) (e b) := fun hab ↦ by
    induction hab with
    | single hxy =>
      exact .single ((ILMProvabilityPreModel.mapEquiv_rel e P₀ _ _).mpr (by simpa using hxy))
    | tail _ hxy ih =>
      exact .tail ih ((ILMProvabilityPreModel.mapEquiv_rel e P₀ _ _).mpr (by simpa using hxy))
  have hTree₁ : IsTreeRel P₁.rel := fun x y z hxz hyz ↦ by
    rcases unravRel_isTreeRel M (e.symm x) (e.symm y) (e.symm z) hxz hyz with heq | h1 | h2
    · exact Or.inl (e.symm.injective heq)
    · exact Or.inr (Or.inl (by simpa using hlift h1))
    · exact Or.inr (Or.inr (by simpa using hlift h2))
  have hCwf₁ : IsConverseWellFounded P₁.rel :=
    InvImage.wf e.symm (unravRel_isConverseWellFounded M)
  have hPM₁ : P₁.IsProvabilityModel := by
    refine ⟨fun x ⟨u, hux⟩ ↦ (ofVeltmanUnrav_isProvabilityModel M).1 (e.symm x) ⟨e.symm u, hux⟩,
      fun x ψ hpm ⟨u, hux, hall⟩ ↦ (ofVeltmanUnrav_isProvabilityModel M).2 (e.symm x) ψ hpm
        ⟨e.symm u, hux, fun v huv ↦ ?_⟩⟩
    exact (ILMProvabilityPreModel.mapEquiv_satisfies_iff e P₀ v ψ).mp
      (hall (e v) (by simpa using hlift huv))
  have hNec₁ : P₁.HasNec := fun x ⟨u, hux⟩ ↦
    ofVeltmanUnrav_hasNec M (e.symm x) ⟨e.symm u, hux⟩
  have hval := h (ULift.{v} (VeltmanUnravWorld M)) P₁ hPM₁ hNec₁ hTree₁ hCwf₁
    (e (VeltmanUnravWorld.singleton M w₀))
  have hsat₀ := (ILMProvabilityPreModel.mapEquiv_satisfies_iff e P₀ _ φ).mp hval
  exact hnsat ((lem_unrav M (VeltmanUnravWorld.singleton M w₀) φ).mp
    ((ofVeltmanUnrav_satisfies_iff M _ φ).mp hsat₀))

end VeltmanUnravelling

end Papers.arxiv_2510_06696

