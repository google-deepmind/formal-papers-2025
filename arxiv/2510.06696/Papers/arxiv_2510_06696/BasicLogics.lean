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

public import PaperLib.Logic.Modal.ProvabilityCompleteness
public import Papers.arxiv_2510_06696.Defs

/-!
# Unimodal Provability Models for K, K4, S4, and GL

Formalization of the unimodal provability-model semantics, Kripke-to-provability translations,
soundness, finite-model completeness, local tabularity, and strong completeness of $\mathbf{GL}$
from *Provability Models* by Mojtaba Mojtahedi and Borja Sierra Miranda (`arXiv:2510.06696`):

- **Purely modal validity**: `proves_of_valid_of_isPurelyModal` (valid purely modal formulas are
  provable in every accessible world's theory).
- **Kripke-to-provability translation**: `ofKripkeModel` and `ofTransKripkeModel`, together with
  `lem1_kripke_to_provability` and `lem1_trans_kripke_to_provability` (plus closure under Löb's
  rule on converse well-founded transitive Kripke models).
- **Soundness and completeness for $\mathbf{K}$, $\mathbf{K4}$, and $\mathbf{S4}$**:
  `soundness_K`, `completeness_K`, `soundness_K4_of_hasNec`, `soundness_K4_of_trans`,
  `completeness_K4`, `soundness_S4_of_hasNec`, `soundness_S4_of_trans`, `completeness_S4`, and
  the converse translation `lem2_s4_equivalence` for transitive locally sound and locally complete
  provability models.
- **Soundness, finite falsum characterization, local tabularity, and completeness for
  $\mathbf{GL}$**: `soundness_GL` (all four combinations of necessitation/transitivity and Löb's
  rule/converse well-foundedness), `finfals_GL`, `gl_local_tabularity`, and `completeness_GL`.
- **Strong completeness of $\mathbf{GL}$**: the canonical sequence provability model
  `canonicalGLModelEmptyRules` and its l-isomorphic rule-augmented counterpart `canonicalGLModel`,
  truth lemma `canonicalGL_truth`, `canonicalGL_isProvabilityModel`,
  `canonicalGL_hasNec_hasLoeb`, and `strong_completeness_GL`.

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_06696

universe u v

open UnimodalFormula

/-! ### Purely modal validity at accessible worlds -/

section PurelyModalValidity

variable {W P : Type*}

/-- If a purely modal formula `φ` is valid in a provability model `M`, then `φ` is provable in the
theory of every accessible world of `M`. -/
theorem proves_of_valid_of_isPurelyModal {M : ProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) {φ : UnimodalFormula P} (hφ : IsPurelyModal φ)
    (hvalid : M.Valid φ) {w : W} (hw : M.Accessible w) : (M.theory w).Proves φ :=
  hM.proves_of_valid_of_isPurelyModal hφ hvalid hw

end PurelyModalValidity

/-! ### Kripke-to-provability model translations -/

section KripkeTranslation

variable {W P : Type*}

/-- Rule set containing modus ponens on unimodal formulas. -/
@[expose] def mpOnlyRules (P : Type*) : Set (InferenceRule (UnimodalFormula P)) :=
  {r | ∃ φ ψ, r = mpRule φ ψ}

lemma mpOnlyRules_def (P : Type*) :
    mpOnlyRules P = {r | ∃ φ ψ, r = mpRule φ ψ} := rfl

@[simp, grind =] lemma mem_mpOnlyRules_iff {r : InferenceRule (UnimodalFormula P)} :
    r ∈ mpOnlyRules P ↔ ∃ φ ψ, r = mpRule φ ψ := Iff.rfl

/-- Rule set containing modus ponens and necessitation on unimodal formulas. -/
@[expose] def mpNecRules (P : Type*) : Set (InferenceRule (UnimodalFormula P)) :=
  {r | (∃ φ ψ, r = mpRule φ ψ) ∨ (∃ φ, r = necRule φ)}

lemma mpNecRules_def (P : Type*) :
    mpNecRules P = {r | (∃ φ ψ, r = mpRule φ ψ) ∨ (∃ φ, r = necRule φ)} := rfl

@[simp, grind =] lemma mem_mpNecRules_iff {r : InferenceRule (UnimodalFormula P)} :
    r ∈ mpNecRules P ↔ (∃ φ ψ, r = mpRule φ ψ) ∨ (∃ φ, r = necRule φ) := Iff.rfl

/-- Provability pre-model associated to a general nonempty Kripke model `(W, R, V)`: at each world
`w`, the axioms are the formulas true at `w` in `(W, R, V)` and the only inference rule is modus
ponens. -/
@[expose] def ofKripkeModel [Nonempty W] (R : W → W → Prop) (V : P → Set W) :
    ProvabilityPreModel W P where
  nonempty := ‹Nonempty W›
  relSet := {p | R p.1 p.2}
  theory w :=
    { axioms := {φ | satisfies R V w φ}
      rules := mpOnlyRules P }
  val := V

@[simp, grind =] lemma ofKripkeModel_rel [Nonempty W] (R : W → W → Prop) (V : P → Set W) :
    (ofKripkeModel R V).rel = R := rfl

@[simp, grind =] lemma ofKripkeModel_val [Nonempty W] (R : W → W → Prop) (V : P → Set W) :
    (ofKripkeModel R V).val = V := rfl

@[simp, grind =] lemma ofKripkeModel_theory_axioms [Nonempty W] (R : W → W → Prop)
    (V : P → Set W) (w : W) :
    ((ofKripkeModel R V).theory w).axioms = {φ | satisfies R V w φ} := rfl

@[simp, grind =] lemma ofKripkeModel_theory_rules [Nonempty W] (R : W → W → Prop)
    (V : P → Set W) (w : W) :
    ((ofKripkeModel R V).theory w).rules = mpOnlyRules P := rfl

/-- At every world `w`, theoremhood in `(ofKripkeModel R V).theory w` coincides with Kripke
satisfaction at `w`. -/
theorem ofKripkeModel_proves_iff [Nonempty W] (R : W → W → Prop) (V : P → Set W) (w : W)
    (φ : UnimodalFormula P) :
    ((ofKripkeModel R V).theory w).Proves φ ↔ satisfies R V w φ := by
  refine PropTheory.proves_iff_mem_axioms_of_closed ?_
  rintro r ⟨ψ, χ, rfl⟩ hprem
  have hψ : satisfies R V w ψ := hprem ψ (by simp)
  have himp : satisfies R V w (ψ.imp χ) := hprem (ψ.imp χ) (by simp)
  exact himp hψ

/-- Satisfaction in `ofKripkeModel R V` coincides with Kripke satisfaction in `(W, R, V)`. -/
theorem ofKripkeModel_satisfies_iff [Nonempty W] (R : W → W → Prop) (V : P → Set W)
    (w : W) (φ : UnimodalFormula P) :
    satisfies R V w φ ↔ (ofKripkeModel R V).Satisfies w φ := by
  induction φ generalizing w with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | box ψ =>
    simp only [satisfies_box, ProvabilityPreModel.satisfies_box, ofKripkeModel_rel,
      ofKripkeModel_proves_iff]

/-- Every Kripke model yields a classical, modally complete provability model via `ofKripkeModel`.
-/
theorem ofKripkeModel_isProvabilityModel [Nonempty W] (R : W → W → Prop) (V : P → Set W) :
    (ofKripkeModel R V).IsProvabilityModel := by
  constructor
  · intro w _
    refine ⟨PropTheory.hasMP_of_mpRule_mem (fun φ ψ ↦ ⟨φ, ψ, rfl⟩), fun φ ht ↦ ?_⟩
    exact (ofKripkeModel_proves_iff R V w φ).mpr (ht.satisfies R V w)
  · intro w φ _ ⟨u, huw, hall⟩
    have hsat : (ofKripkeModel R V).Satisfies w φ := hall w (relPlus_single huw)
    exact (ofKripkeModel_proves_iff R V w φ).mpr ((ofKripkeModel_satisfies_iff R V w φ).mpr hsat)

/-- General Kripke-to-provability translation: every nonempty Kripke model `(W, R, V)` has an
equivalent provability model on the same frame and valuation. -/
theorem lem1_kripke_to_provability [Nonempty W] (R : W → W → Prop) (V : P → Set W) :
    ∃ M : ProvabilityPreModel W P,
      M.rel = R ∧ M.val = V ∧ M.IsProvabilityModel ∧
      ∀ φ w, satisfies R V w φ ↔ M.Satisfies w φ :=
  ⟨ofKripkeModel R V, rfl, rfl, ofKripkeModel_isProvabilityModel R V,
    fun φ w ↦ ofKripkeModel_satisfies_iff R V w φ⟩

/-- Provability pre-model associated to a transitive nonempty Kripke model `(W, R, V)`: at each
world `w`, the axioms are the formulas whose boxdot `φ.boxdot` holds at `w`, and the inference
rules are modus ponens and necessitation. -/
@[expose] def ofTransKripkeModel [Nonempty W] (R : W → W → Prop) (V : P → Set W) :
    ProvabilityPreModel W P where
  nonempty := ‹Nonempty W›
  relSet := {p | R p.1 p.2}
  theory w :=
    { axioms := {φ | satisfies R V w φ.boxdot}
      rules := mpNecRules P }
  val := V

@[simp, grind =] lemma ofTransKripkeModel_rel [Nonempty W] (R : W → W → Prop) (V : P → Set W) :
    (ofTransKripkeModel R V).rel = R := rfl

@[simp, grind =] lemma ofTransKripkeModel_val [Nonempty W] (R : W → W → Prop) (V : P → Set W) :
    (ofTransKripkeModel R V).val = V := rfl

@[simp, grind =] lemma ofTransKripkeModel_theory_axioms [Nonempty W] (R : W → W → Prop)
    (V : P → Set W) (w : W) :
    ((ofTransKripkeModel R V).theory w).axioms = {φ | satisfies R V w φ.boxdot} := rfl

@[simp, grind =] lemma ofTransKripkeModel_theory_rules [Nonempty W] (R : W → W → Prop)
    (V : P → Set W) (w : W) :
    ((ofTransKripkeModel R V).theory w).rules = mpNecRules P := rfl

/-- On a transitive Kripke model, theoremhood in `(ofTransKripkeModel R V).theory w` coincides
with Kripke satisfaction of `φ.boxdot` at `w`. -/
theorem ofTransKripkeModel_proves_iff [Nonempty W] (R : W → W → Prop)
    (hTrans : ∀ x y z : W, R x y → R y z → R x z) (V : P → Set W) (w : W)
    (φ : UnimodalFormula P) :
    ((ofTransKripkeModel R V).theory w).Proves φ ↔ satisfies R V w φ.boxdot := by
  refine PropTheory.proves_iff_mem_axioms_of_closed ?_
  rintro r (⟨ψ, χ, rfl⟩ | ⟨ψ, rfl⟩) hprem
  · have hψ : satisfies R V w ψ.boxdot := hprem ψ (by simp)
    have himp : satisfies R V w (ψ.imp χ).boxdot := hprem (ψ.imp χ) (by simp)
    change satisfies R V w χ.boxdot
    simp only [satisfies_boxdot, satisfies_imp] at hψ himp ⊢
    exact ⟨himp.1 hψ.1, fun u hu ↦ himp.2 u hu (hψ.2 u hu)⟩
  · have hψ : satisfies R V w ψ.boxdot := hprem ψ (by simp)
    change satisfies R V w ψ.box.boxdot
    simp only [satisfies_boxdot, satisfies_box] at hψ ⊢
    exact ⟨hψ.2, fun u hu v hv ↦ hψ.2 v (hTrans w u v hu hv)⟩

/-- On a transitive Kripke model, satisfaction in `ofTransKripkeModel R V` coincides with Kripke
satisfaction in `(W, R, V)`. -/
theorem ofTransKripkeModel_satisfies_iff [Nonempty W] (R : W → W → Prop)
    (hTrans : ∀ x y z : W, R x y → R y z → R x z) (V : P → Set W) (w : W)
    (φ : UnimodalFormula P) :
    satisfies R V w φ ↔ (ofTransKripkeModel R V).Satisfies w φ := by
  induction φ generalizing w with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | box ψ =>
    simp only [satisfies_box, ProvabilityPreModel.satisfies_box, ofTransKripkeModel_rel,
      ofTransKripkeModel_proves_iff R hTrans V, satisfies_boxdot]
    exact ⟨fun h u hu ↦ ⟨h u hu, fun v hv ↦ h v (hTrans w u v hu hv)⟩,
      fun h u hu ↦ (h u hu).1⟩

/-- Every `ofTransKripkeModel R V` has necessitation. -/
theorem ofTransKripkeModel_hasNec [Nonempty W] (R : W → W → Prop) (V : P → Set W) :
    (ofTransKripkeModel R V).HasNec :=
  fun _ _ ↦ PropTheory.hasNec_of_necRule_mem (fun φ ↦ Or.inr ⟨φ, rfl⟩)

/-- On a transitive Kripke model, `ofTransKripkeModel R V` is locally complete. -/
theorem ofTransKripkeModel_isLocallyComplete [Nonempty W] (R : W → W → Prop)
    (hTrans : ∀ x y z : W, R x y → R y z → R x z) (V : P → Set W) :
    (ofTransKripkeModel R V).IsLocallyComplete := by
  intro w φ _ ⟨u, huw, hall⟩
  rw [ofTransKripkeModel_proves_iff R hTrans V w φ, satisfies_boxdot]
  refine ⟨(ofTransKripkeModel_satisfies_iff R hTrans V w φ).mpr (hall w (relPlus_single huw)), ?_⟩
  intro v hwv
  exact (ofTransKripkeModel_satisfies_iff R hTrans V v φ).mpr
    (hall v (relPlus_trans (relPlus_single huw) (relPlus_single hwv)))

/-- On a transitive Kripke model, `ofTransKripkeModel R V` is locally sound. -/
theorem ofTransKripkeModel_isLocallySound [Nonempty W] (R : W → W → Prop)
    (hTrans : ∀ x y z : W, R x y → R y z → R x z) (V : P → Set W) :
    (ofTransKripkeModel R V).IsLocallySound := by
  intro w φ _ hprov
  have hbd : satisfies R V w φ.boxdot := (ofTransKripkeModel_proves_iff R hTrans V w φ).mp hprov
  exact (ofTransKripkeModel_satisfies_iff R hTrans V w φ).mp ((satisfies_boxdot R V w φ).mp hbd).1

/-- On a transitive Kripke model, `ofTransKripkeModel R V` is a provability model. -/
theorem ofTransKripkeModel_isProvabilityModel [Nonempty W] (R : W → W → Prop)
    (hTrans : ∀ x y z : W, R x y → R y z → R x z) (V : P → Set W) :
    (ofTransKripkeModel R V).IsProvabilityModel := by
  refine ⟨?_, (ofTransKripkeModel_isLocallyComplete R hTrans V).isModalComplete⟩
  intro w _
  refine ⟨PropTheory.hasMP_of_mpRule_mem (fun φ ψ ↦ Or.inl ⟨φ, ψ, rfl⟩), fun φ ht ↦ ?_⟩
  rw [ofTransKripkeModel_proves_iff R hTrans V w φ, satisfies_boxdot]
  exact ⟨ht.satisfies R V w, fun u _ ↦ ht.satisfies R V u⟩

/-- On a converse well-founded transitive Kripke model, `ofTransKripkeModel R V` also satisfies
Löb's rule at every accessible world. -/
theorem ofTransKripkeModel_hasLoebRule [Nonempty W] (R : W → W → Prop)
    (hTrans : ∀ x y z : W, R x y → R y z → R x z) (hCwf : IsConverseWellFounded R)
    (V : P → Set W) : (ofTransKripkeModel R V).HasLoebRule := by
  intro w _ φ hprov
  rw [ofTransKripkeModel_proves_iff R hTrans V w] at hprov ⊢
  simp only [satisfies_boxdot, satisfies_imp, satisfies_box] at hprov ⊢
  have hge : ∀ x : W, (x = w ∨ R w x) → satisfies R V x φ := by
    intro x
    refine WellFounded.induction
      (C := fun x ↦ (x = w ∨ R w x) → satisfies R V x φ) hCwf x ?_
    intro x ih hwx
    have hbox : ∀ y, R x y → satisfies R V y φ := fun y hxy ↦
      ih y hxy (Or.inr (hwx.elim (fun h ↦ h ▸ hxy) (fun h ↦ hTrans w x y h hxy)))
    rcases hwx with rfl | hlt
    · exact hprov.1 hbox
    · exact hprov.2 x hlt hbox
  exact ⟨hge w (Or.inl rfl), fun u hu ↦ hge u (Or.inr hu)⟩

/-- Transitive Kripke-to-provability translation: every transitive nonempty Kripke model
`(W, R, V)` has an equivalent provability model on the same frame and valuation enjoying
necessitation, local completeness, and local soundness. -/
theorem lem1_trans_kripke_to_provability [Nonempty W] (R : W → W → Prop)
    (hTrans : ∀ x y z : W, R x y → R y z → R x z) (V : P → Set W) :
    ∃ M : ProvabilityPreModel W P,
      M.rel = R ∧ M.val = V ∧ M.IsProvabilityModel ∧ M.HasNec ∧
      M.IsLocallyComplete ∧ M.IsLocallySound ∧
      ∀ φ w, satisfies R V w φ ↔ M.Satisfies w φ :=
  ⟨ofTransKripkeModel R V, rfl, rfl,
    ofTransKripkeModel_isProvabilityModel R hTrans V,
    ofTransKripkeModel_hasNec R V,
    ofTransKripkeModel_isLocallyComplete R hTrans V,
    ofTransKripkeModel_isLocallySound R hTrans V,
    fun φ w ↦ ofTransKripkeModel_satisfies_iff R hTrans V w φ⟩

end KripkeTranslation

/-! ### Provability models for $\mathbf{K}$ -/

section LogicK

variable {W P : Type*}

private theorem valid_boxIter_of_taut {M : ProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    {φ : UnimodalFormula P} (ht : IsTautology φ) : ∀ n : ℕ, M.Valid (boxIter n φ) := by
  intro n
  induction n with
  | zero => exact fun w ↦ M.satisfies_of_isTautology w ht
  | succ n ih =>
    intro w
    simp only [boxIter_succ, ProvabilityPreModel.satisfies_box]
    intro u hwu
    cases n with
    | zero => exact (hM.1 u ⟨w, hwu⟩).2 φ ht
    | succ m =>
      exact proves_of_valid_of_isPurelyModal hM (isPurelyModal_boxIter_succ m φ) ih ⟨w, hwu⟩

private theorem valid_boxIter_axK {M : ProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (φ ψ : UnimodalFormula P) :
    ∀ n : ℕ, M.Valid (boxIter n ((box (φ.imp ψ)).imp ((box φ).imp (box ψ)))) := by
  intro n
  induction n with
  | zero =>
    intro w himp hφ u hwu
    exact (hM.1 u ⟨w, hwu⟩).1 φ ψ (himp u hwu) (hφ u hwu)
  | succ n ih =>
    intro w
    simp only [boxIter_succ, ProvabilityPreModel.satisfies_box]
    intro u hwu
    have hpm : IsPurelyModal (boxIter n ((box (φ.imp ψ)).imp ((box φ).imp (box ψ)))) := by
      cases n with
      | zero => simp
      | succ m => exact isPurelyModal_boxIter_succ m _
    exact proves_of_valid_of_isPurelyModal hM hpm ih ⟨w, hwu⟩

/-- Local soundness of $\mathbf{K}$ for provability models. -/
theorem soundness_K_local {M : ProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} (h : DerivesK Γ φ)
    {w : W} (hΓ : ∀ ψ ∈ Γ, M.Satisfies w ψ) : M.Satisfies w φ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | taut n ht => exact valid_boxIter_of_taut hM ht n w
  | axK n ψ χ => exact valid_boxIter_axK hM ψ χ n w
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

/-- Soundness of $\mathbf{K}$ for provability models: every theorem of $\mathbf{K}$ is valid in
every provability model. -/
theorem soundness_K {M : ProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    {φ : UnimodalFormula P} (h : DerivesK ∅ φ) : M.Valid φ :=
  fun _ ↦ soundness_K_local hM h (fun _ hmem ↦ hmem.elim)

/-- Completeness of $\mathbf{K}$ for finite provability models. -/
theorem completeness_K {φ : UnimodalFormula P}
    (h : ∀ (W : Type v) [Finite W] (M : ProvabilityPreModel W P),
      M.IsProvabilityModel → M.Valid φ) :
    DerivesK ∅ φ := by
  refine complete_K_finite.{_, v} fun W _ _ R V w ↦ ?_
  have hval : (ofKripkeModel R V).Valid φ :=
    h W (ofKripkeModel R V) (ofKripkeModel_isProvabilityModel R V)
  exact (ofKripkeModel_satisfies_iff R V w φ).mpr (hval w)

end LogicK

/-! ### Provability models for $\mathbf{K4}$ -/

section LogicK4

variable {W P : Type*}

private theorem valid_ax4_of_hasNec {M : ProvabilityPreModel W P} (hNec : M.HasNec)
    (φ : UnimodalFormula P) : M.Valid ((box φ).imp (box (box φ))) := by
  intro w hbox u hwu
  exact hNec u ⟨w, hwu⟩ φ (hbox u hwu)

private theorem valid_ax4_of_trans {M : ProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (hTrans : ∀ x y z : W, M.rel x y → M.rel y z → M.rel x z)
    (φ : UnimodalFormula P) : M.Valid ((box φ).imp (box (box φ))) := by
  intro w hbox u hwu
  refine hM.2 u (box φ) (by simp) ⟨w, hwu, fun v hwv ↦ ?_⟩
  intro z hvz
  have hwz : M.rel w z := (relPlus_iff_of_trans hTrans).mp (relPlus_trans hwv (relPlus_single hvz))
  exact hbox z hwz

/-- Local soundness of $\mathbf{K4}$ for provability models with necessitation. -/
theorem soundness_K4_local_of_hasNec {M : ProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hNec : M.HasNec)
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} (h : DerivesK4 Γ φ)
    {w : W} (hΓ : ∀ ψ ∈ Γ, M.Satisfies w ψ) : M.Satisfies w φ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ofK hK => exact soundness_K hM hK w
  | ax4 ψ => exact valid_ax4_of_hasNec hNec ψ w
  | axBox4 ψ =>
    intro u hwu
    exact proves_of_valid_of_isPurelyModal hM (by simp) (valid_ax4_of_hasNec hNec ψ) ⟨w, hwu⟩
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

/-- Soundness of $\mathbf{K4}$ for provability models with necessitation. -/
theorem soundness_K4_of_hasNec {M : ProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hNec : M.HasNec)
    {φ : UnimodalFormula P} (h : DerivesK4 ∅ φ) : M.Valid φ :=
  fun _ ↦ soundness_K4_local_of_hasNec hM hNec h (fun _ hmem ↦ hmem.elim)

/-- Local soundness of $\mathbf{K4}$ for transitive provability models. -/
theorem soundness_K4_local_of_trans {M : ProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hTrans : ∀ x y z : W, M.rel x y → M.rel y z → M.rel x z)
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} (h : DerivesK4 Γ φ)
    {w : W} (hΓ : ∀ ψ ∈ Γ, M.Satisfies w ψ) : M.Satisfies w φ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ofK hK => exact soundness_K hM hK w
  | ax4 ψ => exact valid_ax4_of_trans hM hTrans ψ w
  | axBox4 ψ =>
    intro u hwu
    exact proves_of_valid_of_isPurelyModal hM (by simp)
      (valid_ax4_of_trans hM hTrans ψ) ⟨w, hwu⟩
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

/-- Soundness of $\mathbf{K4}$ for transitive provability models. -/
theorem soundness_K4_of_trans {M : ProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hTrans : ∀ x y z : W, M.rel x y → M.rel y z → M.rel x z)
    {φ : UnimodalFormula P} (h : DerivesK4 ∅ φ) : M.Valid φ :=
  fun _ ↦ soundness_K4_local_of_trans hM hTrans h (fun _ hmem ↦ hmem.elim)

/-- Completeness of $\mathbf{K4}$ for finite transitive provability models with necessitation. -/
theorem completeness_K4 {φ : UnimodalFormula P}
    (h : ∀ (W : Type v) [Finite W] (M : ProvabilityPreModel W P),
      M.IsProvabilityModel → (∀ x y z, M.rel x y → M.rel y z → M.rel x z) →
      M.HasNec → M.Valid φ) :
    DerivesK4 ∅ φ := by
  refine complete_K4_finite_trans.{_, v} fun W _ _ R hTrans V w ↦ ?_
  have hval : (ofTransKripkeModel R V).Valid φ :=
    h W (ofTransKripkeModel R V)
      (ofTransKripkeModel_isProvabilityModel R hTrans V) hTrans
      (ofTransKripkeModel_hasNec R V)
  exact (ofTransKripkeModel_satisfies_iff R hTrans V w φ).mpr (hval w)

end LogicK4

/-! ### Provability models for $\mathbf{S4}$ -/

section LogicS4

variable {W P : Type*}

private theorem valid_axT {M : ProvabilityPreModel W P}
    (hRefl : ∀ x : W, M.rel x x) (hLS : M.IsLocallySound)
    (φ : UnimodalFormula P) : M.Valid ((box φ).imp φ) := by
  intro w hbox
  exact hLS w φ ⟨w, hRefl w⟩ (hbox w (hRefl w))

/-- Local soundness of $\mathbf{S4}$ for reflexive provability models with necessitation, local
soundness, and local completeness. -/
theorem soundness_S4_local_of_hasNec {M : ProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hRefl : ∀ x : W, M.rel x x)
    (hNec : M.HasNec) (hLS : M.IsLocallySound) (hLC : M.IsLocallyComplete)
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} (h : DerivesS4 Γ φ)
    {w : W} (hΓ : ∀ ψ ∈ Γ, M.Satisfies w ψ) : M.Satisfies w φ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ofK4 hK4 => exact soundness_K4_of_hasNec hM hNec hK4 w
  | axT ψ => exact valid_axT hRefl hLS ψ w
  | axBoxT ψ =>
    intro u hwu
    exact hLC u ((box ψ).imp ψ) ⟨w, hwu⟩ ((valid_axT hRefl hLS ψ).satisfiesPlus ⟨w, hwu⟩)
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

/-- Soundness of $\mathbf{S4}$ for reflexive provability models with necessitation, local
soundness, and local completeness. -/
theorem soundness_S4_of_hasNec {M : ProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hRefl : ∀ x : W, M.rel x x)
    (hNec : M.HasNec) (hLS : M.IsLocallySound) (hLC : M.IsLocallyComplete)
    {φ : UnimodalFormula P} (h : DerivesS4 ∅ φ) : M.Valid φ :=
  fun _ ↦ soundness_S4_local_of_hasNec hM hRefl hNec hLS hLC h (fun _ hmem ↦ hmem.elim)

/-- Local soundness of $\mathbf{S4}$ for transitive reflexive provability models with local
soundness and local completeness. -/
theorem soundness_S4_local_of_trans {M : ProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hTrans : ∀ x y z : W, M.rel x y → M.rel y z → M.rel x z)
    (hRefl : ∀ x : W, M.rel x x) (hLS : M.IsLocallySound) (hLC : M.IsLocallyComplete)
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} (h : DerivesS4 Γ φ)
    {w : W} (hΓ : ∀ ψ ∈ Γ, M.Satisfies w ψ) : M.Satisfies w φ := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ofK4 hK4 => exact soundness_K4_of_trans hM hTrans hK4 w
  | axT ψ => exact valid_axT hRefl hLS ψ w
  | axBoxT ψ =>
    intro u hwu
    exact hLC u ((box ψ).imp ψ) ⟨w, hwu⟩ ((valid_axT hRefl hLS ψ).satisfiesPlus ⟨w, hwu⟩)
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

/-- Soundness of $\mathbf{S4}$ for transitive reflexive provability models with local soundness
and local completeness. -/
theorem soundness_S4_of_trans {M : ProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hTrans : ∀ x y z : W, M.rel x y → M.rel y z → M.rel x z)
    (hRefl : ∀ x : W, M.rel x x) (hLS : M.IsLocallySound) (hLC : M.IsLocallyComplete)
    {φ : UnimodalFormula P} (h : DerivesS4 ∅ φ) : M.Valid φ :=
  fun _ ↦ soundness_S4_local_of_trans hM hTrans hRefl hLS hLC h (fun _ hmem ↦ hmem.elim)

/-- Completeness of $\mathbf{S4}$ for finite transitive reflexive provability models with
necessitation, local soundness, and local completeness. -/
theorem completeness_S4 {φ : UnimodalFormula P}
    (h : ∀ (W : Type v) [Finite W] (M : ProvabilityPreModel W P),
      M.IsProvabilityModel → (∀ x y z, M.rel x y → M.rel y z → M.rel x z) →
      (∀ x, M.rel x x) → M.HasNec → M.IsLocallySound → M.IsLocallyComplete → M.Valid φ) :
    DerivesS4 ∅ φ := by
  refine complete_S4_finite_trans_refl.{_, v} fun W _ _ R hTrans hRefl V w ↦ ?_
  have hval : (ofTransKripkeModel R V).Valid φ :=
    h W (ofTransKripkeModel R V)
      (ofTransKripkeModel_isProvabilityModel R hTrans V) hTrans hRefl
      (ofTransKripkeModel_hasNec R V)
      (ofTransKripkeModel_isLocallySound R hTrans V)
      (ofTransKripkeModel_isLocallyComplete R hTrans V)
  exact (ofTransKripkeModel_satisfies_iff R hTrans V w φ).mpr (hval w)

/-- Converse translation for $\mathbf{S4}$: every transitive provability model with local
soundness and local completeness is equivalent to its underlying Kripke model
`(W, M.rel, M.val)`. -/
theorem lem2_s4_equivalence {M : ProvabilityPreModel W P}
    (hTrans : ∀ x y z : W, M.rel x y → M.rel y z → M.rel x z)
    (hLS : M.IsLocallySound) (hLC : M.IsLocallyComplete) (w : W) (φ : UnimodalFormula P) :
    M.Satisfies w φ ↔ satisfies M.rel M.val w φ := by
  induction φ generalizing w with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | box ψ ih =>
    simp only [ProvabilityPreModel.satisfies_box, satisfies_box]
    constructor
    · intro hbox u hwu
      exact (ih u).mp (hLS u ψ ⟨w, hwu⟩ (hbox u hwu))
    · intro hbox u hwu
      refine hLC u ψ ⟨w, hwu⟩ ⟨w, hwu, fun v hwv ↦ ?_⟩
      exact (ih v).mpr (hbox v ((relPlus_iff_of_trans hTrans).mp hwv))

end LogicS4

/-! ### Provability models for $\mathbf{GL}$ -/

section LogicGL

variable {W P : Type*}

private theorem valid_loeb_of_hasLoeb {M : ProvabilityPreModel W P} (hLoeb : M.HasLoebRule)
    (φ : UnimodalFormula P) : M.Valid ((box ((box φ).imp φ)).imp (box φ)) := by
  intro w hbox u hwu
  exact hLoeb u ⟨w, hwu⟩ φ (hbox u hwu)

private theorem valid_loeb_of_cwf {M : ProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (hNT : M.HasNec ∨ ∀ x y z : W, M.rel x y → M.rel y z → M.rel x z)
    (hCwf : IsConverseWellFounded M.rel) (φ : UnimodalFormula P) :
    M.Valid ((box ((box φ).imp φ)).imp (box φ)) := by
  intro w
  refine WellFounded.induction
    (C := fun w ↦ M.Satisfies w ((box ((box φ).imp φ)).imp (box φ))) hCwf.transGen w ?_
  intro w ih hbox u hwu
  have hloeb_u : (M.theory u).Proves ((box ((box φ).imp φ)).imp (box φ)) :=
    hM.2 u ((box ((box φ).imp φ)).imp (box φ)) (by simp) ⟨w, hwu, fun v hwv ↦ ih v hwv⟩
  have himp_u : (M.theory u).Proves ((box φ).imp φ) := hbox u hwu
  have hbox_imp_u : (M.theory u).Proves (box ((box φ).imp φ)) := by
    rcases hNT with hNec | hTrans
    · exact hNec u ⟨w, hwu⟩ ((box φ).imp φ) himp_u
    · exact hM.2 u (box ((box φ).imp φ)) (by simp)
        ⟨w, hwu, fun v hwv z hvz ↦
          hbox z ((relPlus_iff_of_trans hTrans).mp (relPlus_trans hwv (relPlus_single hvz)))⟩
  have hbox_u : (M.theory u).Proves (box φ) := (hM.1 u ⟨w, hwu⟩).1 _ _ hloeb_u hbox_imp_u
  exact (hM.1 u ⟨w, hwu⟩).1 _ _ himp_u hbox_u

/-- Local soundness of $\mathbf{GL}$ for all four combinations of necessitation/transitivity and
Löb's rule/converse well-foundedness. -/
theorem soundness_GL_local {M : ProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (hNT : M.HasNec ∨ ∀ x y z : W, M.rel x y → M.rel y z → M.rel x z)
    (hLC : M.HasLoebRule ∨ IsConverseWellFounded M.rel)
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} (h : DerivesGL Γ φ)
    {w : W} (hΓ : ∀ ψ ∈ Γ, M.Satisfies w ψ) : M.Satisfies w φ := by
  have hloeb : ∀ ψ, M.Valid ((box ((box ψ).imp ψ)).imp (box ψ)) := fun ψ ↦
    hLC.elim (fun hL ↦ valid_loeb_of_hasLoeb hL ψ) (fun hC ↦ valid_loeb_of_cwf hM hNT hC ψ)
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ofK4 hK4 =>
    rcases hNT with hNec | hTrans
    · exact soundness_K4_of_hasNec hM hNec hK4 w
    · exact soundness_K4_of_trans hM hTrans hK4 w
  | axLoeb ψ => exact hloeb ψ w
  | axBoxLoeb ψ =>
    intro u hwu
    exact proves_of_valid_of_isPurelyModal hM (by simp) (hloeb ψ) ⟨w, hwu⟩
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

/-- Soundness of $\mathbf{GL}$ for provability models satisfying either necessitation or
transitivity, and either Löb's rule or converse well-foundedness (all four combinations). -/
theorem soundness_GL {M : ProvabilityPreModel W P} (hM : M.IsProvabilityModel)
    (hNT : M.HasNec ∨ ∀ x y z : W, M.rel x y → M.rel y z → M.rel x z)
    (hLC : M.HasLoebRule ∨ IsConverseWellFounded M.rel)
    {φ : UnimodalFormula P} (h : DerivesGL ∅ φ) : M.Valid φ :=
  fun _ ↦ soundness_GL_local hM hNT hLC h (fun _ hmem ↦ hmem.elim)

/-- Finite-falsum characterization of $\mathbf{GL}$: `GL ⊢ φ` iff `GL ⊢ □^k ⊥ → φ` for every
`k : ℕ`. -/
theorem finfals_GL {φ : UnimodalFormula P} :
    DerivesGL ∅ φ ↔ ∀ k : ℕ, DerivesGL ∅ ((boxIter k bot).imp φ) :=
  derivesGL_empty_iff_forall_boxIter_bot_imp

/-- Local tabularity of $\mathbf{GL}_n = \mathbf{GL} + \Box^n \bot$: over a finite set of
propositional variables, there is a finite set `X` containing a $\mathbf{GL}_n$-equivalent
representative for every formula. -/
theorem gl_local_tabularity [Finite P] (n : ℕ) :
    ∃ X : Finset (UnimodalFormula P),
      ∀ φ : UnimodalFormula P, ∃ ψ ∈ X, DerivesGL {boxIter n bot} (φ.iff ψ) :=
  exists_finset_equiv_GLn n

/-- Completeness of $\mathbf{GL}$ for finite transitive irreflexive provability models with
necessitation and Löb's rule. -/
theorem completeness_GL {φ : UnimodalFormula P}
    (h : ∀ (W : Type v) [Finite W] (M : ProvabilityPreModel W P),
      M.IsProvabilityModel → (∀ x y z, M.rel x y → M.rel y z → M.rel x z) →
      (∀ x, ¬ M.rel x x) → M.HasNec → M.HasLoebRule → M.Valid φ) :
    DerivesGL ∅ φ := by
  refine complete_GL_finite_trans_irrefl.{_, v} fun W _ _ R hTrans hIrrefl V w ↦ ?_
  have hCwf : IsConverseWellFounded R :=
    IsConverseWellFounded.of_finite_trans_irrefl hTrans hIrrefl
  have hval : (ofTransKripkeModel R V).Valid φ :=
    h W (ofTransKripkeModel R V)
      (ofTransKripkeModel_isProvabilityModel R hTrans V) hTrans hIrrefl
      (ofTransKripkeModel_hasNec R V)
      (ofTransKripkeModel_hasLoebRule R hTrans hCwf V)
  exact (ofTransKripkeModel_satisfies_iff R hTrans V w φ).mpr (hval w)

end LogicGL

/-! ### Strong completeness of $\mathbf{GL}$ via canonical sequence provability models -/

section StrongCompletenessGL

variable {P : Type u}

/-- The set of theorems of $\mathbf{GL}$ over atom type `P`. -/
abbrev GLTheorems (P : Type u) : Set (UnimodalFormula P) :=
  {ψ | DerivesGL ∅ ψ}

/-- Maximal consistent sets containing $\mathbf{GL}$. -/
abbrev GLWorld0 (P : Type u) : Type u :=
  CanonicalWorld (GLTheorems P)

/-- Canonical accessibility relation on `GLWorld0 P`. -/
abbrev glCanonRel (P : Type u) : GLWorld0 P → GLWorld0 P → Prop :=
  canonicalRel (GLTheorems P)

/-- World type `W` of the canonical sequence provability model for $\mathbf{GL}$: nonempty finite
`glCanonRel`-chains in `GLWorld0 P`. -/
@[expose] def GLSeqWorld (P : Type u) : Type u :=
  {σ : List (GLWorld0 P) // σ ≠ [] ∧ σ.IsChain (glCanonRel P)}

/-- Last maximal consistent set `ℓ(σ)` of a nonempty chain `σ : GLSeqWorld P`. -/
@[expose] def GLSeqWorld.last (σ : GLSeqWorld P) : GLWorld0 P :=
  σ.1.getLast σ.2.1

lemma GLSeqWorld.last_def (σ : GLSeqWorld P) : σ.last = σ.1.getLast σ.2.1 := rfl

/-- Singleton sequence `⟨w⟩ : GLSeqWorld P`. -/
@[expose] def GLSeqWorld.singleton (w : GLWorld0 P) : GLSeqWorld P :=
  ⟨[w], List.cons_ne_nil w [], List.isChain_singleton w⟩

@[simp, grind =] lemma GLSeqWorld.singleton_val (w : GLWorld0 P) :
    (GLSeqWorld.singleton w).1 = [w] := rfl

@[simp, grind =] lemma GLSeqWorld.last_singleton (w : GLWorld0 P) :
    (GLSeqWorld.singleton w).last = w := rfl

/-- Appending a `glCanonRel`-successor `u` of `σ.last` to `σ` produces a new `GLSeqWorld P`. -/
@[expose] def GLSeqWorld.snoc (σ : GLSeqWorld P) (u : GLWorld0 P) (hu : glCanonRel P σ.last u) :
    GLSeqWorld P :=
  ⟨σ.1 ++ [u], List.append_ne_nil_of_right_ne_nil σ.1 (List.cons_ne_nil u []),
    List.isChain_append.mpr ⟨σ.2.2, List.isChain_singleton u, fun x hx y hy ↦ by
      have hx' : x = σ.last := by
        rw [List.getLast?_eq_some_getLast σ.2.1] at hx
        exact Option.some.inj hx.symm
      have hy' : y = u := by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        exact hy.symm
      rw [hx', hy']; exact hu⟩⟩

@[simp, grind =] lemma GLSeqWorld.snoc_val (σ : GLSeqWorld P) (u : GLWorld0 P)
    (hu : glCanonRel P σ.last u) : (σ.snoc u hu).1 = σ.1 ++ [u] := rfl

@[simp, grind =] lemma GLSeqWorld.last_snoc (σ : GLSeqWorld P) (u : GLWorld0 P)
    (hu : glCanonRel P σ.last u) : (σ.snoc u hu).last = u := by
  simp [GLSeqWorld.last, GLSeqWorld.snoc]

/-- One-step extension relation `σ ⊏ τ` on `GLSeqWorld P`: `τ = σ ++ [w]` for some `w`. -/
@[expose] def glSeqRel (σ τ : GLSeqWorld P) : Prop :=
  ∃ w : GLWorld0 P, τ.1 = σ.1 ++ [w]

lemma glSeqRel_def (σ τ : GLSeqWorld P) :
    glSeqRel σ τ = ∃ w : GLWorld0 P, τ.1 = σ.1 ++ [w] := rfl

@[simp, grind =] lemma glSeqRel_iff {σ τ : GLSeqWorld P} :
    glSeqRel σ τ ↔ ∃ w : GLWorld0 P, τ.1 = σ.1 ++ [w] := Iff.rfl

theorem glSeqRel_snoc (σ : GLSeqWorld P) (u : GLWorld0 P) (hu : glCanonRel P σ.last u) :
    glSeqRel σ (σ.snoc u hu) :=
  ⟨u, rfl⟩

/-- If `σ ⊏ τ` in `GLSeqWorld P`, then `σ.last ≺ τ.last` in `GLWorld0 P`. -/
theorem glCanonRel_last_of_glSeqRel {σ τ : GLSeqWorld P} (h : glSeqRel σ τ) :
    glCanonRel P σ.last τ.last := by
  rcases h with ⟨w, hτ⟩
  have hchain : (σ.1 ++ [w]).IsChain (glCanonRel P) := hτ ▸ τ.2.2
  have hrel := (List.isChain_append.mp hchain).2.2 σ.last
    (by rw [List.getLast?_eq_some_getLast σ.2.1]; rfl) w (by simp)
  have hlast : τ.last = w := by
    simp [GLSeqWorld.last, hτ]
  rwa [hlast]

/-- Every `glSeqRel`-predecessor of `τ` is uniquely determined (it is `τ.1.dropLast`). -/
theorem glSeqRel_left_unique {σ₁ σ₂ τ : GLSeqWorld P}
    (h₁ : glSeqRel σ₁ τ) (h₂ : glSeqRel σ₂ τ) : σ₁ = σ₂ := by
  rcases h₁ with ⟨w₁, hτ₁⟩
  rcases h₂ with ⟨w₂, hτ₂⟩
  have heq : σ₁.1 ++ [w₁] = σ₂.1 ++ [w₂] := hτ₁.symm.trans hτ₂
  exact Subtype.ext (List.append_inj_left' heq rfl)

/-- Every `glSeqRel`-step `σ ⊏ τ` has `τ = σ.snoc τ.last _`. -/
theorem eq_snoc_of_glSeqRel {σ τ : GLSeqWorld P} (h : glSeqRel σ τ) :
    τ = σ.snoc τ.last (glCanonRel_last_of_glSeqRel h) := by
  rcases h with ⟨w, hτ⟩
  have hlast : τ.last = w := by simp [GLSeqWorld.last, hτ]
  exact Subtype.ext (by simp [GLSeqWorld.snoc, hτ, hlast])

/-- Any `glSeqRel`-predecessor `σ` of `τ` satisfies `σ.1 = τ.1.dropLast`. -/
lemma dropLast_eq_of_glSeqRel {σ τ : GLSeqWorld P} (h : glSeqRel σ τ) :
    τ.1.dropLast = σ.1 := by
  rcases h with ⟨w, hτ⟩
  simp [hτ]

/-- Axiom set `axioms(T' τ)` for an arbitrary `τ : GLSeqWorld P`: when `τ` has a predecessor
`σ ⊏ τ`, this is `{B | ∀ u, σ.last ≺ u → B ∈ u.1}`; otherwise `∅`. -/
@[expose] def canonicalGLAxioms (τ : GLSeqWorld P) : Set (UnimodalFormula P) :=
  {φ | ∃ σ : GLSeqWorld P, glSeqRel σ τ ∧ ∀ u : GLWorld0 P, glCanonRel P σ.last u → φ ∈ u.1}

lemma canonicalGLAxioms_def (τ : GLSeqWorld P) :
    canonicalGLAxioms τ =
      {φ | ∃ σ : GLSeqWorld P, glSeqRel σ τ ∧ ∀ u : GLWorld0 P, glCanonRel P σ.last u → φ ∈ u.1} :=
  rfl

/-- Characterization of `canonicalGLAxioms τ` given an explicit predecessor `σ ⊏ τ`. -/
theorem mem_canonicalGLAxioms_iff_of_rel {σ τ : GLSeqWorld P} (h : glSeqRel σ τ)
    {φ : UnimodalFormula P} :
    φ ∈ canonicalGLAxioms τ ↔ ∀ u : GLWorld0 P, glCanonRel P σ.last u → φ ∈ u.1 := by
  constructor
  · rintro ⟨σ', hσ', hall⟩
    have hEq : σ' = σ := glSeqRel_left_unique hσ' h
    exact hEq ▸ hall
  · intro hall
    exact ⟨σ, h, hall⟩

/-- Since $\mathbf{GL}$ is consistent, `GLWorld0 P` (and hence `GLSeqWorld P`) is nonempty. -/
theorem nonempty_glSeqWorld (P : Type u) : Nonempty (GLSeqWorld P) := by
  have hnot : (bot : UnimodalFormula P) ∉ GLTheorems P := not_derivesGL_bot
  obtain ⟨w, _⟩ := exists_canonicalWorld_not_mem isNormalLogic_derivesGL hnot
  exact ⟨GLSeqWorld.singleton w⟩

/-- Rule-free canonical sequence provability pre-model `𝔓'` for $\mathbf{GL}$. -/
@[expose] def canonicalGLModelEmptyRules (P : Type u) :
    ProvabilityPreModel (GLSeqWorld P) P where
  nonempty := nonempty_glSeqWorld P
  relSet := {p | glSeqRel p.1 p.2}
  theory τ :=
    { axioms := canonicalGLAxioms τ
      rules := ∅ }
  val p := {σ | var p ∈ σ.last.1}

/-- Rule-augmented canonical sequence provability pre-model `𝔓` for $\mathbf{GL}$ with modus ponens,
necessitation, and Löb's rule at every world. -/
@[expose] def canonicalGLModel (P : Type u) : ProvabilityPreModel (GLSeqWorld P) P where
  nonempty := nonempty_glSeqWorld P
  relSet := {p | glSeqRel p.1 p.2}
  theory τ :=
    { axioms := canonicalGLAxioms τ
      rules := standardGLRules P }
  val p := {σ | var p ∈ σ.last.1}

@[simp, grind =] lemma canonicalGLModelEmptyRules_rel (P : Type u) :
    (canonicalGLModelEmptyRules P).rel = glSeqRel := rfl

@[simp, grind =] lemma canonicalGLModel_rel (P : Type u) :
    (canonicalGLModel P).rel = glSeqRel := rfl

/-- Theoremhood in `canonicalGLModelEmptyRules P` coincides with membership in
`canonicalGLAxioms`. -/
theorem canonicalGLModelEmptyRules_proves_iff (τ : GLSeqWorld P) (φ : UnimodalFormula P) :
    ((canonicalGLModelEmptyRules P).theory τ).Proves φ ↔ φ ∈ canonicalGLAxioms τ :=
  PropTheory.proves_iff_of_rules_empty rfl

/-- Truth Lemma for `𝔓'`: `(canonicalGLModelEmptyRules P).Satisfies σ φ` iff `φ ∈ σ.last.1`. -/
theorem canonicalGL_truth_emptyRules (σ : GLSeqWorld P) (φ : UnimodalFormula P) :
    (canonicalGLModelEmptyRules P).Satisfies σ φ ↔ φ ∈ σ.last.1 := by
  induction φ generalizing σ with
  | var p => rfl
  | bot =>
    simp only [ProvabilityPreModel.satisfies_bot, false_iff]
    exact σ.last.2.1.bot_not_mem
  | imp ψ χ ih₁ ih₂ =>
    simp only [ProvabilityPreModel.satisfies_imp, ih₁ σ, ih₂ σ, σ.last.2.1.imp_mem_iff]
  | box ψ =>
    simp only [ProvabilityPreModel.satisfies_box, canonicalGLModelEmptyRules_rel,
      canonicalGLModelEmptyRules_proves_iff]
    constructor
    · intro hsat
      by_contra hnot
      obtain ⟨u, hrel, hu⟩ :=
        canonicalModel_existence isNormalLogic_derivesGL σ.last hnot
      have hmem : ψ ∈ canonicalGLAxioms (σ.snoc u hrel) :=
        hsat (σ.snoc u hrel) (glSeqRel_snoc σ u hrel)
      have hall := (mem_canonicalGLAxioms_iff_of_rel (glSeqRel_snoc σ u hrel)).mp hmem
      exact hu (hall u hrel)
    · intro hbox τ hστ
      rw [mem_canonicalGLAxioms_iff_of_rel hστ]
      intro u hu
      exact hu ψ hbox

/-- At every accessible world `σ`, `canonicalGLAxioms σ` contains all classical tautologies and
is closed under modus ponens. -/
theorem canonicalGLAxioms_mp_and_taut {σ : GLSeqWorld P}
    (hacc : (canonicalGLModelEmptyRules P).Accessible σ) :
    (∀ φ ψ, φ.imp ψ ∈ canonicalGLAxioms σ → φ ∈ canonicalGLAxioms σ → ψ ∈ canonicalGLAxioms σ) ∧
    (∀ φ, IsTautology φ → φ ∈ canonicalGLAxioms σ) := by
  rcases hacc with ⟨τ, hτσ⟩
  constructor
  · intro φ ψ himp hφ
    rw [mem_canonicalGLAxioms_iff_of_rel hτσ] at himp hφ ⊢
    intro u hu
    exact u.2.1.imp_mem_iff.mp (himp u hu) (hφ u hu)
  · intro φ ht
    rw [mem_canonicalGLAxioms_iff_of_rel hτσ]
    intro u _
    exact u.2.2 (.ofK4 (.of_derivesK (.taut 0 ht)))

/-- `canonicalGLModelEmptyRules P` is a provability model (classical and modally complete). -/
theorem canonicalGL_emptyRules_isProvabilityModel (P : Type u) :
    (canonicalGLModelEmptyRules P).IsProvabilityModel := by
  constructor
  · intro σ hacc
    have ⟨hmp, htaut⟩ := canonicalGLAxioms_mp_and_taut hacc
    refine ⟨fun φ ψ himp hφ ↦ ?_, fun φ ht ↦ ?_⟩
    · rw [canonicalGLModelEmptyRules_proves_iff] at himp hφ ⊢
      exact hmp φ ψ himp hφ
    · rw [canonicalGLModelEmptyRules_proves_iff]
      exact htaut φ ht
  · intro σ φ _ ⟨τ, hτσ, hall⟩
    rw [canonicalGLModelEmptyRules_proves_iff, mem_canonicalGLAxioms_iff_of_rel hτσ]
    intro u hu
    have hsat : (canonicalGLModelEmptyRules P).Satisfies (τ.snoc u hu) φ :=
      hall (τ.snoc u hu) (relPlus_single (glSeqRel_snoc τ u hu))
    have hmem := (canonicalGL_truth_emptyRules (τ.snoc u hu) φ).mp hsat
    simpa only [GLSeqWorld.last_snoc] using hmem

/-- At every accessible world `σ`, `canonicalGLAxioms σ` is closed under necessitation. -/
theorem canonicalGLAxioms_nec {σ : GLSeqWorld P}
    (hacc : (canonicalGLModelEmptyRules P).Accessible σ) {φ : UnimodalFormula P}
    (hφ : φ ∈ canonicalGLAxioms σ) : box φ ∈ canonicalGLAxioms σ := by
  rcases hacc with ⟨τ, hτσ⟩
  rw [mem_canonicalGLAxioms_iff_of_rel hτσ] at hφ ⊢
  intro u hu
  have htrans : ∀ x y z : GLWorld0 P, glCanonRel P x y → glCanonRel P y z → glCanonRel P x z :=
    canonicalRel_trans_of_ax4 (fun χ ↦ .ofK4 (.ax4 χ))
  have hsat : (canonicalGLModelEmptyRules P).Satisfies (τ.snoc u hu) (box φ) := by
    intro π hηπ
    rw [canonicalGLModelEmptyRules_proves_iff, mem_canonicalGLAxioms_iff_of_rel hηπ]
    intro v hv
    rw [GLSeqWorld.last_snoc] at hv
    exact hφ v (htrans τ.last u v hu hv)
  have hmem := (canonicalGL_truth_emptyRules (τ.snoc u hu) (box φ)).mp hsat
  simpa only [GLSeqWorld.last_snoc] using hmem

/-- At every accessible world `σ`, `canonicalGLAxioms σ` is closed under Löb's rule. -/
theorem canonicalGLAxioms_loeb {σ : GLSeqWorld P}
    (hacc : (canonicalGLModelEmptyRules P).Accessible σ) {φ : UnimodalFormula P}
    (hφ : (box φ).imp φ ∈ canonicalGLAxioms σ) : φ ∈ canonicalGLAxioms σ := by
  have hbox : box ((box φ).imp φ) ∈ canonicalGLAxioms σ := canonicalGLAxioms_nec hacc hφ
  rcases hacc with ⟨τ, hτσ⟩
  have hloebAx : (box ((box φ).imp φ)).imp (box φ) ∈ canonicalGLAxioms σ := by
    rw [mem_canonicalGLAxioms_iff_of_rel hτσ]
    intro u _
    exact u.2.2 (.axLoeb φ)
  have hmp := (canonicalGLAxioms_mp_and_taut ⟨τ, hτσ⟩).1
  exact hmp (box φ) φ hφ (hmp _ _ hloebAx hbox)

/-- At every accessible world `σ`, theoremhood in `canonicalGLModel P` coincides with membership in
`canonicalGLAxioms σ`. -/
theorem canonicalGLModel_proves_iff_of_accessible {σ : GLSeqWorld P}
    (hacc : (canonicalGLModelEmptyRules P).Accessible σ) (φ : UnimodalFormula P) :
    ((canonicalGLModel P).theory σ).Proves φ ↔ φ ∈ canonicalGLAxioms σ := by
  refine PropTheory.proves_iff_mem_axioms_of_closed ?_
  rintro r (⟨ψ, χ, rfl⟩ | ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩) hprem
  · exact (canonicalGLAxioms_mp_and_taut hacc).1 ψ χ
      (hprem (ψ.imp χ) (by simp)) (hprem ψ (by simp))
  · exact canonicalGLAxioms_nec hacc (hprem ψ (by simp))
  · exact canonicalGLAxioms_loeb hacc (hprem ((box ψ).imp ψ) (by simp))

/-- At every world `σ` with no predecessor, `canonicalGLModel P` also proves no formulas. -/
theorem canonicalGLModel_proves_iff_of_not_accessible {σ : GLSeqWorld P}
    (hnot : ¬ (canonicalGLModelEmptyRules P).Accessible σ) (φ : UnimodalFormula P) :
    ((canonicalGLModel P).theory σ).Proves φ ↔ φ ∈ canonicalGLAxioms σ := by
  have hempty : canonicalGLAxioms σ = ∅ := by
    ext ψ
    simp only [canonicalGLAxioms, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨τ, hτσ, _⟩
    exact hnot ⟨τ, hτσ⟩
  refine PropTheory.proves_iff_mem_axioms_of_closed ?_
  rintro r (⟨ψ, χ, rfl⟩ | ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩) hprem
  · have hmem : ψ ∈ canonicalGLAxioms σ := hprem ψ (by simp)
    rw [hempty] at hmem; exact False.elim hmem
  · have hmem : ψ ∈ canonicalGLAxioms σ := hprem ψ (by simp)
    rw [hempty] at hmem; exact False.elim hmem
  · have hmem : (box ψ).imp ψ ∈ canonicalGLAxioms σ := hprem ((box ψ).imp ψ) (by simp)
    rw [hempty] at hmem; exact False.elim hmem

/-- `canonicalGLModelEmptyRules P` and `canonicalGLModel P` are l-isomorphic. -/
theorem canonicalGL_isLIsomorphic (P : Type u) :
    (canonicalGLModelEmptyRules P).IsLIsomorphic (canonicalGLModel P) := by
  refine ⟨rfl, rfl, fun σ ↦ PropTheory.theoryEquiv_iff_proves_iff.mpr fun φ ↦ ?_⟩
  rw [canonicalGLModelEmptyRules_proves_iff]
  by_cases hacc : (canonicalGLModelEmptyRules P).Accessible σ
  · exact (canonicalGLModel_proves_iff_of_accessible hacc φ).symm
  · exact (canonicalGLModel_proves_iff_of_not_accessible hacc φ).symm

/-- Truth Lemma for the rule-augmented canonical sequence provability model `canonicalGLModel P`.
-/
theorem canonicalGL_truth (σ : GLSeqWorld P) (φ : UnimodalFormula P) :
    (canonicalGLModel P).Satisfies σ φ ↔ φ ∈ σ.last.1 :=
  ((canonicalGL_isLIsomorphic P).satisfies_iff σ φ).symm.trans
    (canonicalGL_truth_emptyRules σ φ)

/-- `canonicalGLModel P` is a provability model. -/
theorem canonicalGL_isProvabilityModel (P : Type u) :
    (canonicalGLModel P).IsProvabilityModel :=
  (canonicalGL_isLIsomorphic P).isProvabilityModel_iff.mp
    (canonicalGL_emptyRules_isProvabilityModel P)

/-- `canonicalGLModel P` satisfies both necessitation and Löb's rule. -/
theorem canonicalGL_hasNec_hasLoeb (P : Type u) :
    (canonicalGLModel P).HasNec ∧ (canonicalGLModel P).HasLoebRule :=
  ⟨fun _ _ ↦ PropTheory.hasNec_of_necRule_mem (fun φ ↦ Or.inr (Or.inl ⟨φ, rfl⟩)),
   fun _ _ ↦ PropTheory.hasLoeb_of_loebRule_mem (fun φ ↦ Or.inr (Or.inr ⟨φ, rfl⟩))⟩

/-- If `Γ ⊬_GL φ`, then the singleton sequence `⟨w⟩` in `canonicalGLModel P` satisfies every
formula of `Γ` while falsifying `φ`. -/
theorem exists_canonicalGL_countermodel {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (hnot : ¬ DerivesGL Γ φ) :
    ∃ σ : GLSeqWorld P,
      (∀ ψ ∈ Γ, (canonicalGLModel P).Satisfies σ ψ) ∧ ¬ (canonicalGLModel P).Satisfies σ φ := by
  have hcons : IsConsistentCL (insert φ.neg (Γ ∪ GLTheorems P)) := by
    intro hbot
    have hcl : DerivesCL (Γ ∪ GLTheorems P) φ := .by_contradiction hbot
    exact hnot (derivesGL_iff_derivesCL_union.mpr hcl)
  obtain ⟨w, hwsub, hw⟩ := exists_isMaximalConsistentCL_superset hcons
  have hGLw : GLTheorems P ⊆ w := fun ψ hψ ↦
    hwsub (Set.mem_insert_of_mem φ.neg (Or.inr hψ))
  let w₀ : GLWorld0 P := ⟨w, hw, hGLw⟩
  refine ⟨GLSeqWorld.singleton w₀, ?_, ?_⟩
  · intro ψ hψ
    rw [canonicalGL_truth, GLSeqWorld.last_singleton]
    exact hwsub (Set.mem_insert_of_mem φ.neg (Or.inl hψ))
  · rw [canonicalGL_truth, GLSeqWorld.last_singleton]
    exact hw.neg_mem_iff.mp (hwsub (Set.mem_insert φ.neg _))

/-- Strong completeness of $\mathbf{GL}$ over provability models on the canonical world type
`GLSeqWorld P` with necessitation and Löb's rule. -/
theorem strong_completeness_GL_canonical {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (h : ∀ (M : ProvabilityPreModel (GLSeqWorld P) P),
      M.IsProvabilityModel → M.HasNec → M.HasLoebRule →
      ∀ w, (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ) :
    DerivesGL Γ φ := by
  by_contra hnot
  obtain ⟨σ, hΓ, hφ⟩ := exists_canonicalGL_countermodel hnot
  have ⟨hNec, hLoeb⟩ := canonicalGL_hasNec_hasLoeb P
  exact hφ (h (canonicalGLModel P) (canonicalGL_isProvabilityModel P) hNec hLoeb σ hΓ)

/-- Strong completeness of $\mathbf{GL}$ for provability models with necessitation and Löb's rule
across all world types in the same universe as `P`. -/
theorem strong_completeness_GL {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (h : ∀ (W : Type u) (M : ProvabilityPreModel W P),
      M.IsProvabilityModel → M.HasNec → M.HasLoebRule →
      ∀ w, (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ) :
    DerivesGL Γ φ :=
  strong_completeness_GL_canonical (fun M hM hNec hLoeb w hΓ ↦
    h (GLSeqWorld P) M hM hNec hLoeb w hΓ)

/-- Soundness and strong completeness equivalence for $\mathbf{GL}$ over provability models with
necessitation and Löb's rule. -/
theorem derivesGL_iff_localConsequence {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} :
    DerivesGL Γ φ ↔
      ∀ (W : Type u),
        LocalConsequence
          {M : ProvabilityPreModel W P |
            M.IsProvabilityModel ∧ M.HasNec ∧ M.HasLoebRule}
          Γ φ := by
  constructor
  · intro h W M ⟨hM, hNec, hLoeb⟩ w hΓ
    exact soundness_GL_local hM (Or.inl hNec) (Or.inl hLoeb) h hΓ
  · intro h
    exact strong_completeness_GL fun W M hM hNec hLoeb w hΓ ↦ h W M ⟨hM, hNec, hLoeb⟩ w hΓ

/-- Non-vacuity of the canonical sequence provability model for $\mathbf{GL}$: `canonicalGLModel P`
is a provability model with necessitation and Löb's rule, l-isomorphic to its empty-rule version,
and contains an accessible transition `σ₀ ⊏ τ` where `□⊥` is falsified at `σ₀` while satisfied at
another world `σ₁`. -/
theorem canonicalGLModel_nonvacuity (P : Type u) :
    let M := canonicalGLModel P
    M.IsProvabilityModel ∧ M.HasNec ∧ M.HasLoebRule ∧
      (canonicalGLModelEmptyRules P).IsLIsomorphic M ∧
      ∃ σ₀ σ₁ τ : GLSeqWorld P,
        M.rel σ₀ τ ∧ ¬ M.Satisfies σ₀ (box bot) ∧ M.Satisfies σ₁ (box bot) := by
  have hnotBoxBot : ¬ DerivesGL (∅ : Set (UnimodalFormula P)) (box bot) := by
    intro hd
    have hfin := fin3ProvabilityModel_nonvacuity (fun _ : P ↦ (∅ : Set (Fin 3)))
    have hsat := soundness_GL hfin.2.2.2.2.1 (Or.inl hfin.2.2.2.2.2.1)
      (Or.inl hfin.2.2.2.2.2.2.1) hd 0
    exact hfin.2.2.2.2.2.2.2.2 hsat
  have hnotNegBoxBot : ¬ DerivesGL (∅ : Set (UnimodalFormula P)) (box bot).neg := by
    intro hd
    have hfin := fin3ProvabilityModel_nonvacuity (fun _ : P ↦ (∅ : Set (Fin 3)))
    have hsat := soundness_GL hfin.2.2.2.2.1 (Or.inl hfin.2.2.2.2.2.1)
      (Or.inl hfin.2.2.2.2.2.2.1) hd 2
    exact hsat hfin.2.2.2.2.2.2.2.1
  obtain ⟨σ₀, _, hσ₀⟩ := exists_canonicalGL_countermodel hnotBoxBot
  obtain ⟨σ₁, _, hσ₁⟩ := exists_canonicalGL_countermodel hnotNegBoxBot
  have hstep : ∃ τ : GLSeqWorld P, (canonicalGLModel P).rel σ₀ τ := by
    by_contra hno
    push Not at hno
    exact hσ₀ fun τ hτ ↦ False.elim (hno τ hτ)
  obtain ⟨τ, hτ⟩ := hstep
  rw [ProvabilityPreModel.satisfies_neg, Classical.not_not] at hσ₁
  have ⟨hNec, hLoeb⟩ := canonicalGL_hasNec_hasLoeb P
  exact ⟨canonicalGL_isProvabilityModel P, hNec, hLoeb, canonicalGL_isLIsomorphic P,
    σ₀, σ₁, τ, hτ, hσ₀, hσ₁⟩

end StrongCompletenessGL

end Papers.arxiv_2510_06696
