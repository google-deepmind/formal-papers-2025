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

public import Papers.arxiv_2510_06696.Interpretability
public import Papers.arxiv_2510_06696.Construction
public import Papers.arxiv_2510_06696.InterpretabilityBases
public import Papers.arxiv_2510_06696.InterpretabilityTabularity

/-!
# Decidability and Finitary Completeness of ILM Provability Models

Formalization of §5.3 (*Decidability of Provability models for $\mathbf{ILM}$*) of *Provability
Models* by Mojtaba Mojtahedi and Borja Sierra Miranda (`arXiv:2510.06696`), building on
`InterpretabilityBases` (`generatedILMModel` construction, soundness, and repaired `⊆`-minimality)
and `InterpretabilityTabularity` (pre-interpolation, computable $\mathbf{ILM}_n$ representatives,
and atom elimination):

- **Theorem `bases-ilm` counterexample**: `emptyFin3ILMPreModel` and
  `bases_ilm_no_minimum_counterexample` witnessing that no global minimum `ILM` provability model
  with necessitation exists for `emptyFin3ILMPreModel`.
- **Computable decidability for bi-finite pre-models (Theorem `bases-ilm`, decidability part)**:
  `valid_boxIter_card_bot_ILM`, `generatedILMModel_proves_iff_forallOutS_collapseM`,
  `decideILMGeneratedProves`, `decideILMGeneratedSatisfies`, `generatedILMFinitaryReps`,
  `decideILMGeneratedProvesAuto`, `decideILMGeneratedSatisfiesAuto`, and
  `exists_deciders_generatedILMModel` (for arbitrary atom types `P`).
- **Completeness for finitary `ILM` provability models (Theorem `completeness-ilm-finitary`)**:
  `IsFinitaryILM`, `completeness_ILM_finitary_of_finite`, `completeness_ILM_finitary` (for
  arbitrary atom types `P`), and the non-vacuity witnesses `fin3ILMFinitary_nonvacuity` and
  `fin3ILMFinitary_auto_nonvacuity`.

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_06696

universe u v

open ModalLogic ModalLogic.InterpretabilityFormula

/-! ### Decidability for bi-finite pre-models and Theorem `bases-ilm` counterexample (§5.3) -/

section DecidabilityILM

variable {W P : Type*}

/-- Paper's decidability characterization for `ILM` (`K-seman.tex:1846-1848`): at an accessible
world `w` with finite theorem list `ax`, `T̄_w ⊢ A ↔ M̄, w ||⊨⁺ (⊞(⋀ ax) → A)*`. -/
theorem generatedILMModel_proves_iff_satisfiesPlus_preInterpolant_boxdot [DecidableEq P]
    {M : ILMProvabilityPreModel W P} (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {w : W} (hw : M.Accessible w) {ax : List (InterpretabilityFormula P)}
    (hax : ∀ φ, (M.theory w).Proves φ ↔ φ ∈ ax) (A : InterpretabilityFormula P) :
    ((generatedILMModel M hTree hCwf).theory w).Proves A ↔
      (generatedILMModel M hTree hCwf).SatisfiesPlus w
        (preInterpolantILM ((conjList ax).boxdot.imp A)) := by
  let Mbar := generatedILMModel M hTree hCwf
  have hPM := generatedILMModel_isProvabilityModel M hTree hCwf
  have hNec := generatedILMModel_hasNec M hTree hCwf
  have hclW := hPM.1 w hw
  have hconj : (Mbar.theory w).Proves (conjList ax) :=
    hclW.proves_of_derivesCL (Γ := {ψ | ψ ∈ ax})
      (derivesCL_conjList_intro_ILM fun _ h ↦ .hyp h)
      (fun ψ hψ ↦ (generatedILMModel_isSubmodel M hTree hCwf).2.2 w ψ ((hax ψ).mpr hψ))
  have hbd : (Mbar.theory w).Proves (conjList ax).boxdot :=
    hclW.proves_of_derivesCL (Γ := {conjList ax, box (conjList ax)})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        rw [boxdot_def, propEval_and, hΓ (conjList ax) (by simp), hΓ (box (conjList ax)) (by simp)]
        rfl)
      (fun _ hm ↦ hm.elim (fun heq ↦ heq ▸ hconj) (fun heq ↦ heq ▸ hNec w hw _ hconj))
  have htopP : Mbar.SatisfiesPlus w top := ILMProvabilityPreModel.Valid.satisfiesPlus
    (fun _ ↦ (ILMProvabilityPreModel.satisfies_top _ _).mpr trivial) hw
  have hproj : ∀ χ : InterpretabilityFormula P,
      DerivesCL ∅ ((χ.and (conjList ax).boxdot).imp χ) := fun χ ↦
    (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
      simp only [propEval_imp, propEval_and]
      cases propEval v r χ <;> cases propEval v r (conjList ax).boxdot <;> rfl
  refine ⟨fun hprov ↦ ?_, fun hplus ↦ hclW.1 _ _
    (hclW.1 _ _ (hclW.2 _ (derivesCL_preInterpolantILM_imp ((conjList ax).boxdot.imp A)))
      (hPM.2 w _ (isPurelyModalILM_preInterpolantILM _) hplus)) hbd⟩
  have hth := generatedILMModel_theory_of_accessible M hTree hCwf hw
  obtain ⟨l, hl, hd⟩ := derivesCL_exists_conjList_ILM
    (derivesCL_of_proves_mpOnlyILM (by rw [hth]) hprov)
  have hstep : ∀ θ ∈ l, ∃ B : InterpretabilityFormula P, IsPurelyModalILM B ∧
      Mbar.SatisfiesPlus w B ∧ DerivesCL ∅ ((B.and (conjList ax).boxdot).imp θ) := fun θ hθl ↦ by
    have hθax := hl θ hθl; rw [hth] at hθax
    rcases hθax with ((hM | ⟨hpm, hplus⟩) | ht) | ⟨χ, ((hM | ⟨hpm, hplus⟩) | ht), rfl⟩
    · refine ⟨top, by simp, htopP, (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ ?_⟩
      have hmem := (derivesCL_and_conjList_mem_ILM ((hax θ).mp hM) (box (conjList ax))).sound v r
        (fun _ hm ↦ hm.elim)
      rw [boxdot_def]; simp only [propEval_imp, propEval_and, propEval_top, Bool.true_and] at hmem ⊢
      exact hmem
    · exact ⟨θ, hpm, hplus, hproj θ⟩
    · exact ⟨top, by simp, htopP, (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
        simp [(isTautology_iff_forall_propEval θ).mp ht v r]⟩
    · refine ⟨(box (conjList ax)).imp (box χ), by simp, ?_,
        (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
          rw [boxdot_def]; simp only [propEval_imp, propEval_and]
          cases propEval v r (box (conjList ax)) <;> cases propEval v r (box χ) <;>
            cases propEval v r (conjList ax) <;> rfl⟩
      rcases hw with ⟨u, huw⟩
      refine ⟨u, huw, fun v _ hbox ↦ ?_⟩
      rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec] at hbox ⊢
      intro z hvz
      exact (hPM.1 z ⟨v, hvz⟩).proves_of_derivesCL (Γ := {conjList ax})
        ((derivesCL_iff_propEval _ _).mpr fun v' r' hΓ ↦ by
          have hc := hΓ (conjList ax) (by simp)
          rw [propEval_conjList_ILM, List.all_eq_true] at hc
          exact hc χ ((hax χ).mp hM))
        (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hbox z hvz)
    · rcases hplus with ⟨u, huw, hall⟩
      refine ⟨box χ, by simp, ⟨u, huw, fun v huv ↦ ?_⟩, hproj (box χ)⟩
      rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec]
      exact fun z hvz ↦ hPM.2 z χ hpm ⟨v, hvz, fun y hvy ↦ hall y (relPlus_trans huv hvy)⟩
    · rcases hw with ⟨u, huw⟩
      refine ⟨box χ, by simp, ⟨u, huw, fun v _ ↦ ?_⟩, hproj (box χ)⟩
      rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec]
      exact fun z hvz ↦ (hPM.1 z ⟨v, hvz⟩).2 χ ht
  obtain ⟨u₀, hu₀w⟩ := hw
  obtain ⟨p, hpw, _⟩ := exists_immediatePred_of_rel hCwf hu₀w
  have hexB : ∃ B : InterpretabilityFormula P, IsPurelyModalILM B ∧
      (∀ v, relPlus M.rel p v → Mbar.Satisfies v B) ∧
      DerivesCL ∅ (B.imp ((conjList ax).boxdot.imp (conjList l))) := by
    clear hd hl
    induction l with
    | nil =>
      exact ⟨top, by simp, fun _ _ ↦ (ILMProvabilityPreModel.satisfies_top _ _).mpr trivial,
        (derivesCL_iff_propEval ∅ _).mpr fun _ _ _ ↦ by simp⟩
    | cons θ l ih =>
      obtain ⟨B₁, hpm₁, hplus₁, hcl₁⟩ := hstep θ (by simp)
      obtain ⟨B₂, hpm₂, hall₂, hcl₂⟩ := ih (fun ψ hψ ↦ hstep ψ (by simp [hψ]))
      rw [ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred (M := Mbar) hCwf] at hplus₁
      rcases hplus₁ with ⟨p', hp'w, hall₁⟩
      obtain rfl : p' = p := immediatePred_unique hTree hp'w hpw
      refine ⟨B₁.and B₂, (isPurelyModalILM_and B₁ B₂).mpr ⟨hpm₁, hpm₂⟩,
        fun v hpv ↦ (ILMProvabilityPreModel.satisfies_and _ _ _ _).mpr ⟨hall₁ v hpv, hall₂ v hpv⟩,
        (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ ?_⟩
      have e₁ := hcl₁.sound v r (fun _ h ↦ h.elim)
      have e₂ := hcl₂.sound v r (fun _ h ↦ h.elim)
      simp only [conjList_cons, propEval_imp, propEval_and] at e₁ e₂ ⊢
      cases h1 : propEval v r B₁ <;> cases h2 : propEval v r B₂ <;>
        cases h3 : propEval v r (conjList ax).boxdot <;> cases h4 : propEval v r θ <;>
        cases h5 : propEval v r (conjList l) <;> simp_all
  obtain ⟨B, hpmB, hallB, hBconj⟩ := hexB
  have hBimp : DerivesCL ∅ (B.imp ((conjList ax).boxdot.imp A)) :=
    (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
      have e₁ := hBconj.sound v r (fun _ h ↦ h.elim)
      have e₂ := hd.sound v r (fun _ h ↦ h.elim)
      simp only [propEval_imp] at e₁ e₂ ⊢
      cases h1 : propEval v r B <;> cases h2 : propEval v r (conjList ax).boxdot <;>
        cases h3 : propEval v r (conjList l) <;> cases h4 : propEval v r A <;> simp_all
  exact ⟨p, hpw.1, fun v hpv ↦ Mbar.satisfies_of_derivesCL v
    (derivesCL_imp_preInterpolantILM hpmB hBimp) (fun _ h ↦ h.elim) (hallB v hpv)⟩

private lemma satisfiesPlus_box_of_satisfiesPlus {M : ILMProvabilityPreModel W P}
    (hPM : M.IsProvabilityModel) (hNec : M.HasNec) (hCwf : IsConverseWellFounded M.rel)
    {w : W} {χ : InterpretabilityFormula P} (hpm : IsPurelyModalILM χ)
    (hplus : M.SatisfiesPlus w χ) : M.SatisfiesPlus w (box χ) := by
  rw [ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred (M := M) hCwf] at hplus ⊢
  rcases hplus with ⟨p', hp'w, hall⟩
  refine ⟨p', hp'w, fun v hpv ↦ ?_⟩
  rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec]
  exact fun z hvz ↦ hPM.2 z χ hpm ⟨v, hvz, fun y hvy ↦ hall y (relPlus_trans hpv hvy)⟩

private lemma proves_collapseM_box_of_isTautology [DecidableEq P]
    {M : ILMProvabilityPreModel W P} (hPM : M.IsProvabilityModel) (hNec : M.HasNec)
    (hCwf : IsConverseWellFounded M.rel) {w : W} (hw : M.Accessible w) (S : Finset P)
    {χ : InterpretabilityFormula P} (ht : IsTautology χ) :
    vars (collapseM S (box χ)) ⊆ S ∧ (M.theory w).Proves (collapseM S (box χ)) := by
  have hcl := hPM.1 w hw
  rw [collapseM_box]
  let η := existsOutS S (collapseM S χ.neg)
  refine ⟨by simpa [vars_rhd] using vars_existsOutS_collapseM_subset S χ.neg, ?_⟩
  have hboxNeg : (M.theory w).Proves η.neg.box :=
    hNec w hw η.neg (hcl.2 _ (isTautology_neg_existsOutS_collapseM_neg S ht))
  have hdne : DerivesILM ∅ (η.iff η.neg.neg) :=
    .taut 0 ((isTautology_iff_forall_propEval _).mpr fun v r ↦ by
      cases propEval v r η <;> simp)
  have hbotIff : DerivesILM ∅ ((bot : InterpretabilityFormula P).iff bot) :=
    .taut 0 ((isTautology_iff_forall_propEval _).mpr fun _ _ ↦ by simp)
  exact isClassicILM_iff_mpr hcl hboxNeg
    (proves_of_derivesILM_of_accessible hPM hNec hCwf hw (derivesILM_rhd_congr_empty hdne hbotIff))

private lemma isPurelyModalILM_satisfies_collapseM_iff [DecidableEq P]
    {M : ILMProvabilityPreModel W P} (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    (S : Finset P) {v : W} {θ : InterpretabilityFormula P} (hpm : IsPurelyModalILM θ)
    (hEqCone : ∀ z, M.rel v z → ∀ ψ : InterpretabilityFormula P,
      ((generatedILMModel M hTree hCwf).theory z).Proves ψ ↔
        ((generatedILMModel M hTree hCwf).theory z).Proves (forallOutS S (collapseM S ψ))) :
    (generatedILMModel M hTree hCwf).Satisfies v θ ↔
      (generatedILMModel M hTree hCwf).Satisfies v (collapseM S θ) := by
  let Mbar := generatedILMModel M hTree hCwf
  have hPM := generatedILMModel_isProvabilityModel M hTree hCwf
  have hNec := generatedILMModel_hasNec M hTree hCwf
  induction θ with
  | var _ => exact False.elim hpm
  | bot => rfl
  | imp α β ih₁ ih₂ => exact imp_congr (ih₁ hpm.1) (ih₂ hpm.2)
  | rhd A B =>
    simp only [collapseM_rhd, ILMProvabilityPreModel.satisfies_rhd, generatedILMModel_rel]
    refine forall₂_congr fun z hvz ↦ ?_
    exact preserves_piSet_iff_existsOutS_collapseM (hPM.1 z ⟨v, hvz⟩)
      (fun χ hχ ↦ proves_of_derivesILM_of_accessible hPM hNec hCwf ⟨v, hvz⟩ hχ)
      (hEqCone z hvz) A B

/-- Atom-elimination theorem for `generatedILMModel`: when all base axioms of `M` have atoms
in `S`, every accessible world `w` proves `ψ` iff it proves `forallOutS S (collapseM S ψ)`. -/
theorem generatedILMModel_proves_iff_forallOutS_collapseM [DecidableEq P]
    {M : ILMProvabilityPreModel W P} (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {S : Finset P} (hS : ∀ w φ, (M.theory w).Proves φ → vars φ ⊆ S) :
    ∀ {w : W}, M.Accessible w → ∀ ψ : InterpretabilityFormula P,
      ((generatedILMModel M hTree hCwf).theory w).Proves ψ ↔
        ((generatedILMModel M hTree hCwf).theory w).Proves (forallOutS S (collapseM S ψ)) := by
  let Mbar := generatedILMModel M hTree hCwf
  have hPM := generatedILMModel_isProvabilityModel M hTree hCwf
  have hNec := generatedILMModel_hasNec M hTree hCwf
  refine fun {w} ↦ WellFounded.induction (cwf_trueDep hTree hCwf)
    (C := fun w ↦ M.Accessible w → ∀ ψ : InterpretabilityFormula P,
      (Mbar.theory w).Proves ψ ↔ (Mbar.theory w).Proves (forallOutS S (collapseM S ψ))) w ?_
  intro w ih hw
  have ⟨u₀, hu₀w⟩ := hw
  obtain ⟨p, hpw, _⟩ := exists_immediatePred_of_rel hCwf hu₀w
  have hclW := hPM.1 w hw
  have hnecW := hNec w hw
  have hth := generatedILMModel_theory_of_accessible M hTree hCwf hw
  have hSatCone : ∀ v : W, relPlus M.rel p v → ∀ θ : InterpretabilityFormula P,
      IsPurelyModalILM θ → (Mbar.Satisfies v θ ↔ Mbar.Satisfies v (collapseM S θ)) :=
    fun v hpv θ hpm ↦ isPurelyModalILM_satisfies_collapseM_iff hTree hCwf S hpm
      fun z hvz ↦ ih z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz) ⟨v, hvz⟩
  have hPlusCone : ∀ θ : InterpretabilityFormula P, IsPurelyModalILM θ →
      (Mbar.SatisfiesPlus w θ ↔ Mbar.SatisfiesPlus w (collapseM S θ)) := fun θ hpm ↦ by
    rw [ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred (M := Mbar) hCwf,
      ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred (M := Mbar) hCwf]
    exact exists_congr fun p' ↦ and_congr_right fun hp'w ↦ by
      obtain rfl : p' = p := immediatePred_unique hTree hp'w hpw
      exact forall₂_congr fun v hpv ↦ hSatCone v hpv θ hpm
  intro ψ
  constructor
  · intro hprov
    obtain ⟨l, hl, hd⟩ := derivesCL_exists_conjList_ILM
      (derivesCL_of_proves_mpOnlyILM (by rw [hth]) hprov)
    have hax_sub : ∀ θ ∈ l,
        IsTautology (collapseM S θ) ∨
          (vars (collapseM S θ) ⊆ S ∧ (Mbar.theory w).Proves (collapseM S θ)) := by
      intro θ hθ
      have hmem := hl θ hθ
      rw [hth] at hmem
      rcases hmem with ((hM | ⟨hpm, hplus⟩) | ht) | ⟨χ, ((hM | ⟨hpm, hplus⟩) | ht), rfl⟩
      · have hsub := (generatedILMModel_isSubmodel M hTree hCwf).2.2 w θ hM
        rw [collapseM_eq_self_of_vars_subset (hS w θ hM)]
        exact Or.inr ⟨hS w θ hM, hsub⟩
      · exact Or.inr ⟨vars_collapseM_subset_of_isPurelyModalILM S hpm,
          hPM.2 w _ ((isPurelyModalILM_collapseM_iff S θ).mpr hpm) ((hPlusCone θ hpm).mp hplus)⟩
      · exact Or.inl (isTautology_collapseM S ht)
      · have hvarsχ : vars (box χ) ⊆ S := by
          rw [box_def, vars_rhd, vars_neg, vars_bot, Finset.union_empty]
          exact hS w χ hM
        rw [collapseM_eq_self_of_vars_subset hvarsχ]
        exact Or.inr ⟨hvarsχ, hnecW χ ((generatedILMModel_isSubmodel M hTree hCwf).2.2 w χ hM)⟩
      · have hpmBox : IsPurelyModalILM (box χ) := by simp
        exact Or.inr ⟨vars_collapseM_subset_of_isPurelyModalILM S hpmBox,
          hPM.2 w _ ((isPurelyModalILM_collapseM_iff S (box χ)).mpr hpmBox)
            ((hPlusCone (box χ) hpmBox).mp
              (satisfiesPlus_box_of_satisfiesPlus hPM hNec hCwf hpm hplus))⟩
      · exact Or.inr (proves_collapseM_box_of_isTautology hPM hNec hCwf hw S ht)
    let lCol := l.map (collapseM S)
    let instDec : ∀ θ', Decidable (vars θ' ⊆ S ∧ (Mbar.theory w).Proves θ') := fun _ ↦
      Classical.propDecidable _
    let lS : List (InterpretabilityFormula P) :=
      lCol.filter fun θ' ↦ decide (vars θ' ⊆ S ∧ (Mbar.theory w).Proves θ')
    have hlS_prov : ∀ θ' ∈ lS, (Mbar.theory w).Proves θ' := fun θ' hθ' ↦
      (of_decide_eq_true (List.mem_filter.mp hθ').2).2
    have hclImp : DerivesCL ∅ ((conjList lS).imp (forallOutS S (collapseM S ψ))) := by
      refine (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ ?_
      rw [propEval_imp_eq_true_iff, propEval_forallOutS]
      intro hlSv v' hv'
      have hl'v' : propEval v' r (conjList (l.map (collapseM S))) = true := by
        rw [propEval_conjList_ILM, List.all_eq_true]
        intro θ' hθ'
        rcases List.mem_map.mp hθ' with ⟨θ, hθl, rfl⟩
        rcases hax_sub θ hθl with htaut | ⟨hvs, hpv⟩
        · exact (isTautology_iff_forall_propEval _).mp htaut v' r
        · have hmemS : collapseM S θ ∈ lS :=
            List.mem_filter.mpr ⟨List.mem_map.mpr ⟨θ, hθl, rfl⟩, decide_eq_true ⟨hvs, hpv⟩⟩
          have heval := List.all_eq_true.mp ((propEval_conjList_ILM v r lS).symm ▸ hlSv) _ hmemS
          rw [← heval]
          exact propEval_eq_of_eq_on_unboxedVarListILM (collapseM S θ)
            (fun q hq ↦ hv' q (hvs (unboxedVarListILM_subset_vars _ q hq))) r
      have hd' := hd.sound v' (fun A B ↦ r (existsOutS S (collapseM S A))
        (existsOutS S (collapseM S B))) (fun _ hm ↦ hm.elim)
      rw [propEval_imp_eq_true_iff, propEval_conjList_ILM, List.all_eq_true] at hd'
      rw [propEval_collapseM]
      refine hd' fun θ hθl ↦ ?_
      have h1 := List.all_eq_true.mp ((propEval_conjList_ILM v' r (l.map (collapseM S))).symm ▸
        hl'v') (collapseM S θ) (List.mem_map.mpr ⟨θ, hθl, rfl⟩)
      rwa [propEval_collapseM] at h1
    have hconjS : (Mbar.theory w).Proves (conjList lS) :=
      hclW.proves_of_derivesCL (Γ := {θ' | θ' ∈ lS}) (derivesCL_conjList_intro_ILM fun _ h ↦ .hyp h)
        hlS_prov
    exact hclW.1 _ _ (hclW.proves_of_derivesCL hclImp (fun _ h ↦ h.elim)) hconjS
  · intro hprov
    have hCol : (Mbar.theory w).Proves (collapseM S ψ) :=
      hclW.1 _ _ (hclW.2 _ (derivesCL_forallOutS_imp S (collapseM S ψ))) hprov
    have hRhd : ∀ A B : InterpretabilityFormula P,
        (Mbar.theory w).Proves ((A.rhd B).iff (collapseM S (A.rhd B))) := fun A B ↦
      hPM.2 w _ (by simp) (by
        rw [ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred (M := Mbar) hCwf]
        exact ⟨p, hpw, fun v hpv ↦
          (ILMProvabilityPreModel.satisfies_iff _ _ _ _).mpr (hSatCone v hpv (A.rhd B) (by simp))⟩)
    have hIff : ∀ χ : InterpretabilityFormula P,
        (Mbar.theory w).Proves ((collapseM S χ).iff χ) := fun χ ↦ by
      induction χ with
      | var _ => exact hclW.proves_of_propEval fun _ _ ↦ by simp [propEval_iff]
      | bot => exact hclW.proves_of_propEval fun _ _ ↦ by simp [propEval_iff]
      | imp _ _ ih₁ ih₂ => exact isClassicILM_iff_imp_congr hclW ih₁ ih₂
      | rhd A B => exact isClassicILM_iff_symm hclW (hRhd A B)
    exact isClassicILM_iff_mp hclW hCol (hIff ψ)

private lemma proves_diamond_iff_existsOutS_collapseM [DecidableEq P]
    {M : ILMProvabilityPreModel W P} (hPM : M.IsProvabilityModel) (hNec : M.HasNec)
    (hCwf : IsConverseWellFounded M.rel) {u : W} (hu : M.Accessible u) (S : Finset P)
    (hEq : ∀ ψ : InterpretabilityFormula P,
      (M.theory u).Proves ψ ↔ (M.theory u).Proves (forallOutS S (collapseM S ψ)))
    (E : InterpretabilityFormula P) :
    (M.theory u).Proves (E.diamond.iff (existsOutS S (collapseM S E)).diamond) := by
  have hcl := hPM.1 u hu
  have hSelf : (M.theory u).Proves (E.diamond.iff (collapseM S E.diamond)) := by
    refine (hEq _).mpr (hcl.2 _ ((isTautology_iff_forall_propEval _).mpr fun v r ↦ ?_))
    rw [propEval_forallOutS]
    intro v' _
    change propEval v' r ((collapseM S E.diamond).iff (collapseM S (collapseM S E.diamond))) = true
    rw [collapseM_idem, propEval_iff]
    cases propEval v' r (collapseM S E.diamond) <;> rfl
  have hCol := proves_of_derivesILM_of_accessible hPM hNec hCwf hu
    (derivesILM_collapseM_diamond_iff S E)
  exact isClassicILM_iff_trans hcl hSelf hCol

/-- Finite reduction of `Π`-conservativity in `generatedILMModel` to any finite set `X` covering
all formulas with variables in `S` (without assuming `[Finite P]`). -/
theorem preserves_piSet_iff_mem_of_vars [Fintype W] [DecidableEq P]
    {M : ILMProvabilityPreModel W P} (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {S : Finset P} (hS : ∀ w φ, (M.theory w).Proves φ → vars φ ⊆ S)
    {X : Set (InterpretabilityFormula P)}
    (hX : ∀ φ : InterpretabilityFormula P, vars φ ⊆ S →
      ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ))
    {u : W} (hu : M.Accessible u) (A B : InterpretabilityFormula P) :
    Preserves (PiSet P) ((generatedILMModel M hTree hCwf).theory u) A B ↔
      ∀ E ∈ X, ((generatedILMModel M hTree hCwf).theory u).Proves (B.imp E.diamond) →
        ((generatedILMModel M hTree hCwf).theory u).Proves (A.imp E.diamond) := by
  let Mbar := generatedILMModel M hTree hCwf
  have hPM := generatedILMModel_isProvabilityModel M hTree hCwf
  have hNec := generatedILMModel_hasNec M hTree hCwf
  have hcl := hPM.1 u hu
  rw [preserves_piSet_iff]
  refine ⟨fun h E _ ↦ h E, fun h E₀ hBE₀ ↦ ?_⟩
  let E₁ := existsOutS S (collapseM S E₀)
  obtain ⟨E', hE'X, hiff⟩ := hX E₁ (vars_existsOutS_collapseM_subset S E₀)
  have hiff_u : (Mbar.theory u).Proves (E₁.iff E') :=
    proves_ILMn_card_of_accessible hPM hNec hCwf hu hiff
  have hSelf := proves_diamond_iff_existsOutS_collapseM hPM hNec hCwf hu S
    (generatedILMModel_proves_iff_forallOutS_collapseM hTree hCwf hS hu) E₀
  have hE₁E' : (Mbar.theory u).Proves (E₁.diamond.iff E'.diamond) :=
    isClassicILM_diamond_iff_of_iff hcl (hNec u hu)
      (fun α β ↦ proves_of_derivesILM_of_accessible hPM hNec hCwf hu (DerivesILM.axK 0 α β)) hiff_u
  have hE₀E' : (Mbar.theory u).Proves (E₀.diamond.iff E'.diamond) :=
    isClassicILM_iff_trans hcl hSelf hE₁E'
  have hIffB := hcl.proves_of_propEval (φ := B.iff B) fun _ _ ↦ by simp [propEval_iff]
  have hIffA := hcl.proves_of_propEval (φ := A.iff A) fun _ _ ↦ by simp [propEval_iff]
  have hAE' := h E' hE'X (isClassicILM_imp_of_iff hcl hBE₀ hIffB hE₀E')
  exact isClassicILM_imp_of_iff hcl hAE' hIffA (isClassicILM_iff_symm hcl hE₀E')

/-- Computable Boolean evaluator for purely modal `L_▷` formulas from a successor-provability
oracle and an $\mathbf{ILM}_{|W|}$-representative list `X`. -/
@[expose] def decidePmSatILM [Fintype W] (R : W → W → Prop) [DecidableRel R]
    (X : List (InterpretabilityFormula P)) (v : W)
    (prov : ∀ z, R v z → InterpretabilityFormula P → Bool) : InterpretabilityFormula P → Bool
  | .var _ | .bot => false
  | .imp φ ψ => !decidePmSatILM R X v prov φ || decidePmSatILM R X v prov ψ
  | .rhd A B => decide (∀ u : W, ∀ hu : R v u,
      X.all fun E ↦ !prov u hu (B.imp E.diamond) || prov u hu (A.imp E.diamond))

private lemma decidePmSatILM_eq_true_iff_of_vars [Fintype W] [DecidableEq P]
    {M : ILMProvabilityPreModel W P} (hTree : IsTreeRel M.rel)
    (hCwf : IsConverseWellFounded M.rel)
    {R : W → W → Prop} [DecidableRel R] (hR : M.rel = R)
    {S : Finset P} (hS : ∀ w φ, (M.theory w).Proves φ → vars φ ⊆ S)
    {X : List (InterpretabilityFormula P)}
    (hX : ∀ φ : InterpretabilityFormula P, vars φ ⊆ S →
      ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ))
    {v : W} {prov : ∀ z, R v z → InterpretabilityFormula P → Bool}
    (hprov : ∀ z (hz : R v z) ψ,
      prov z hz ψ = true ↔ ((generatedILMModel M hTree hCwf).theory z).Proves ψ)
    {φ : InterpretabilityFormula P} (hφ : IsPurelyModalILM φ) :
    decidePmSatILM R X v prov φ = true ↔ (generatedILMModel M hTree hCwf).Satisfies v φ := by
  induction φ with
  | var _ => exact False.elim hφ
  | bot => simp [decidePmSatILM]
  | imp α β ih₁ ih₂ =>
    simp only [decidePmSatILM, Bool.or_eq_true, Bool.not_eq_true',
      ILMProvabilityPreModel.satisfies_imp, ← ih₁ hφ.1, ← ih₂ hφ.2]
    cases decidePmSatILM R X v prov α <;> cases decidePmSatILM R X v prov β <;> simp
  | rhd A B =>
    simp only [decidePmSatILM, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', ILMProvabilityPreModel.satisfies_rhd, generatedILMModel_rel, hR]
    refine forall₂_congr fun u hu ↦ ?_
    rw [preserves_piSet_iff_mem_of_vars hTree hCwf hS
      (X := {ψ | ψ ∈ X}) (fun ψ hψ ↦ hX ψ hψ) ⟨v, hR.symm ▸ hu⟩]
    refine forall₂_congr fun E _ ↦ ?_
    rw [← hprov u hu (B.imp E.diamond), ← hprov u hu (A.imp E.diamond)]
    cases prov u hu (B.imp E.diamond) <;> cases prov u hu (A.imp E.diamond) <;> simp

/-- One recursive step of the computable `ILM` theoremhood decision procedure. -/
@[expose] def decideILMGeneratedProvesStep [Fintype W] [DecidableEq P] (R : W → W → Prop)
    [DecidableRel R] (hCwf : IsConverseWellFounded R) (X : List (InterpretabilityFormula P))
    (ax : W → List (InterpretabilityFormula P)) (w : W)
    (recDec : ∀ z, TrueDep R w z → InterpretabilityFormula P → Bool)
    (φ : InterpretabilityFormula P) : Bool :=
  let _ : DecidableRel (relPlus R) := fun x y ↦ decidableRelPlusOfCwf R hCwf x y
  let _ : DecidableRel (ImmediatePred R) := fun x y ↦
    inferInstanceAs (Decidable (R x y ∧ ¬ ∃ v : W, relPlus R x v ∧ relPlus R v y))
  if _ : ∃ u : W, R u w then
    let target := preInterpolantILM ((conjList (ax w)).boxdot.imp φ)
    decide (∃ p : W, ∃ hpw : ImmediatePred R p w, ∀ v : W, ∀ hpv : relPlus R p v,
      decidePmSatILM R X v
        (fun z hvz ψ ↦ recDec z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz) ψ)
        target = true)
  else decide (φ ∈ ax w)

/-- Computable recursive decision procedure for theoremhood in `generatedILMModel` (Theorem
`bases-ilm`, decidability part, `K-seman.tex:1846-1872`). -/
@[expose] def decideILMGeneratedProves [Fintype W] [DecidableEq P] (R : W → W → Prop)
    [DecidableRel R] (hTree : IsTreeRel R) (hCwf : IsConverseWellFounded R)
    (X : List (InterpretabilityFormula P)) (ax : W → List (InterpretabilityFormula P))
    (w : W) (φ : InterpretabilityFormula P) : Bool :=
  WellFounded.fix (C := fun _ ↦ InterpretabilityFormula P → Bool) (r := fun u v ↦ TrueDep R v u)
    (cwf_trueDep hTree hCwf) (decideILMGeneratedProvesStep R hCwf X ax) w φ

/-- Correctness of `decideILMGeneratedProves` using only `S`-bounded representatives (without
assuming `[Finite P]`). -/
theorem decideILMGeneratedProves_eq_true_iff_of_vars [Fintype W] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {S : Finset P} {X : List (InterpretabilityFormula P)}
    (hX : ∀ φ : InterpretabilityFormula P, vars φ ⊆ S →
      ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ))
    {ax : W → List (InterpretabilityFormula P)}
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w)
    (haxS : ∀ w φ, φ ∈ ax w → vars φ ⊆ S)
    (w : W) (φ : InterpretabilityFormula P) :
    decideILMGeneratedProves M.rel hTree hCwf X ax w φ = true ↔
      ((generatedILMModel M hTree hCwf).theory w).Proves φ := by
  have hS : ∀ z ψ, (M.theory z).Proves ψ → vars ψ ⊆ S := fun z ψ hp ↦ haxS z ψ ((hax z ψ).mp hp)
  refine WellFounded.induction (cwf_trueDep hTree hCwf)
    (C := fun w ↦ ∀ φ, decideILMGeneratedProves M.rel hTree hCwf X ax w φ = true ↔
      ((generatedILMModel M hTree hCwf).theory w).Proves φ) w ?_ φ
  intro w ih φ
  have hfix : decideILMGeneratedProves M.rel hTree hCwf X ax w φ =
      decideILMGeneratedProvesStep M.rel hCwf X ax w
        (fun z _ ψ ↦ decideILMGeneratedProves M.rel hTree hCwf X ax z ψ) φ :=
    congrFun (WellFounded.fix_eq (r := fun u v ↦ TrueDep M.rel v u)
      (cwf_trueDep hTree hCwf) (decideILMGeneratedProvesStep M.rel hCwf X ax) w) φ
  rw [hfix]; unfold decideILMGeneratedProvesStep
  by_cases hw : M.Accessible w
  · have hacc : ∃ u : W, M.rel u w := hw
    simp only [hacc, ↓reduceDIte, decide_eq_true_eq]
    rw [generatedILMModel_proves_iff_satisfiesPlus_preInterpolant_boxdot hTree hCwf hw (hax w) φ,
      ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred
        (M := generatedILMModel M hTree hCwf) hCwf]
    exact exists_congr fun p ↦ ⟨fun ⟨hpw, hall⟩ ↦ ⟨hpw, fun v hpv ↦
      (decidePmSatILM_eq_true_iff_of_vars hTree hCwf rfl hS hX
        (fun z hvz ψ ↦ ih z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz) ψ)
        (isPurelyModalILM_preInterpolantILM _)).mp (hall v hpv)⟩,
      fun ⟨hpw, hall⟩ ↦ ⟨hpw, fun v hpv ↦
      (decidePmSatILM_eq_true_iff_of_vars hTree hCwf rfl hS hX
        (fun z hvz ψ ↦ ih z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz) ψ)
        (isPurelyModalILM_preInterpolantILM _)).mpr (hall v hpv)⟩⟩
  · have hnot : ¬ ∃ u : W, M.rel u w := hw
    simp only [hnot, ↓reduceDIte, decide_eq_true_eq]
    rw [generatedILMModel_theory_of_not_accessible M hTree hCwf hw, hax w φ]

/-- Correctness of `decideILMGeneratedProves` (Theorem `bases-ilm`, decidability part). -/
theorem decideILMGeneratedProves_eq_true_iff [Fintype W] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {X : List (InterpretabilityFormula P)}
    (hX : ∀ φ : InterpretabilityFormula P,
      ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ))
    {ax : W → List (InterpretabilityFormula P)}
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) (w : W) (φ : InterpretabilityFormula P) :
    decideILMGeneratedProves M.rel hTree hCwf X ax w φ = true ↔
      ((generatedILMModel M hTree hCwf).theory w).Proves φ :=
  decideILMGeneratedProves_eq_true_iff_of_vars M hTree hCwf (fun φ _ ↦ hX φ) hax
    (fun _ _ hm ↦ vars_subset_generatedILMFinitarySupport ax hm) w φ

/-- Computable satisfaction decider for `generatedILMModel` (Theorem `bases-ilm`,
`K-seman.tex:1857-1872`). -/
@[expose] def decideILMGeneratedSatisfies [Fintype W] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    (X : List (InterpretabilityFormula P)) (ax : W → List (InterpretabilityFormula P))
    (w : W) : InterpretabilityFormula P → Bool
  | .var p => decide (w ∈ M.val p)
  | .bot => false
  | .imp φ ψ => !decideILMGeneratedSatisfies M hTree hCwf X ax w φ ||
      decideILMGeneratedSatisfies M hTree hCwf X ax w ψ
  | .rhd A B => decide (∀ u : W, M.rel w u →
      X.all fun E ↦ !decideILMGeneratedProves M.rel hTree hCwf X ax u (B.imp E.diamond) ||
        decideILMGeneratedProves M.rel hTree hCwf X ax u (A.imp E.diamond))

/-- Correctness of `decideILMGeneratedSatisfies` using only `S`-bounded representatives (without
assuming `[Finite P]`). -/
theorem decideILMGeneratedSatisfies_eq_true_iff_of_vars [Fintype W] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {S : Finset P} {X : List (InterpretabilityFormula P)}
    (hX : ∀ φ : InterpretabilityFormula P, vars φ ⊆ S →
      ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ))
    {ax : W → List (InterpretabilityFormula P)}
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w)
    (haxS : ∀ w φ, φ ∈ ax w → vars φ ⊆ S)
    (w : W) (φ : InterpretabilityFormula P) :
    decideILMGeneratedSatisfies M hTree hCwf X ax w φ = true ↔
      (generatedILMModel M hTree hCwf).Satisfies w φ := by
  have hS : ∀ z ψ, (M.theory z).Proves ψ → vars ψ ⊆ S := fun z ψ hp ↦ haxS z ψ ((hax z ψ).mp hp)
  induction φ with
  | var _ | bot => simp [decideILMGeneratedSatisfies]
  | imp α β ih₁ ih₂ =>
    simp only [decideILMGeneratedSatisfies, Bool.or_eq_true, Bool.not_eq_true',
      ILMProvabilityPreModel.satisfies_imp, ← ih₁, ← ih₂]
    cases decideILMGeneratedSatisfies M hTree hCwf X ax w α <;>
      cases decideILMGeneratedSatisfies M hTree hCwf X ax w β <;> simp
  | rhd A B =>
    simp only [decideILMGeneratedSatisfies, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', ILMProvabilityPreModel.satisfies_rhd, generatedILMModel_rel]
    refine forall₂_congr fun u hwu ↦ ?_
    rw [preserves_piSet_iff_mem_of_vars hTree hCwf hS
      (X := {ψ | ψ ∈ X}) (fun ψ hψ ↦ hX ψ hψ) ⟨w, hwu⟩]
    refine forall₂_congr fun E _ ↦ ?_
    rw [← decideILMGeneratedProves_eq_true_iff_of_vars M hTree hCwf hX hax haxS u (B.imp E.diamond),
      ← decideILMGeneratedProves_eq_true_iff_of_vars M hTree hCwf hX hax haxS u (A.imp E.diamond)]
    cases decideILMGeneratedProves M.rel hTree hCwf X ax u (B.imp E.diamond) <;>
      cases decideILMGeneratedProves M.rel hTree hCwf X ax u (A.imp E.diamond) <;> simp

/-- Correctness of `decideILMGeneratedSatisfies` (Theorem `bases-ilm`, decidability part). -/
theorem decideILMGeneratedSatisfies_eq_true_iff [Fintype W] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {X : List (InterpretabilityFormula P)}
    (hX : ∀ φ : InterpretabilityFormula P,
      ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ))
    {ax : W → List (InterpretabilityFormula P)}
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) (w : W) (φ : InterpretabilityFormula P) :
    decideILMGeneratedSatisfies M hTree hCwf X ax w φ = true ↔
      (generatedILMModel M hTree hCwf).Satisfies w φ :=
  decideILMGeneratedSatisfies_eq_true_iff_of_vars M hTree hCwf (fun φ _ ↦ hX φ) hax
    (fun _ _ hm ↦ vars_subset_generatedILMFinitarySupport ax hm) w φ

/-- Computable `Decidable` instance for satisfaction in `generatedILMModel`. -/
def decidableILMGeneratedSatisfies [Fintype W] [DecidableEq P] (M : ILMProvabilityPreModel W P)
    [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    (X : List (InterpretabilityFormula P))
    (hX : ∀ φ : InterpretabilityFormula P,
      ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ))
    (ax : W → List (InterpretabilityFormula P))
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) (w : W) (φ : InterpretabilityFormula P) :
    Decidable ((generatedILMModel M hTree hCwf).Satisfies w φ) :=
  decidable_of_iff (decideILMGeneratedSatisfies M hTree hCwf X ax w φ = true)
    (decideILMGeneratedSatisfies_eq_true_iff M hTree hCwf hX hax w φ)

/-- Computable `Finset`-based evaluator for purely modal `L_▷` formulas. -/
@[expose] def decidePmSatILMFinset [Fintype W] (R : W → W → Prop) [DecidableRel R]
    (X : Finset (InterpretabilityFormula P)) (v : W)
    (prov : ∀ z, R v z → InterpretabilityFormula P → Bool) : InterpretabilityFormula P → Bool
  | .var _ | .bot => false
  | .imp φ ψ => !decidePmSatILMFinset R X v prov φ || decidePmSatILMFinset R X v prov ψ
  | .rhd A B => decide (∀ u : W, ∀ hu : R v u, ∀ E ∈ X,
      (!prov u hu (B.imp E.diamond) || prov u hu (A.imp E.diamond)) = true)

private lemma decidePmSatILMFinset_eq_decidePmSatILM [Fintype W]
    (R : W → W → Prop) [DecidableRel R] (X : Finset (InterpretabilityFormula P)) (v : W)
    (prov : ∀ z, R v z → InterpretabilityFormula P → Bool) (φ : InterpretabilityFormula P) :
    decidePmSatILMFinset R X v prov φ = decidePmSatILM R X.toList v prov φ := by
  induction φ with
  | var _ | bot => rfl
  | imp α β ih₁ ih₂ => simp [decidePmSatILMFinset, decidePmSatILM, ih₁, ih₂]
  | rhd A B =>
    simp only [decidePmSatILMFinset, decidePmSatILM, List.all_eq_true, Finset.mem_toList]

/-- One recursive step of the computable `Finset`-based `ILM` theoremhood decider. -/
@[expose] def decideILMGeneratedProvesFinsetStep [Fintype W] [DecidableEq P] (R : W → W → Prop)
    [DecidableRel R] (hCwf : IsConverseWellFounded R) (X : Finset (InterpretabilityFormula P))
    (ax : W → List (InterpretabilityFormula P)) (w : W)
    (recDec : ∀ z, TrueDep R w z → InterpretabilityFormula P → Bool)
    (φ : InterpretabilityFormula P) : Bool :=
  let _ : DecidableRel (relPlus R) := fun x y ↦ decidableRelPlusOfCwf R hCwf x y
  let _ : DecidableRel (ImmediatePred R) := fun x y ↦
    inferInstanceAs (Decidable (R x y ∧ ¬ ∃ v : W, relPlus R x v ∧ relPlus R v y))
  if _ : ∃ u : W, R u w then
    let target := preInterpolantILM ((conjList (ax w)).boxdot.imp φ)
    decide (∃ p : W, ∃ hpw : ImmediatePred R p w, ∀ v : W, ∀ hpv : relPlus R p v,
      decidePmSatILMFinset R X v
        (fun z hvz ψ ↦ recDec z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz) ψ)
        target = true)
  else decide (φ ∈ ax w)

/-- Computable `Finset`-based recursive theoremhood decider for `generatedILMModel`. -/
@[expose] def decideILMGeneratedProvesFinset [Fintype W] [DecidableEq P] (R : W → W → Prop)
    [DecidableRel R] (hTree : IsTreeRel R) (hCwf : IsConverseWellFounded R)
    (X : Finset (InterpretabilityFormula P)) (ax : W → List (InterpretabilityFormula P))
    (w : W) (φ : InterpretabilityFormula P) : Bool :=
  WellFounded.fix (C := fun _ ↦ InterpretabilityFormula P → Bool) (r := fun u v ↦ TrueDep R v u)
    (cwf_trueDep hTree hCwf) (decideILMGeneratedProvesFinsetStep R hCwf X ax) w φ

private lemma decideILMGeneratedProvesFinset_eq_toList [Fintype W] [DecidableEq P]
    (R : W → W → Prop) [DecidableRel R] (hTree : IsTreeRel R) (hCwf : IsConverseWellFounded R)
    (X : Finset (InterpretabilityFormula P)) (ax : W → List (InterpretabilityFormula P))
    (w : W) (φ : InterpretabilityFormula P) :
    decideILMGeneratedProvesFinset R hTree hCwf X ax w φ =
      decideILMGeneratedProves R hTree hCwf X.toList ax w φ := by
  refine WellFounded.induction (cwf_trueDep hTree hCwf)
    (C := fun w ↦ ∀ φ, decideILMGeneratedProvesFinset R hTree hCwf X ax w φ =
      decideILMGeneratedProves R hTree hCwf X.toList ax w φ) w ?_ φ
  intro w ih φ
  have h1 : decideILMGeneratedProvesFinset R hTree hCwf X ax w φ =
      decideILMGeneratedProvesFinsetStep R hCwf X ax w
        (fun z _ ψ ↦ decideILMGeneratedProvesFinset R hTree hCwf X ax z ψ) φ :=
    congrFun (WellFounded.fix_eq (r := fun u v ↦ TrueDep R v u)
      (cwf_trueDep hTree hCwf) (decideILMGeneratedProvesFinsetStep R hCwf X ax) w) φ
  have h2 : decideILMGeneratedProves R hTree hCwf X.toList ax w φ =
      decideILMGeneratedProvesStep R hCwf X.toList ax w
        (fun z _ ψ ↦ decideILMGeneratedProves R hTree hCwf X.toList ax z ψ) φ :=
    congrFun (WellFounded.fix_eq (r := fun u v ↦ TrueDep R v u)
      (cwf_trueDep hTree hCwf) (decideILMGeneratedProvesStep R hCwf X.toList ax) w) φ
  rw [h1, h2]
  unfold decideILMGeneratedProvesFinsetStep decideILMGeneratedProvesStep
  by_cases hacc : ∃ u : W, R u w
  · simp only [hacc, ↓reduceDIte]
    refine decide_eq_decide.mpr (exists_congr fun p ↦ exists_congr fun hpw ↦
      forall_congr' fun v ↦ forall_congr' fun hpv ↦ ?_)
    have hprov : (fun z (hvz : R v z) ψ ↦ decideILMGeneratedProvesFinset R hTree hCwf X ax z ψ) =
        (fun z (hvz : R v z) ψ ↦ decideILMGeneratedProves R hTree hCwf X.toList ax z ψ) := by
      funext z hvz ψ
      exact ih z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz) ψ
    rw [decidePmSatILMFinset_eq_decidePmSatILM, hprov]
  · simp only [hacc, ↓reduceDIte]

/-- Computable `Finset`-based satisfaction decider for `generatedILMModel`. -/
@[expose] def decideILMGeneratedSatisfiesFinset [Fintype W] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    (X : Finset (InterpretabilityFormula P)) (ax : W → List (InterpretabilityFormula P))
    (w : W) : InterpretabilityFormula P → Bool
  | .var p => decide (w ∈ M.val p)
  | .bot => false
  | .imp φ ψ => !decideILMGeneratedSatisfiesFinset M hTree hCwf X ax w φ ||
      decideILMGeneratedSatisfiesFinset M hTree hCwf X ax w ψ
  | .rhd A B => decide (∀ u : W, M.rel w u → ∀ E ∈ X,
      (!decideILMGeneratedProvesFinset M.rel hTree hCwf X ax u (B.imp E.diamond) ||
        decideILMGeneratedProvesFinset M.rel hTree hCwf X ax u (A.imp E.diamond)) = true)

private lemma decideILMGeneratedSatisfiesFinset_eq_toList [Fintype W] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    (X : Finset (InterpretabilityFormula P)) (ax : W → List (InterpretabilityFormula P))
    (w : W) (φ : InterpretabilityFormula P) :
    decideILMGeneratedSatisfiesFinset M hTree hCwf X ax w φ =
      decideILMGeneratedSatisfies M hTree hCwf X.toList ax w φ := by
  induction φ with
  | var _ | bot => rfl
  | imp α β ih₁ ih₂ =>
    simp [decideILMGeneratedSatisfiesFinset, decideILMGeneratedSatisfies, ih₁, ih₂]
  | rhd A B =>
    simp only [decideILMGeneratedSatisfiesFinset, decideILMGeneratedSatisfies, List.all_eq_true,
      Finset.mem_toList, decideILMGeneratedProvesFinset_eq_toList]

/-- Self-contained computable decision procedure for theoremhood in `generatedILMModel` over an
arbitrary atom type `P`, computing `generatedILMFinitaryReps ax` directly from `(W, ax)`. -/
@[expose] def decideILMGeneratedProvesAuto [Fintype W] [DecidableEq P]
    (R : W → W → Prop) [DecidableRel R] (hTree : IsTreeRel R) (hCwf : IsConverseWellFounded R)
    (ax : W → List (InterpretabilityFormula P)) (w : W) (φ : InterpretabilityFormula P) : Bool :=
  decideILMGeneratedProvesFinset R hTree hCwf (generatedILMFinitaryReps ax) ax w φ

/-- Correctness of `decideILMGeneratedProvesAuto` (Theorem `bases-ilm`, arbitrary `P`). -/
theorem decideILMGeneratedProvesAuto_eq_true_iff [Fintype W] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {ax : W → List (InterpretabilityFormula P)}
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) (w : W) (φ : InterpretabilityFormula P) :
    decideILMGeneratedProvesAuto M.rel hTree hCwf ax w φ = true ↔
      ((generatedILMModel M hTree hCwf).theory w).Proves φ := by
  rw [decideILMGeneratedProvesAuto, decideILMGeneratedProvesFinset_eq_toList]
  exact decideILMGeneratedProves_eq_true_iff_of_vars M hTree hCwf
    (S := generatedILMFinitarySupport ax)
    (fun ψ hψ ↦ by
      obtain ⟨χ, hχ, hiff⟩ := exists_mem_ilmnRepsFinset_equiv _ (Fintype.card W) hψ
      exact ⟨χ, Finset.mem_toList.mpr hχ, hiff⟩)
    hax (fun _ _ hm ↦ vars_subset_generatedILMFinitarySupport ax hm) w φ

/-- Computable `Decidable` instance for theoremhood in `generatedILMModel` (arbitrary `P`). -/
def decidableILMGeneratedProvesAuto [Fintype W] [DecidableEq P] (M : ILMProvabilityPreModel W P)
    [DecidableRel M.rel] (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    (ax : W → List (InterpretabilityFormula P))
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) (w : W) (φ : InterpretabilityFormula P) :
    Decidable (((generatedILMModel M hTree hCwf).theory w).Proves φ) :=
  decidable_of_iff (decideILMGeneratedProvesAuto M.rel hTree hCwf ax w φ = true)
    (decideILMGeneratedProvesAuto_eq_true_iff M hTree hCwf hax w φ)

/-- Self-contained computable satisfaction decider for `generatedILMModel` over an arbitrary atom
type `P`, computing `generatedILMFinitaryReps ax` directly from `(W, ax)`. -/
@[expose] def decideILMGeneratedSatisfiesAuto [Fintype W] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    (ax : W → List (InterpretabilityFormula P)) (w : W) (φ : InterpretabilityFormula P) : Bool :=
  decideILMGeneratedSatisfiesFinset M hTree hCwf (generatedILMFinitaryReps ax) ax w φ

/-- Correctness of `decideILMGeneratedSatisfiesAuto` (Theorem `bases-ilm`, arbitrary `P`). -/
theorem decideILMGeneratedSatisfiesAuto_eq_true_iff [Fintype W] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {ax : W → List (InterpretabilityFormula P)}
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) (w : W) (φ : InterpretabilityFormula P) :
    decideILMGeneratedSatisfiesAuto M hTree hCwf ax w φ = true ↔
      (generatedILMModel M hTree hCwf).Satisfies w φ := by
  rw [decideILMGeneratedSatisfiesAuto, decideILMGeneratedSatisfiesFinset_eq_toList]
  exact decideILMGeneratedSatisfies_eq_true_iff_of_vars M hTree hCwf
    (S := generatedILMFinitarySupport ax)
    (fun ψ hψ ↦ by
      obtain ⟨χ, hχ, hiff⟩ := exists_mem_ilmnRepsFinset_equiv _ (Fintype.card W) hψ
      exact ⟨χ, Finset.mem_toList.mpr hχ, hiff⟩)
    hax (fun _ _ hm ↦ vars_subset_generatedILMFinitarySupport ax hm) w φ

/-- Computable `Decidable` instance for satisfaction in `generatedILMModel` (arbitrary `P`). -/
def decidableILMGeneratedSatisfiesAuto [Fintype W] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    (ax : W → List (InterpretabilityFormula P))
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) (w : W) (φ : InterpretabilityFormula P) :
    Decidable ((generatedILMModel M hTree hCwf).Satisfies w φ) :=
  decidable_of_iff (decideILMGeneratedSatisfiesAuto M hTree hCwf ax w φ = true)
    (decideILMGeneratedSatisfiesAuto_eq_true_iff M hTree hCwf hax w φ)

/-- Decidability part of Theorem `bases-ilm` (`K-seman.tex:1829-1872`) for an arbitrary atom
type `P`: computes the finite $\mathbf{ILM}_{|W|}$-representative list `X` over the finite
variable support of `ax` via `generatedILMFinitaryReps`, showing `decideILMGeneratedProves` and
`decideILMGeneratedSatisfies` are sound and complete Boolean decision procedures for
`generatedILMModel`. -/
theorem exists_deciders_generatedILMModel [Fintype W] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {ax : W → List (InterpretabilityFormula P)}
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) :
    ∃ X : List (InterpretabilityFormula P),
      (∀ w φ, decideILMGeneratedProves M.rel hTree hCwf X ax w φ = true ↔
        ((generatedILMModel M hTree hCwf).theory w).Proves φ) ∧
      (∀ w φ, decideILMGeneratedSatisfies M hTree hCwf X ax w φ = true ↔
        (generatedILMModel M hTree hCwf).Satisfies w φ) := by
  let S := generatedILMFinitarySupport ax
  let X := (generatedILMFinitaryReps ax).toList
  have hXlist : ∀ φ : InterpretabilityFormula P, vars φ ⊆ S →
      ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ) := fun φ hφ ↦ by
    obtain ⟨ψ, hψ, hiff⟩ := exists_mem_ilmnRepsFinset_equiv S (Fintype.card W) hφ
    exact ⟨ψ, Finset.mem_toList.mpr hψ, hiff⟩
  have haxS : ∀ w φ, φ ∈ ax w → vars φ ⊆ S := fun w φ hmem ↦
    vars_subset_generatedILMFinitarySupport ax hmem
  exact ⟨X,
    fun w φ ↦ decideILMGeneratedProves_eq_true_iff_of_vars M hTree hCwf hXlist hax haxS w φ,
    fun w φ ↦ decideILMGeneratedSatisfies_eq_true_iff_of_vars M hTree hCwf hXlist hax haxS w φ⟩

/-- Bi-finite cwf tree `ILM` pre-model on `(Fin 3, <)` with empty theories and `V(()) = {2}`,
witnessing the obstruction to global minimum existence in Theorem `bases-ilm`. -/
@[expose] def emptyFin3ILMPreModel : ILMProvabilityPreModel (Fin 3) Unit where
  nonempty := ⟨0⟩
  relSet := {p | p.1 < p.2}
  theory _ := { axioms := ∅, rules := ∅ }
  val _ := {2}

private def fin3VeltmanModel : ValuedVeltmanFrame (Fin 3) Unit where
  rel := (· < ·)
  srel w u v := w < u ∧ w < v ∧ (u = v ∨ u < v)
  wf_inv :=
    IsConverseWellFounded.of_finite_trans_irrefl (fun _ _ _ ↦ lt_trans) (fun _ ↦ lt_irrefl _)
  srel_mem_left h := h.1
  srel_mem_right h := h.2.1
  srel_refl h := ⟨h, h, Or.inl rfl⟩
  srel_trans h₁ h₂ := ⟨h₁.1, h₂.2.1, h₁.2.2.elim (fun heq ↦ heq ▸ h₂.2.2)
    (fun hlt ↦ h₂.2.2.elim (fun heq ↦ Or.inr (heq ▸ hlt)) (fun hlt2 ↦ Or.inr (lt_trans hlt hlt2)))⟩
  rel_trans_srel h₁ h₂ := ⟨h₁, lt_trans h₁ h₂, Or.inr h₂⟩
  srel_rel_trans h₁ h₂ := h₁.2.2.elim (fun heq ↦ heq ▸ h₂) (fun hlt ↦ lt_trans hlt h₂)
  nonempty := ⟨0⟩
  val _ := {2}

private def fin3VeltmanProvModel : ILMProvabilityPreModel (Fin 3) Unit where
  nonempty := ⟨0⟩
  relSet := {p | p.1 < p.2}
  theory w := { axioms := {φ | fin3VeltmanModel.Satisfies w φ.boxdot}, rules := ∅ }
  val _ := {2}

private lemma fin3VeltmanProvModel_proves_iff (w : Fin 3) (φ : InterpretabilityFormula Unit) :
    (fin3VeltmanProvModel.theory w).Proves φ ↔ fin3VeltmanModel.Satisfies w φ.boxdot :=
  PropTheory.proves_iff_of_rules_empty rfl

private lemma fin3VeltmanProvModel_satisfies_iff (w : Fin 3) (φ : InterpretabilityFormula Unit) :
    fin3VeltmanProvModel.Satisfies w φ ↔ fin3VeltmanModel.Satisfies w φ := by
  induction φ generalizing w with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ w) (ih₂ w)
  | rhd A B _ _ =>
    rw [ILMProvabilityPreModel.satisfies_rhd, ValuedVeltmanFrame.satisfies_rhd]
    constructor
    · intro h u hwu hAu
      have hpres := (preserves_piSet_iff.mp (h u hwu)) bot
      by_contra hno
      push Not at hno
      have hB : (fin3VeltmanProvModel.theory u).Proves (B.imp bot.diamond) := by
        rw [fin3VeltmanProvModel_proves_iff, ValuedVeltmanFrame.satisfies_boxdot]
        refine ⟨fun hBu ↦ False.elim (hno u ⟨hwu, hwu, Or.inl rfl⟩ hBu), fun z huz hBz ↦
          False.elim (hno z ⟨hwu, lt_trans hwu huz, Or.inr huz⟩ hBz)⟩
      have hA := (fin3VeltmanProvModel_proves_iff u _).mp (hpres hB)
      rw [ValuedVeltmanFrame.satisfies_boxdot] at hA
      have hbot := hA.1 hAu
      rw [ValuedVeltmanFrame.satisfies_diamond] at hbot
      rcases hbot with ⟨_, _, hf⟩
      exact hf
    · intro h u hwu _ ⟨E, hEq⟩ hBE
      subst hEq
      rw [fin3VeltmanProvModel_proves_iff, ValuedVeltmanFrame.satisfies_boxdot] at hBE ⊢
      have hpoint : ∀ z : Fin 3, (z = u ∨ u < z) →
          fin3VeltmanModel.Satisfies z (A.imp E.diamond) := by
        intro z hz hAz
        by_contra hnotE
        have hboxNegE : fin3VeltmanModel.Satisfies z (box E.neg) := by
          simpa [diamond_def] using hnotE
        have hMont := sound_ILM_veltman fin3VeltmanModel (DerivesILM.axM A B E.neg) w
          ((ValuedVeltmanFrame.satisfies_rhd _ _ _ _).mpr h)
        have hwz : fin3VeltmanModel.rel w z := hz.elim (fun heq ↦ heq ▸ hwu) (lt_trans hwu)
        rcases hMont z hwz ((ValuedVeltmanFrame.satisfies_and _ _ _ _).mpr ⟨hboxNegE, hAz⟩) with
          ⟨y, hzy, hConc⟩
        rw [ValuedVeltmanFrame.satisfies_and] at hConc
        have huy : y = u ∨ u < y := by
          rcases hz with rfl | hlt
          · exact hzy.2.2.elim (fun heq ↦ Or.inl heq.symm) Or.inr
          · rcases hzy.2.2 with rfl | hlt2
            · exact Or.inr hlt
            · exact Or.inr (lt_trans hlt hlt2)
        have hDiam : fin3VeltmanModel.Satisfies y E.diamond :=
          huy.elim (fun heq ↦ heq ▸ hBE.1 (heq ▸ hConc.2)) (fun hlt ↦ hBE.2 y hlt hConc.2)
        rw [ValuedVeltmanFrame.satisfies_diamond] at hDiam
        rcases hDiam with ⟨y', hyy', hEy'⟩
        exact (ValuedVeltmanFrame.satisfies_box _ _ _).mp hConc.1 y' hyy' hEy'
      exact ⟨hpoint u (Or.inl rfl), fun z huz ↦ hpoint z (Or.inr huz)⟩

private lemma fin3VeltmanProvModel_isProvabilityModel :
    fin3VeltmanProvModel.IsProvabilityModel := by
  refine ⟨fun w _ ↦ ⟨fun φ ψ himp hφ ↦ ?_, fun φ ht ↦ ?_⟩, fun w φ _ hplus ↦ ?_⟩
  · rw [fin3VeltmanProvModel_proves_iff, ValuedVeltmanFrame.satisfies_boxdot] at himp hφ ⊢
    exact ⟨himp.1 hφ.1, fun z hwz ↦ himp.2 z hwz (hφ.2 z hwz)⟩
  · rw [fin3VeltmanProvModel_proves_iff, ValuedVeltmanFrame.satisfies_boxdot]
    exact ⟨sound_ILM_veltman fin3VeltmanModel ht.toILM w,
      fun z _ ↦ sound_ILM_veltman fin3VeltmanModel ht.toILM z⟩
  · rcases hplus with ⟨u, huw, hall⟩
    rw [fin3VeltmanProvModel_proves_iff, ValuedVeltmanFrame.satisfies_boxdot]
    refine ⟨(fin3VeltmanProvModel_satisfies_iff w φ).mp (hall w (relPlus_single huw)),
      fun z hwz ↦ (fin3VeltmanProvModel_satisfies_iff z φ).mp
        (hall z (relPlus_trans (relPlus_single huw) (relPlus_single hwz)))⟩

private lemma fin3VeltmanProvModel_hasNec : fin3VeltmanProvModel.HasNec := fun w _ φ hφ ↦ by
  rw [fin3VeltmanProvModel_proves_iff, ValuedVeltmanFrame.satisfies_boxdot] at hφ ⊢
  refine ⟨(ValuedVeltmanFrame.satisfies_box _ _ _).mpr hφ.2, fun z hwz ↦
    (ValuedVeltmanFrame.satisfies_box _ _ _).mpr fun y hzy ↦ hφ.2 y (lt_trans hwz hzy)⟩

private lemma not_proves_var_emptyFin3ILM_top :
    have hTree := fin3ProvabilityModel_isTreeRel emptyFin3ILMPreModel.val
    have hCwf := fin3ProvabilityModel_isConverseWellFounded emptyFin3ILMPreModel.val
    ¬ ((generatedILMModel emptyFin3ILMPreModel hTree hCwf).theory 2).Proves (var ()) := by
  intro hTree hCwf hprov
  have hth := generatedILMModel_theory_of_accessible emptyFin3ILMPreModel hTree hCwf
    ⟨1, show (1 : Fin 3) < 2 by decide⟩
  have hev := (derivesCL_of_proves_mpOnlyILM (by rw [hth]) hprov).sound
    (fun _ ↦ false) (fun _ _ ↦ true) fun ψ hψ ↦ by
      rw [hth] at hψ
      rcases hψ with ((hM | ⟨hpm, hplus⟩) | ht) | ⟨_, _, rfl⟩
      · exact False.elim ((PropTheory.proves_iff_of_rules_empty rfl).mp hM)
      · have heq : ∀ θ : InterpretabilityFormula Unit, IsPurelyModalILM θ →
            ((generatedILMModel emptyFin3ILMPreModel hTree hCwf).Satisfies 2 θ ↔
              propEval (fun _ ↦ false) (fun _ _ ↦ true) θ = true) := fun θ hθ ↦ by
          induction θ with
          | var _ => exact False.elim hθ
          | bot => simp
          | imp α β ih₁ ih₂ =>
            simp only [ILMProvabilityPreModel.satisfies_imp, propEval_imp, Bool.or_eq_true,
              Bool.not_eq_true', ih₁ hθ.1, ih₂ hθ.2]
            cases propEval (fun _ ↦ false) (fun _ _ ↦ true) α <;>
              cases propEval (fun _ ↦ false) (fun _ _ ↦ true) β <;> simp
          | rhd _ _ =>
            simp only [ILMProvabilityPreModel.satisfies_rhd, propEval_rhd, iff_true]
            intro u hu; change (2 : Fin 3) < u at hu; omega
        exact (heq ψ hpm).mp hplus.satisfies
      · exact (isTautology_iff_forall_propEval ψ).mp ht _ _
      · rw [box_def]; rfl
  simp at hev

/-- Stronger obstruction to Theorem `bases-ilm` (`K-seman.tex:1835-1837`): for
`emptyFin3ILMPreModel`, no global minimum `ILM` provability model with necessitation extending
it exists. -/
theorem bases_ilm_no_minimum_counterexample :
    ¬ ∃ Mstar : ILMProvabilityPreModel (Fin 3) Unit,
        Mstar.IsProvabilityModel ∧ Mstar.HasNec ∧ emptyFin3ILMPreModel.IsSubmodel Mstar ∧
        ∀ M' : ILMProvabilityPreModel (Fin 3) Unit,
          M'.IsProvabilityModel → M'.HasNec → emptyFin3ILMPreModel.IsSubmodel M' →
          ∀ w, emptyFin3ILMPreModel.Accessible w → (Mstar.theory w).TheorySub (M'.theory w) := by
  rintro ⟨Mstar, hPM, hNec, hMsub, hMin⟩
  have hTree := fin3ProvabilityModel_isTreeRel emptyFin3ILMPreModel.val
  have hCwf := fin3ProvabilityModel_isConverseWellFounded emptyFin3ILMPreModel.val
  have hnot2 : ¬ (Mstar.theory 2).Proves (var ()) := fun h ↦ not_proves_var_emptyFin3ILM_top
    (hMin _ (generatedILMModel_isProvabilityModel emptyFin3ILMPreModel hTree hCwf)
      (generatedILMModel_hasNec emptyFin3ILMPreModel hTree hCwf)
      (generatedILMModel_isSubmodel emptyFin3ILMPreModel hTree hCwf)
      2 ⟨1, show (1 : Fin 3) < 2 by decide⟩ (var ()) h)
  have hprov1 : (Mstar.theory 1).Proves ((box (var ())).imp (box bot)) := by
    refine hPM.2 1 _ (by simp) ⟨0, hMsub.1 ▸ show (0 : Fin 3) < 1 by decide, fun v hv ↦ ?_⟩
    have hv0 : relPlus emptyFin3ILMPreModel.rel 0 v := hMsub.1.symm ▸ hv
    have hlt : (0 : Fin 3) < v :=
      (relPlus_iff_of_trans (R := emptyFin3ILMPreModel.rel) (fun _ _ _ h₁ h₂ ↦ by
        change (_ : Fin 3) < _ at h₁ h₂; change (_ : Fin 3) < _; exact lt_trans h₁ h₂)).mp hv0
    rcases (show v = 1 ∨ v = 2 by omega) with rfl | rfl
    · rw [ILMProvabilityPreModel.satisfies_imp,
        ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec]
      intro hbox
      exact False.elim (hnot2 (hbox 2 (hMsub.1 ▸ show (1 : Fin 3) < 2 by decide)))
    · rw [ILMProvabilityPreModel.satisfies_imp,
        ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec]
      intro _ u hu; rw [← hMsub.1] at hu; change (2 : Fin 3) < u at hu; omega
  have hVprov := hMin fin3VeltmanProvModel fin3VeltmanProvModel_isProvabilityModel
    fin3VeltmanProvModel_hasNec
    ⟨rfl, rfl, fun _ _ h ↦ False.elim ((PropTheory.proves_iff_of_rules_empty rfl).mp h)⟩
    1 ⟨0, show (0 : Fin 3) < 1 by decide⟩ _ hprov1
  rw [fin3VeltmanProvModel_proves_iff, ValuedVeltmanFrame.satisfies_boxdot] at hVprov
  have hsat1 := hVprov.1
  rw [ValuedVeltmanFrame.satisfies_imp, ValuedVeltmanFrame.satisfies_box,
    ValuedVeltmanFrame.satisfies_box] at hsat1
  exact hsat1 (fun u hu ↦ by
    obtain rfl : u = 2 := by change (1 : Fin 3) < u at hu; omega
    simp [fin3VeltmanModel]) 2 (show (1 : Fin 3) < 2 by decide)

end DecidabilityILM

/-! ### Finitary `ILM` provability models and completeness of $\mathbf{ILM}$ (§5.3) -/

section FinitaryCompletenessILM

variable {W P : Type*}

/-- Definition `finitary` for `L_▷` (`K-seman.tex:1896-1899`): generated by a bi-finite cwf tree
`ILM` pre-model. -/
@[expose] def IsFinitaryILM (M : ILMProvabilityPreModel W P) : Prop :=
  ∃ (M₀ : ILMProvabilityPreModel W P) (hTree : IsTreeRel M₀.rel)
    (hCwf : IsConverseWellFounded M₀.rel),
    M₀.IsBiFinite ∧ (generatedILMModel M₀ hTree hCwf).IsLIsomorphic M

lemma isFinitaryILM_def (M : ILMProvabilityPreModel W P) :
    IsFinitaryILM M = (∃ (M₀ : ILMProvabilityPreModel W P) (hTree : IsTreeRel M₀.rel)
      (hCwf : IsConverseWellFounded M₀.rel),
      M₀.IsBiFinite ∧ (generatedILMModel M₀ hTree hCwf).IsLIsomorphic M) := rfl

lemma isFinitaryILM_iff {M : ILMProvabilityPreModel W P} :
    IsFinitaryILM M ↔ ∃ (M₀ : ILMProvabilityPreModel W P) (hTree : IsTreeRel M₀.rel)
      (hCwf : IsConverseWellFounded M₀.rel),
      M₀.IsBiFinite ∧ (generatedILMModel M₀ hTree hCwf).IsLIsomorphic M := Iff.rfl

/-- Theorem `completeness-ilm-finitary` for `[Finite P]` (`K-seman.tex:1901-1941`). -/
theorem completeness_ILM_finitary_of_finite [Finite P] {φ : InterpretabilityFormula P}
    (h : ∀ (W : Type v) (M : ILMProvabilityPreModel W P),
      M.IsProvabilityModel → M.HasNec → IsFinitaryILM M → M.Valid φ) :
    DerivesILM ∅ φ := by
  classical
  by_contra hnot
  obtain ⟨m, V, w₀, hnsat⟩ := exists_fin_countermodel_of_not_derivesILM hnot
  have : Finite (VeltmanUnravWorld V) := VeltmanUnravWorld.finite_unrav V
  let e : VeltmanUnravWorld V ≃ ULift.{v} (VeltmanUnravWorld V) := Equiv.ulift.symm
  let W := ULift.{v} (VeltmanUnravWorld V)
  let _ : Fintype W := Fintype.ofFinite W
  let n := Fintype.card W
  obtain ⟨X, hX⟩ := ilm_local_tabularity (P := P) n
  let P' := (ofVeltmanUnrav V).mapEquiv e
  let M₀ : ILMProvabilityPreModel W P :=
    { nonempty := P'.nonempty
      relSet := P'.relSet
      theory := fun σ ↦
        { axioms := {B | B ∈ X ∧ ∀ τ, unravSrel V (e.symm σ) τ → unravSatisfies V τ B}
          rules := ∅ }
      val := P'.val }
  have hlift : ∀ {a b}, relPlus (ofVeltmanUnrav V).rel a b → relPlus P'.rel (e a) (e b) := by
    intro a b hab
    induction hab with
    | single hxy => exact .single (by simpa [P'] using hxy)
    | tail _ hxy ih => exact .tail ih (by simpa [P'] using hxy)
  have hTree : IsTreeRel M₀.rel := fun x y z hxz hyz ↦ by
    rcases unravRel_isTreeRel V (e.symm x) (e.symm y) (e.symm z) hxz hyz with heq | h1 | h2
    · exact Or.inl (e.symm.injective heq)
    · have hxy : relPlus P'.rel x y := by simpa only [Equiv.apply_symm_apply] using hlift h1
      exact Or.inr (Or.inl hxy)
    · have hyx : relPlus P'.rel y x := by simpa only [Equiv.apply_symm_apply] using hlift h2
      exact Or.inr (Or.inr hyx)
  have hCwf : IsConverseWellFounded M₀.rel :=
    InvImage.wf e.symm (unravRel_isConverseWellFounded V)
  have hP'PM : P'.IsProvabilityModel := by
    refine ⟨fun x ⟨u, hux⟩ ↦ (ofVeltmanUnrav_isProvabilityModel V).1 (e.symm x) ⟨e.symm u, hux⟩,
      fun x ψ hpm ⟨u, hux, hall⟩ ↦ (ofVeltmanUnrav_isProvabilityModel V).2 (e.symm x) ψ hpm
        ⟨e.symm u, hux, fun v huv ↦ ?_⟩⟩
    exact (ILMProvabilityPreModel.mapEquiv_satisfies_iff e (ofVeltmanUnrav V) v ψ).mp
      (hall (e v) (by simpa using hlift huv))
  have hP'Nec : P'.HasNec := fun x ⟨u, hux⟩ ↦ ofVeltmanUnrav_hasNec V (e.symm x) ⟨e.symm u, hux⟩
  let Mbar := generatedILMModel M₀ hTree hCwf
  have hPMbar := generatedILMModel_isProvabilityModel M₀ hTree hCwf
  have hNecBar := generatedILMModel_hasNec M₀ hTree hCwf
  have hM₀sub : M₀.IsSubmodel P' := ⟨rfl, rfl, fun σ B hB ↦ by
    have hmem := (PropTheory.proves_iff_of_rules_empty rfl).mp hB
    exact (ofVeltmanUnrav_proves_iff V (e.symm σ) B).mpr hmem.2⟩
  have hP'_sub_bar : ∀ σ, M₀.Accessible σ → (P'.theory σ).TheorySub (Mbar.theory σ) := by
    intro σ hσ B hB
    have hBsat := (ofVeltmanUnrav_proves_iff V (e.symm σ) B).mp hB
    obtain ⟨B', hB'X, hiff⟩ := hX B
    have hiff_bar : (Mbar.theory σ).Proves (B.iff B') :=
      proves_ILMn_card_of_accessible hPMbar hNecBar hCwf hσ hiff
    have hiff_P' : (P'.theory σ).Proves (B.iff B') :=
      proves_ILMn_card_of_accessible hP'PM hP'Nec hCwf hσ hiff
    have hB'sat : ∀ τ, unravSrel V (e.symm σ) τ → unravSatisfies V τ B' := fun τ hστ ↦ by
      have h1 := (ofVeltmanUnrav_proves_iff V (e.symm σ) (B.iff B')).mp hiff_P' τ hστ
      have h2 := (lem_unrav V τ (B.iff B')).mp h1
      rw [ValuedVeltmanFrame.satisfies_iff] at h2
      exact (lem_unrav V τ B').mpr (h2.mp ((lem_unrav V τ B).mp (hBsat τ hστ)))
    have hprovB' : (Mbar.theory σ).Proves B' :=
      (generatedILMModel_isSubmodel M₀ hTree hCwf).2.2 σ B' (PropTheory.Proves.ax ⟨hB'X, hB'sat⟩)
    exact isClassicILM_iff_mpr (hPMbar.1 σ hσ) hprovB' hiff_bar
  have hbar_sub_P' : ∀ σ, M₀.Accessible σ → (Mbar.theory σ).TheorySub (P'.theory σ) := fun σ ↦
    WellFounded.induction (cwf_trueDep hTree hCwf)
      (C := fun σ ↦ M₀.Accessible σ → (Mbar.theory σ).TheorySub (P'.theory σ)) σ
      fun σ ih _ ↦ generatedILMModel_local_minimal M₀ hTree hCwf hP'PM hP'Nec hM₀sub
        fun z hdep ↦ ⟨ih z hdep (accessible_of_trueDep hdep),
          hP'_sub_bar z (accessible_of_trueDep hdep)⟩
  have hsatEq : ∀ σ ψ, Mbar.Satisfies σ ψ ↔ P'.Satisfies σ ψ := fun σ ψ ↦ by
    induction ψ generalizing σ with
    | var _ | bot => rfl
    | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ σ) (ih₂ σ)
    | rhd A B =>
      simp only [ILMProvabilityPreModel.satisfies_rhd, preserves_piSet_iff]
      exact forall₂_congr fun u hσu ↦ forall_congr' fun E ↦ imp_congr
        ⟨fun hp ↦ hbar_sub_P' u ⟨σ, hσu⟩ _ hp, fun hp ↦ hP'_sub_bar u ⟨σ, hσu⟩ _ hp⟩
        ⟨fun hp ↦ hbar_sub_P' u ⟨σ, hσu⟩ _ hp, fun hp ↦ hP'_sub_bar u ⟨σ, hσu⟩ _ hp⟩
  have hval := h W Mbar hPMbar hNecBar ⟨M₀, hTree, hCwf,
    ⟨inferInstance, fun _ ↦ ⟨X.finite_toSet.subset fun _ h' ↦ h'.1, rfl⟩⟩,
    ILMProvabilityPreModel.IsLIsomorphic.refl Mbar⟩ (e (VeltmanUnravWorld.singleton V w₀))
  have hP'sat := (hsatEq _ φ).mp hval
  exact hnsat ((lem_unrav V (VeltmanUnravWorld.singleton V w₀) φ).mp
    ((ofVeltmanUnrav_satisfies_iff V _ φ).mp
      ((ILMProvabilityPreModel.mapEquiv_satisfies_iff e (ofVeltmanUnrav V) _ φ).mp hP'sat)))

/-- Theorem `completeness-ilm-finitary` (`K-seman.tex:1901-1941`), generalizing finitary
completeness of $\mathbf{ILM}$ to arbitrary atom types `P`. -/
theorem completeness_ILM_finitary {φ : InterpretabilityFormula P}
    (h : ∀ (W : Type v) (M : ILMProvabilityPreModel W P),
      M.IsProvabilityModel → M.HasNec → IsFinitaryILM M → M.Valid φ) :
    DerivesILM ∅ φ := by
  classical
  let S := vars φ
  let P₀ := {p : P // p ∈ S}
  let ι : P₀ → InterpretabilityFormula P := fun p ↦ .var p.1
  let φ₀ := restrictFormula S φ
  suffices h0 : DerivesILM ∅ φ₀ by
    have hs := derivesILM_subst ι h0
    rwa [subst_val_restrictFormula (Finset.Subset.refl S)] at hs
  refine completeness_ILM_finitary_of_finite fun W M₀ _ _ ⟨B₀, hTree, hCwf, hBiFin₀, hIso₀⟩ ↦ ?_
  let Mbar₀ := generatedILMModel B₀ hTree hCwf
  let B : ILMProvabilityPreModel W P :=
    { nonempty := B₀.nonempty
      relSet := B₀.relSet
      theory := fun w ↦
        { axioms := (fun ψ : InterpretabilityFormula P₀ ↦ ψ.subst ι) ''
            {ψ | (B₀.theory w).Proves ψ}, rules := ∅ }
      val := fun p ↦ {w | ∃ hp : p ∈ S, w ∈ B₀.val ⟨p, hp⟩} }
  have hB_proves : ∀ w θ, (B.theory w).Proves θ ↔
      ∃ ψ : InterpretabilityFormula P₀, (B₀.theory w).Proves ψ ∧ ψ.subst ι = θ := fun w θ ↦ by
    rw [PropTheory.proves_iff_of_rules_empty (T := B.theory w) rfl]; rfl
  have hS : ∀ w θ, (B.theory w).Proves θ → vars θ ⊆ S := fun w θ hθ ↦ by
    obtain ⟨ψ, _, rfl⟩ := (hB_proves w θ).mp hθ
    exact vars_subst_var_subset ψ
  let Mbar := generatedILMModel B hTree hCwf
  have hPMbar := generatedILMModel_isProvabilityModel B hTree hCwf
  have hNecBar := generatedILMModel_hasNec B hTree hCwf
  have hPMbar₀ := generatedILMModel_isProvabilityModel B₀ hTree hCwf
  have hNecBar₀ := generatedILMModel_hasNec B₀ hTree hCwf
  have hPresCone : ∀ {u : W} (hu : B₀.Accessible u),
      (∀ ψ : InterpretabilityFormula P₀,
        (Mbar.theory u).Proves (ψ.subst ι) ↔ (Mbar₀.theory u).Proves ψ) →
      ∀ A₀ B₀' : InterpretabilityFormula P₀,
        Preserves (PiSet P) (Mbar.theory u) (A₀.subst ι) (B₀'.subst ι) ↔
          Preserves (PiSet P₀) (Mbar₀.theory u) A₀ B₀' := fun {u} hu hU A₀ B₀' ↦ by
    rw [preserves_piSet_iff, preserves_piSet_iff]
    constructor
    · intro hP E₀ hBE₀
      exact (hU (A₀.imp E₀.diamond)).mp (hP (E₀.subst ι) ((hU (B₀'.imp E₀.diamond)).mpr hBE₀))
    · intro hP E hBE
      let E₁ := existsOutS S (collapseM S E)
      let E₀ := restrictFormula S E₁
      have hE₀sub : E₀.subst ι = E₁ :=
        subst_val_restrictFormula (vars_existsOutS_collapseM_subset S E)
      have hcl := hPMbar.1 u hu
      have hSelf : (Mbar.theory u).Proves (E.diamond.iff E₁.diamond) :=
        proves_diamond_iff_existsOutS_collapseM hPMbar hNecBar hCwf
          (show Mbar.Accessible u from hu) S
          (generatedILMModel_proves_iff_forallOutS_collapseM (M := B) hTree hCwf hS hu) E
      have hIffB := hcl.proves_of_propEval (φ := (B₀'.subst ι).iff (B₀'.subst ι)) fun _ _ ↦ by
        simp [propEval_iff]
      have hIffA := hcl.proves_of_propEval (φ := (A₀.subst ι).iff (A₀.subst ι)) fun _ _ ↦ by
        simp [propEval_iff]
      have hBE₁ : (Mbar.theory u).Proves ((B₀'.subst ι).imp E₁.diamond) :=
        isClassicILM_imp_of_iff hcl hBE hIffB hSelf
      rw [← hE₀sub] at hBE₁ hSelf
      have hAE₁ := (hU (A₀.imp E₀.diamond)).mpr (hP E₀ ((hU (B₀'.imp E₀.diamond)).mp hBE₁))
      exact isClassicILM_imp_of_iff hcl hAE₁ hIffA (isClassicILM_iff_symm hcl hSelf)
  have hEqProves : ∀ w : W, ∀ ψ : InterpretabilityFormula P₀,
      (Mbar.theory w).Proves (ψ.subst ι) ↔ (Mbar₀.theory w).Proves ψ := fun w ↦
    WellFounded.induction (cwf_trueDep hTree hCwf)
      (C := fun w ↦ ∀ ψ : InterpretabilityFormula P₀,
        (Mbar.theory w).Proves (ψ.subst ι) ↔ (Mbar₀.theory w).Proves ψ) w fun w ih ↦ by
      by_cases hw : B₀.Accessible w
      · have ⟨u₀, hu₀w⟩ := hw
        obtain ⟨p, hpw, _⟩ := exists_immediatePred_of_rel hCwf hu₀w
        have hth := generatedILMModel_theory_of_accessible B hTree hCwf hw
        have hth₀ := generatedILMModel_theory_of_accessible B₀ hTree hCwf hw
        have hSatCone : ∀ v : W, relPlus B₀.rel p v → ∀ χ : InterpretabilityFormula P₀,
            Mbar.Satisfies v (χ.subst ι) ↔ Mbar₀.Satisfies v χ := by
          intro v hpv χ
          induction χ with
          | var q => exact ⟨fun ⟨_, hq⟩ ↦ hq, fun hq ↦ ⟨q.2, hq⟩⟩
          | bot => rfl
          | imp _ _ ih₁ ih₂ => exact imp_congr ih₁ ih₂
          | rhd A₀ B₀' =>
            simp only [subst_rhd, ILMProvabilityPreModel.satisfies_rhd]
            exact forall₂_congr fun z hvz ↦ hPresCone ⟨v, hvz⟩
              (ih z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz)) A₀ B₀'
        have hPlusCone : ∀ χ : InterpretabilityFormula P₀,
            Mbar.SatisfiesPlus w (χ.subst ι) ↔ Mbar₀.SatisfiesPlus w χ := fun χ ↦ by
          rw [ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred (M := Mbar) hCwf,
            ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred (M := Mbar₀) hCwf]
          exact exists_congr fun p' ↦ and_congr_right fun hp'w ↦ by
            obtain rfl : p' = p := immediatePred_unique hTree hp'w hpw
            exact forall₂_congr fun v hpv ↦ hSatCone v hpv χ
        intro ψ
        constructor
        · intro hprov
          obtain ⟨l, hl, hd⟩ := derivesCL_exists_conjList_ILM
            (derivesCL_of_proves_mpOnlyILM (by rw [hth]) hprov)
          have hax_sub : ∀ θ ∈ l, IsTautology (collapseM S θ) ∨
              (vars (collapseM S θ) ⊆ S ∧
                (Mbar₀.theory w).Proves (restrictFormula S (collapseM S θ))) := by
            intro θ hθ
            have hmem := hl θ hθ; rw [hth] at hmem
            have hPMSub : ∀ η : InterpretabilityFormula P,
                IsPurelyModalILM η → Mbar.SatisfiesPlus w η →
                vars (collapseM S η) ⊆ S ∧
                  (Mbar₀.theory w).Proves (restrictFormula S (collapseM S η)) := by
              intro η hpm hplus
              have hvs := vars_collapseM_subset_of_isPurelyModalILM S hpm
              refine ⟨hvs, hPMbar₀.2 w _ (isPurelyModalILM_restrictFormula S
                ((isPurelyModalILM_collapseM_iff S η).mpr hpm)) ?_⟩
              rw [← hPlusCone, subst_val_restrictFormula hvs]
              rw [ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred (M := Mbar) hCwf]
                at hplus ⊢
              rcases hplus with ⟨p', hp'w, hall⟩
              refine ⟨p', hp'w, fun v hpv ↦ ?_⟩
              exact (isPurelyModalILM_satisfies_collapseM_iff (M := B) hTree hCwf S hpm
                fun z hvz ↦ generatedILMModel_proves_iff_forallOutS_collapseM (M := B) hTree hCwf
                  hS ⟨v, hvz⟩).mp (hall v hpv)
            rcases hmem with ((hM | ⟨hpm, hplus⟩) | ht) | ⟨χ, ((hM | ⟨hpm, hplus⟩) | ht), rfl⟩
            · obtain ⟨χ₀, hχ₀, rfl⟩ := (hB_proves w θ).mp hM
              have hvs : vars (χ₀.subst ι) ⊆ S := vars_subst_var_subset χ₀
              rw [collapseM_eq_self_of_vars_subset hvs, restrictFormula_subst_val]
              exact Or.inr ⟨hvs, (generatedILMModel_isSubmodel B₀ hTree hCwf).2.2 w _ hχ₀⟩
            · exact Or.inr (hPMSub θ hpm hplus)
            · exact Or.inl (isTautology_collapseM S ht)
            · obtain ⟨χ₀, hχ₀, rfl⟩ := (hB_proves w χ).mp hM
              have hvs : vars (box (χ₀.subst ι)) ⊆ S := by
                rw [box_def, vars_rhd, vars_neg, vars_bot, Finset.union_empty]
                exact vars_subst_var_subset χ₀
              rw [collapseM_eq_self_of_vars_subset hvs]
              change _ ∨ (_ ∧ (Mbar₀.theory w).Proves (restrictFormula S ((box χ₀).subst ι)))
              rw [restrictFormula_subst_val]
              exact Or.inr ⟨hvs, hNecBar₀ w hw _
                ((generatedILMModel_isSubmodel B₀ hTree hCwf).2.2 w _ hχ₀)⟩
            · have hpmBox : IsPurelyModalILM (box χ) := by simp
              exact Or.inr (hPMSub (box χ) hpmBox
                (satisfiesPlus_box_of_satisfiesPlus hPMbar hNecBar hCwf hpm hplus))
            · rw [collapseM_box]
              let η := existsOutS S (collapseM S χ.neg)
              refine Or.inr ⟨by simpa [vars_rhd] using vars_existsOutS_collapseM_subset S χ.neg, ?_⟩
              let η₀ := restrictFormula S η
              have hnegTaut₀ : IsTautology η₀.neg :=
                (isTautology_iff_forall_propEval _).mpr fun v r ↦
                  (derivesCL_restrictFormula S
                    ((derivesCL_iff_propEval ∅ _).mpr fun v' r' _ ↦
                      (isTautology_iff_forall_propEval _).mp
                        (isTautology_neg_existsOutS_collapseM_neg S ht) v' r')).sound
                    v r (fun _ h ↦ h.elim)
              have hbox₀ := hNecBar₀ w hw η₀.neg ((hPMbar₀.1 w hw).2 _ hnegTaut₀)
              have hdne : DerivesILM ∅ (η₀.iff η₀.neg.neg) :=
                .taut 0 ((isTautology_iff_forall_propEval _).mpr fun v r ↦ by
                  cases propEval v r η₀ <;> simp)
              have hbotIff : DerivesILM ∅ ((bot : InterpretabilityFormula P₀).iff bot) :=
                .taut 0 ((isTautology_iff_forall_propEval _).mpr fun _ _ ↦ by simp)
              exact isClassicILM_iff_mpr (hPMbar₀.1 w hw) hbox₀
                (proves_of_derivesILM_of_accessible hPMbar₀ hNecBar₀ hCwf hw
                  (derivesILM_rhd_congr_empty hdne hbotIff))
          let lCol := l.map (collapseM S)
          let instDec : ∀ θ',
              Decidable (vars θ' ⊆ S ∧ (Mbar₀.theory w).Proves (restrictFormula S θ')) :=
            fun _ ↦ Classical.propDecidable _
          let lS : List (InterpretabilityFormula P) :=
            lCol.filter fun θ' ↦
              decide (vars θ' ⊆ S ∧ (Mbar₀.theory w).Proves (restrictFormula S θ'))
          have hclImp : DerivesCL ∅ ((conjList lS).imp (collapseM S (ψ.subst ι))) := by
            refine (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ ?_
            rw [propEval_imp_eq_true_iff]
            intro hlSv
            have hl'v : propEval v r (conjList (l.map (collapseM S))) = true := by
              rw [propEval_conjList_ILM, List.all_eq_true]
              intro θ' hθ'
              rcases List.mem_map.mp hθ' with ⟨θ, hθl, rfl⟩
              rcases hax_sub θ hθl with htaut | ⟨hvs, hpv⟩
              · exact (isTautology_iff_forall_propEval _).mp htaut v r
              · exact List.all_eq_true.mp ((propEval_conjList_ILM v r lS).symm ▸ hlSv) _
                  (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨θ, hθl, rfl⟩, decide_eq_true ⟨hvs, hpv⟩⟩)
            have hd' := hd.sound v (fun A B ↦ r (existsOutS S (collapseM S A))
              (existsOutS S (collapseM S B))) (fun _ hm ↦ hm.elim)
            rw [propEval_imp_eq_true_iff, propEval_conjList_ILM, List.all_eq_true] at hd'
            rw [propEval_collapseM]
            refine hd' fun θ hθl ↦ ?_
            have h1 := List.all_eq_true.mp ((propEval_conjList_ILM v r (l.map (collapseM S))).symm ▸
              hl'v) (collapseM S θ) (List.mem_map.mpr ⟨θ, hθl, rfl⟩)
            rwa [propEval_collapseM] at h1
          rw [collapseM_eq_self_of_vars_subset (vars_subst_var_subset ψ)] at hclImp
          have hclImp₀ := derivesCL_restrictFormula S hclImp
          rw [restrictFormula_imp, restrictFormula_conjList, restrictFormula_subst_val] at hclImp₀
          have hconj₀ : (Mbar₀.theory w).Proves (conjList (lS.map (restrictFormula S))) :=
            (hPMbar₀.1 w hw).proves_of_derivesCL
              (Γ := {θ₀ | θ₀ ∈ lS.map (restrictFormula S)})
              (derivesCL_conjList_intro_ILM fun _ h ↦ .hyp h)
              (fun θ₀ hθ₀ ↦ by
                rcases List.mem_map.mp hθ₀ with ⟨θ', hθ'S, rfl⟩
                exact (of_decide_eq_true (List.mem_filter.mp hθ'S).2).2)
          exact (hPMbar₀.1 w hw).1 _ _ ((hPMbar₀.1 w hw).2 _ hclImp₀) hconj₀
        · intro hprov
          have hclD := derivesCL_of_proves_mpOnlyILM (by rw [hth₀]) hprov
          clear hprov
          induction hclD with
          | @hyp θ hθ =>
            rw [hth₀] at hθ
            have hbase : ∀ χ ∈ generatedILMBase B₀ hTree hCwf w,
                (Mbar.theory w).Proves (χ.subst ι) := by
              rintro χ ((hM | ⟨hpm, hplus⟩) | ht)
              · exact (generatedILMModel_isSubmodel B hTree hCwf).2.2 w _
                  ((hB_proves w _).mpr ⟨χ, hM, rfl⟩)
              · exact hPMbar.2 w _ (isPurelyModalILM_subst_var _ hpm) ((hPlusCone χ).mpr hplus)
              · exact (hPMbar.1 w hw).2 _ (isTautology_subst ι ht)
            rcases hθ with hb | ⟨χ, hχ, rfl⟩
            · exact hbase _ hb
            · exact hNecBar w hw _ (hbase χ hχ)
          | axK _ _ => exact (hPMbar.1 w hw).2 _ (.axK _ _)
          | axS _ _ _ => exact (hPMbar.1 w hw).2 _ (.axS _ _ _)
          | axDNE _ => exact (hPMbar.1 w hw).2 _ (.axDNE _)
          | mp _ _ ih₁ ih₂ => exact (hPMbar.1 w hw).1 _ _ ih₁ ih₂
      · intro ψ
        rw [generatedILMModel_theory_of_not_accessible B hTree hCwf hw,
          generatedILMModel_theory_of_not_accessible B₀ hTree hCwf hw, hB_proves]
        refine ⟨fun ⟨χ, hχ, heq⟩ ↦ ?_, fun hψ ↦ ⟨ψ, hψ, rfl⟩⟩
        have heq' := congrArg (restrictFormula S) heq
        rw [restrictFormula_subst_val, restrictFormula_subst_val] at heq'
        rwa [← heq']
  have hEqSat : ∀ w : W, ∀ ψ : InterpretabilityFormula P₀,
      Mbar.Satisfies w (ψ.subst ι) ↔ Mbar₀.Satisfies w ψ := fun w ψ ↦ by
    induction ψ generalizing w with
    | var q => exact ⟨fun ⟨_, hq⟩ ↦ hq, fun hq ↦ ⟨q.2, hq⟩⟩
    | bot => rfl
    | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ w) (ih₂ w)
    | rhd A₀ B₀' =>
      simp only [subst_rhd, ILMProvabilityPreModel.satisfies_rhd]
      exact forall₂_congr fun u hwu ↦ hPresCone ⟨w, hwu⟩ (hEqProves u) A₀ B₀'
  have hBiFin : B.IsBiFinite := ⟨hBiFin₀.1, fun w ↦ ⟨by
    have hset : {ψ | (B₀.theory w).Proves ψ} = (B₀.theory w).axioms := by
      ext ψ; exact PropTheory.proves_iff_of_rules_empty (hBiFin₀.2 w).2
    change ((fun ψ : InterpretabilityFormula P₀ ↦ ψ.subst ι) ''
      {ψ | (B₀.theory w).Proves ψ}).Finite
    rw [hset]
    exact (hBiFin₀.2 w).1.image _, rfl⟩⟩
  have hMbarVal := h W Mbar hPMbar hNecBar ⟨B, hTree, hCwf, hBiFin,
    ILMProvabilityPreModel.IsLIsomorphic.refl Mbar⟩
  intro w
  refine (hIso₀.satisfies_iff w φ₀).mp ((hEqSat w φ₀).mp ?_)
  rw [show φ₀.subst ι = φ from subst_val_restrictFormula (Finset.Subset.refl S)]
  exact hMbarVal w

/-- Bi-finite cwf tree `ILM` pre-model on `(Fin 3, <)` over `Bool` atoms with empty theories
and distinct atom valuations (`val true = {2}`, `val false = ∅`). -/
@[expose] def fin3BoolILMPreModel : ILMProvabilityPreModel (Fin 3) Bool where
  nonempty := ⟨0⟩
  relSet := {p | p.1 < p.2}
  theory _ := { axioms := ∅, rules := ∅ }
  val b := {w | b = true ∧ w = 2}

private lemma not_proves_var_fin3BoolILM_top :
    have hTree := fin3ProvabilityModel_isTreeRel fin3BoolILMPreModel.val
    have hCwf := fin3ProvabilityModel_isConverseWellFounded fin3BoolILMPreModel.val
    ¬ ((generatedILMModel fin3BoolILMPreModel hTree hCwf).theory 2).Proves (var true) := by
  intro hTree hCwf hprov
  have hth := generatedILMModel_theory_of_accessible fin3BoolILMPreModel hTree hCwf
    ⟨1, show (1 : Fin 3) < 2 by decide⟩
  have hev := (derivesCL_of_proves_mpOnlyILM (by rw [hth]) hprov).sound
    (fun _ ↦ false) (fun _ _ ↦ true) fun ψ hψ ↦ by
      rw [hth] at hψ
      rcases hψ with ((hM | ⟨hpm, hplus⟩) | ht) | ⟨_, _, rfl⟩
      · exact False.elim ((PropTheory.proves_iff_of_rules_empty rfl).mp hM)
      · have heq : ∀ θ : InterpretabilityFormula Bool, IsPurelyModalILM θ →
            ((generatedILMModel fin3BoolILMPreModel hTree hCwf).Satisfies 2 θ ↔
              propEval (fun _ ↦ false) (fun _ _ ↦ true) θ = true) := fun θ hθ ↦ by
          induction θ with
          | var _ => exact False.elim hθ
          | bot => simp
          | imp α β ih₁ ih₂ =>
            simp only [ILMProvabilityPreModel.satisfies_imp, propEval_imp, Bool.or_eq_true,
              Bool.not_eq_true', ih₁ hθ.1, ih₂ hθ.2]
            cases propEval (fun _ ↦ false) (fun _ _ ↦ true) α <;>
              cases propEval (fun _ ↦ false) (fun _ _ ↦ true) β <;> simp
          | rhd _ _ =>
            simp only [ILMProvabilityPreModel.satisfies_rhd, propEval_rhd, iff_true]
            intro u hu; change (2 : Fin 3) < u at hu; omega
        exact (heq ψ hpm).mp hplus.satisfies
      · exact (isTautology_iff_forall_propEval ψ).mp ht _ _
      · rw [box_def]; rfl
  simp at hev

/-- Non-vacuity witness: `generatedILMModel fin3BoolILMPreModel` is a finitary `ILM` provability
model with necessitation, modal separation between `0` (`⊭ □⊥`) and `2` (`⊨ □⊥`), and a valid
$\mathbf{ILM}_3$-representative list `X` on which `decideILMGeneratedSatisfies` returns `true` at
`2` and `false` at `0`. -/
theorem fin3ILMFinitary_nonvacuity :
    let _ : DecidableRel fin3BoolILMPreModel.rel :=
      inferInstanceAs (DecidableRel ((· < ·) : Fin 3 → _))
    let _ : ∀ p, DecidablePred (· ∈ fin3BoolILMPreModel.val p) := fun b _ ↦
      inferInstanceAs (Decidable (b = true ∧ _ = (2 : Fin 3)))
    let hTree := fin3ProvabilityModel_isTreeRel fin3BoolILMPreModel.val
    let hCwf := fin3ProvabilityModel_isConverseWellFounded fin3BoolILMPreModel.val
    let Mbar := generatedILMModel fin3BoolILMPreModel hTree hCwf
    Mbar.IsProvabilityModel ∧ Mbar.HasNec ∧ IsFinitaryILM Mbar ∧
      Mbar.Satisfies 2 (box bot) ∧ ¬ Mbar.Satisfies 0 (box bot) ∧
      ∃ X : List (InterpretabilityFormula Bool),
        (∀ φ : InterpretabilityFormula Bool,
          ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card (Fin 3)) bot} (φ.iff ψ)) ∧
        decideILMGeneratedSatisfies fin3BoolILMPreModel hTree hCwf X (fun _ ↦ []) 2 (box bot) =
          true ∧
        decideILMGeneratedSatisfies fin3BoolILMPreModel hTree hCwf X (fun _ ↦ []) 0 (box bot) =
          false := by
  dsimp only
  let _ : DecidableRel fin3BoolILMPreModel.rel :=
    inferInstanceAs (DecidableRel ((· < ·) : Fin 3 → _))
  let _ : ∀ p, DecidablePred (· ∈ fin3BoolILMPreModel.val p) := fun b _ ↦
    inferInstanceAs (Decidable (b = true ∧ _ = (2 : Fin 3)))
  have hTree := fin3ProvabilityModel_isTreeRel fin3BoolILMPreModel.val
  have hCwf := fin3ProvabilityModel_isConverseWellFounded fin3BoolILMPreModel.val
  have hPM := generatedILMModel_isProvabilityModel fin3BoolILMPreModel hTree hCwf
  have hNec := generatedILMModel_hasNec fin3BoolILMPreModel hTree hCwf
  have hax : ∀ (w : Fin 3) (φ : InterpretabilityFormula Bool),
      (fin3BoolILMPreModel.theory w).Proves φ ↔ φ ∈ ([] : List (InterpretabilityFormula Bool)) :=
    fun _ _ ↦ by
      rw [PropTheory.proves_iff_of_rules_empty (T := fin3BoolILMPreModel.theory _) rfl]
      simp [fin3BoolILMPreModel]
  have hsat2 : (generatedILMModel fin3BoolILMPreModel hTree hCwf).Satisfies 2 (box bot) := by
    rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec]
    intro u hu; change (2 : Fin 3) < u at hu; omega
  have hnsat0 : ¬ (generatedILMModel fin3BoolILMPreModel hTree hCwf).Satisfies 0 (box bot) := by
    rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec]
    intro h0
    exact not_proves_var_fin3BoolILM_top
      ((hPM.1 2 ⟨1, show (1 : Fin 3) < 2 by decide⟩).1 bot (var true)
        ((hPM.1 2 ⟨1, show (1 : Fin 3) < 2 by decide⟩).2 _
          ((isTautology_iff_forall_propEval _).mpr fun _ _ ↦ by simp))
        (h0 2 (show (0 : Fin 3) < 2 by decide)))
  obtain ⟨X, hX⟩ := ilm_local_tabularity (P := Bool) (Fintype.card (Fin 3))
  have hXlist : ∀ φ : InterpretabilityFormula Bool,
      ∃ ψ ∈ X.toList, DerivesILM {boxIter (Fintype.card (Fin 3)) bot} (φ.iff ψ) := fun φ ↦ by
    obtain ⟨ψ, hψ, hiff⟩ := hX φ
    exact ⟨ψ, Finset.mem_toList.mpr hψ, hiff⟩
  refine ⟨hPM, hNec, ⟨fin3BoolILMPreModel, hTree, hCwf,
    ⟨inferInstance, fun _ ↦ ⟨Set.finite_empty, rfl⟩⟩,
    ILMProvabilityPreModel.IsLIsomorphic.refl _⟩, hsat2, hnsat0, X.toList, hXlist,
    (decideILMGeneratedSatisfies_eq_true_iff fin3BoolILMPreModel hTree hCwf hXlist hax 2 _).mpr
      hsat2,
    Bool.eq_false_iff.mpr fun ht ↦ hnsat0
      ((decideILMGeneratedSatisfies_eq_true_iff fin3BoolILMPreModel hTree hCwf hXlist hax 0 _).mp
        ht)⟩

/-- Non-vacuity witness for the self-contained computable decider `decideILMGeneratedSatisfiesAuto`
(requiring neither `[Finite P]` nor an external representative list `X`). -/
theorem fin3ILMFinitary_auto_nonvacuity :
    let _ : DecidableRel fin3BoolILMPreModel.rel :=
      inferInstanceAs (DecidableRel ((· < ·) : Fin 3 → _))
    let _ : ∀ p, DecidablePred (· ∈ fin3BoolILMPreModel.val p) := fun b _ ↦
      inferInstanceAs (Decidable (b = true ∧ _ = (2 : Fin 3)))
    let hTree := fin3ProvabilityModel_isTreeRel fin3BoolILMPreModel.val
    let hCwf := fin3ProvabilityModel_isConverseWellFounded fin3BoolILMPreModel.val
    decideILMGeneratedSatisfiesAuto fin3BoolILMPreModel hTree hCwf (fun _ ↦ []) 2 (box bot) =
      true ∧
    decideILMGeneratedSatisfiesAuto fin3BoolILMPreModel hTree hCwf (fun _ ↦ []) 0 (box bot) =
      false := by
  dsimp only
  let _ : DecidableRel fin3BoolILMPreModel.rel :=
    inferInstanceAs (DecidableRel ((· < ·) : Fin 3 → _))
  let _ : ∀ p, DecidablePred (· ∈ fin3BoolILMPreModel.val p) := fun b _ ↦
    inferInstanceAs (Decidable (b = true ∧ _ = (2 : Fin 3)))
  have hTree := fin3ProvabilityModel_isTreeRel fin3BoolILMPreModel.val
  have hCwf := fin3ProvabilityModel_isConverseWellFounded fin3BoolILMPreModel.val
  have hax : ∀ (w : Fin 3) (φ : InterpretabilityFormula Bool),
      (fin3BoolILMPreModel.theory w).Proves φ ↔ φ ∈ ([] : List (InterpretabilityFormula Bool)) :=
    fun _ _ ↦ by
      rw [PropTheory.proves_iff_of_rules_empty (T := fin3BoolILMPreModel.theory _) rfl]
      simp [fin3BoolILMPreModel]
  have ⟨_, _, _, hsat2, hnsat0, _⟩ := fin3ILMFinitary_nonvacuity
  exact ⟨(decideILMGeneratedSatisfiesAuto_eq_true_iff fin3BoolILMPreModel hTree hCwf hax 2 _).mpr
    hsat2,
    Bool.eq_false_iff.mpr fun ht ↦ hnsat0
      ((decideILMGeneratedSatisfiesAuto_eq_true_iff fin3BoolILMPreModel hTree hCwf hax 0 _).mp
        ht)⟩

end FinitaryCompletenessILM

end Papers.arxiv_2510_06696

