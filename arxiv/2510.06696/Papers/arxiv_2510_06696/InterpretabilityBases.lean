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

/-!
# Recursive Generation of ILM Provability Models on Converse Well-Founded Trees

Formalization of the recursive model generation part of Theorem `bases-ilm` (§5.3,
`K-seman.tex:1829-1844`) of *Provability Models* by Mojtaba Mojtahedi and Borja Sierra Miranda
(`arXiv:2510.06696`):

- `generatedILMModel`: the `ILM` provability model generated from a converse well-founded tree
  pre-model `M` by `TrueDep`-recursion.
- `generatedILMModel_isProvabilityModel`, `generatedILMModel_hasNec`,
  `generatedILMModel_isSubmodel`: soundness of the recursive construction.
- `generatedILMModel_local_minimal`, `generatedILMModel_minimal`: local minimality along `TrueDep`
  and repaired `⊆`-minimality among `ILM` provability models with necessitation extending `M`.

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_06696

open ModalLogic ModalLogic.InterpretabilityFormula

/-! ### Recursive generation of `ILM` provability models on cwf trees (§5.3, Theorem `bases-ilm`) -/

section BasesILM

variable {W P : Type*}

/-- One recursive step computing the base axiom set of `generatedILMModel` at `w`. -/
noncomputable def generatedILMBaseStep (M : ILMProvabilityPreModel W P) (w : W)
    (recTh : ∀ z, TrueDep M.rel w z → PropTheory (InterpretabilityFormula P)) :
    Set (InterpretabilityFormula P) :=
  let _ := Classical.propDecidable
  {φ | (M.theory w).Proves φ} ∪
  {φ | IsPurelyModalILM φ ∧
    ∃ p : W, ImmediatePred M.rel p w ∧
      ∀ v : W, relPlus M.rel p v →
        ILMProvabilityPreModel.Satisfies
          { nonempty := M.nonempty, relSet := M.relSet
            theory := fun z ↦ if h : TrueDep M.rel w z then recTh z h else M.theory z
            val := M.val } v φ} ∪
  {φ | IsTautology φ}

/-- One recursive step computing the theory of `generatedILMModel` at `w`. -/
noncomputable def generatedILMTheoryStep (M : ILMProvabilityPreModel W P) (w : W)
    (recTh : ∀ z, TrueDep M.rel w z → PropTheory (InterpretabilityFormula P)) :
    PropTheory (InterpretabilityFormula P) :=
  let _ := Classical.propDecidable
  if M.Accessible w then
    let Γ := generatedILMBaseStep M w recTh
    { axioms := Γ ∪ (box '' Γ), rules := mpOnlyRulesILM P }
  else M.theory w

/-- Recursive world-theory assignment of `generatedILMModel` via `TrueDep`-recursion. -/
noncomputable def generatedILMTheory (M : ILMProvabilityPreModel W P) (hTree : IsTreeRel M.rel)
    (hCwf : IsConverseWellFounded M.rel) : W → PropTheory (InterpretabilityFormula P) :=
  WellFounded.fix (r := fun u v ↦ TrueDep M.rel v u) (cwf_trueDep hTree hCwf)
    (generatedILMTheoryStep M)

/-- The `ILM` provability model `M̄` generated from a cwf tree pre-model `M` (Theorem
`bases-ilm`, `K-seman.tex:1829-1844`). -/
@[expose] noncomputable def generatedILMModel (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) :
    ILMProvabilityPreModel W P where
  nonempty := M.nonempty
  relSet := M.relSet
  theory := generatedILMTheory M hTree hCwf
  val := M.val

@[simp] lemma generatedILMModel_rel (M : ILMProvabilityPreModel W P) (hTree : IsTreeRel M.rel)
    (hCwf : IsConverseWellFounded M.rel) : (generatedILMModel M hTree hCwf).rel = M.rel := rfl
@[simp] lemma generatedILMModel_val (M : ILMProvabilityPreModel W P) (hTree : IsTreeRel M.rel)
    (hCwf : IsConverseWellFounded M.rel) : (generatedILMModel M hTree hCwf).val = M.val := rfl

/-- Base axiom set `Γ_w` at an accessible world `w` of `generatedILMModel`. -/
@[expose] def generatedILMBase (M : ILMProvabilityPreModel W P) (hTree : IsTreeRel M.rel)
    (hCwf : IsConverseWellFounded M.rel) (w : W) : Set (InterpretabilityFormula P) :=
  {φ | (M.theory w).Proves φ} ∪
  {φ | IsPurelyModalILM φ ∧ (generatedILMModel M hTree hCwf).SatisfiesPlus w φ} ∪
  {φ | IsTautology φ}

lemma mem_generatedILMBase_iff {M : ILMProvabilityPreModel W P} (hTree : IsTreeRel M.rel)
    (hCwf : IsConverseWellFounded M.rel) {w : W} {φ : InterpretabilityFormula P} :
    φ ∈ generatedILMBase M hTree hCwf w ↔
      ((M.theory w).Proves φ ∨
        (IsPurelyModalILM φ ∧ (generatedILMModel M hTree hCwf).SatisfiesPlus w φ)) ∨
        IsTautology φ := Iff.rfl

/-- Exact unfolding of `(generatedILMModel M hTree hCwf).theory w` at an accessible world `w`. -/
theorem generatedILMModel_theory_of_accessible (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) {w : W} (hw : M.Accessible w) :
    (generatedILMModel M hTree hCwf).theory w =
      { axioms := generatedILMBase M hTree hCwf w ∪ (box '' generatedILMBase M hTree hCwf w)
        rules := mpOnlyRulesILM P } := by
  have hfix : generatedILMTheory M hTree hCwf w =
      generatedILMTheoryStep M w (fun z _ ↦ generatedILMTheory M hTree hCwf z) :=
    WellFounded.fix_eq (r := fun u v ↦ TrueDep M.rel v u) (cwf_trueDep hTree hCwf)
      (generatedILMTheoryStep M) w
  change generatedILMTheory M hTree hCwf w = _
  rw [hfix]
  unfold generatedILMTheoryStep
  simp only [hw, ↓reduceIte]
  have hbase : generatedILMBaseStep M w (fun z _ ↦ generatedILMTheory M hTree hCwf z) =
      generatedILMBase M hTree hCwf w := by
    ext φ
    simp only [generatedILMBaseStep, generatedILMBase, Set.mem_union, Set.mem_ofPred_eq]
    refine or_congr (or_congr Iff.rfl (and_congr_right fun hpm ↦ ?_)) Iff.rfl
    rw [ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred
      (M := generatedILMModel M hTree hCwf) hCwf]
    refine exists_congr fun p ↦ and_congr_right fun hpw ↦ forall_congr' fun v ↦
      imp_congr_right fun hpv ↦ ?_
    apply ILMProvabilityPreModel.satisfies_congr_of_isPurelyModal
    · intro _; exact Iff.rfl
    · intro z hvz
      have hdep : TrueDep M.rel w z := trueDep_of_immediatePred_relPlus_rel hpw hpv hvz
      dsimp only [generatedILMModel]
      simp only [hdep, ↓reduceDIte]
      exact PropTheory.TheoryEquiv.refl _
    · exact hpm
  simp only [hbase]

/-- At an inaccessible (root) world `w`, `generatedILMModel` preserves `M.theory w`. -/
theorem generatedILMModel_theory_of_not_accessible (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) {w : W}
    (hw : ¬ M.Accessible w) :
    (generatedILMModel M hTree hCwf).theory w = M.theory w := by
  have hfix : generatedILMTheory M hTree hCwf w =
      generatedILMTheoryStep M w (fun z _ ↦ generatedILMTheory M hTree hCwf z) :=
    WellFounded.fix_eq (r := fun u v ↦ TrueDep M.rel v u) (cwf_trueDep hTree hCwf)
      (generatedILMTheoryStep M) w
  change generatedILMTheory M hTree hCwf w = M.theory w
  rw [hfix]
  unfold generatedILMTheoryStep
  simp only [hw, ↓reduceIte]

/-- Theorem `bases-ilm` (part 1a): `generatedILMModel M hTree hCwf` is an `ILM` provability
model. -/
theorem generatedILMModel_isProvabilityModel (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) :
    (generatedILMModel M hTree hCwf).IsProvabilityModel := by
  refine ⟨fun w hw ↦ ⟨fun φ ψ himp hφ ↦ ?_, fun φ ht ↦ ?_⟩, fun w φ hpm hplus ↦ ?_⟩
  · have hth := generatedILMModel_theory_of_accessible M hTree hCwf hw
    exact PropTheory.Proves.rule (r := mpRuleILM φ ψ) (by rw [hth]; exact ⟨φ, ψ, rfl⟩)
      fun χ hχ ↦ by
        rw [mem_mpRuleILM_premises_iff] at hχ
        rcases hχ with rfl | rfl
        · exact hφ
        · exact himp
  · exact PropTheory.Proves.ax (by
      rw [generatedILMModel_theory_of_accessible M hTree hCwf hw]
      exact Or.inl (Or.inr ht))
  · have hw : M.Accessible w := let ⟨u, huw, _⟩ := hplus; ⟨u, huw⟩
    exact PropTheory.Proves.ax (by
      rw [generatedILMModel_theory_of_accessible M hTree hCwf hw]
      exact Or.inl (Or.inl (Or.inr ⟨hpm, hplus⟩)))

private lemma preserves_neg_bot_iff_proves {T : PropTheory (InterpretabilityFormula P)}
    (hcl : T.IsClassicILM) (hnec : T.HasNecILM) (A : InterpretabilityFormula P) :
    Preserves (PiSet P) T A.neg bot ↔ T.Proves A := by
  rw [preserves_piSet_iff]
  constructor
  · intro hpres
    have hbotImp : T.Proves (bot.imp bot.diamond) := hcl.proves_of_propEval fun _ _ ↦ by simp
    have hnegImp : T.Proves (A.neg.imp bot.diamond) := hpres bot hbotImp
    have hboxTop : T.Proves bot.neg.box := hnec bot.neg (hcl.proves_of_propEval fun _ _ ↦ by simp)
    exact hcl.proves_of_derivesCL (Γ := {A.neg.imp bot.diamond, bot.neg.box})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        have h1 := hΓ (A.neg.imp bot.diamond) (by simp)
        have h2 := hΓ bot.neg.box (by simp)
        rw [diamond_def] at h1
        simp only [propEval_imp, propEval_neg] at h1
        cases hA : propEval v r A <;> simp_all)
      (fun _ hm ↦ hm.elim (fun heq ↦ heq ▸ hnegImp) (fun heq ↦ heq ▸ hboxTop))
  · intro hA E _
    exact hcl.proves_of_derivesCL (Γ := {A})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        have h1 := hΓ A (by simp)
        simp only [propEval_imp, propEval_neg, h1, Bool.not_true, Bool.not_false, Bool.true_or])
      (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hA)

private lemma valid_axK_ilm_of_classic {M : ILMProvabilityPreModel W P} (hCl : M.IsClassic)
    (α β : InterpretabilityFormula P) :
    M.Valid ((box (α.imp β)).imp ((box α).imp (box β))) := fun w h1 h2 ↦ by
  rw [box_def, ILMProvabilityPreModel.satisfies_rhd] at h1 h2 ⊢
  intro u hwu E hE hbotE
  have h1' := h1 u hwu E hE hbotE
  have h2' := h2 u hwu E hE hbotE
  exact (hCl u ⟨w, hwu⟩).proves_of_derivesCL (Γ := {(α.imp β).neg.imp E, α.neg.imp E})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e1 := hΓ ((α.imp β).neg.imp E) (by simp)
      have e2 := hΓ (α.neg.imp E) (by simp)
      simp only [propEval_imp, propEval_neg] at e1 e2 ⊢
      cases hα : propEval v r α <;> cases hβ : propEval v r β <;>
        cases hEv : propEval v r E <;> simp_all)
    (fun _ hm ↦ hm.elim (fun heq ↦ heq ▸ h1') (fun heq ↦ heq ▸ h2'))

/-- Theorem `bases-ilm` (part 1b): `generatedILMModel M hTree hCwf` has necessitation. -/
theorem generatedILMModel_hasNec (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) :
    (generatedILMModel M hTree hCwf).HasNec := by
  let Mbar := generatedILMModel M hTree hCwf
  have hPM := generatedILMModel_isProvabilityModel M hTree hCwf
  intro w
  refine WellFounded.induction (cwf_trueDep hTree hCwf)
    (C := fun w ↦ M.Accessible w → (Mbar.theory w).HasNecILM) w ?_
  rintro w ih ⟨u₀, hu₀w⟩
  obtain ⟨p, hpw, _⟩ := exists_immediatePred_of_rel hCwf hu₀w
  have hclW := hPM.1 w ⟨u₀, hu₀w⟩
  have hth := generatedILMModel_theory_of_accessible M hTree hCwf ⟨u₀, hu₀w⟩
  have hK : ∀ α β : InterpretabilityFormula P,
      (Mbar.theory w).Proves ((box (α.imp β)).imp ((box α).imp (box β))) := fun α β ↦
    hPM.2 w _ (by simp) ((valid_axK_ilm_of_classic hPM.1 α β).satisfiesPlus ⟨u₀, hu₀w⟩)
  have h4 : ∀ α : InterpretabilityFormula P,
      (Mbar.theory w).Proves ((box α).imp (box (box α))) := fun α ↦
    hPM.2 w _ (by simp) ⟨p, hpw.1, fun v hpv hbox z hvz ↦ by
      have hdep : TrueDep M.rel w z := trueDep_of_immediatePred_relPlus_rel hpw hpv hvz
      have hnecZ : (Mbar.theory z).HasNecILM := ih z hdep ⟨v, hvz⟩
      have hclZ : (Mbar.theory z).IsClassicILM := hPM.1 z ⟨v, hvz⟩
      have hαZ : (Mbar.theory z).Proves α :=
        (preserves_neg_bot_iff_proves hclZ hnecZ α).mp (hbox z hvz)
      exact (preserves_neg_bot_iff_proves hclZ hnecZ (box α)).mpr (hnecZ α hαZ)⟩
  intro φ hprov
  have hclD : DerivesCL (Mbar.theory w).axioms φ :=
    derivesCL_of_proves_mpOnlyILM (by rw [hth]) hprov
  clear hprov
  induction hclD with
  | @hyp ψ hψ =>
    rw [hth] at hψ
    rcases hψ with hb | ⟨χ, hχ, rfl⟩
    · exact PropTheory.Proves.ax (by rw [hth]; exact Or.inr ⟨ψ, hb, rfl⟩)
    · exact hclW.1 _ _ (h4 χ) (PropTheory.Proves.ax (by rw [hth]; exact Or.inr ⟨χ, hχ, rfl⟩))
  | axK α β =>
    exact PropTheory.Proves.ax (by rw [hth]; exact Or.inr ⟨_, Or.inr (.axK α β), rfl⟩)
  | axS α β γ =>
    exact PropTheory.Proves.ax (by rw [hth]; exact Or.inr ⟨_, Or.inr (.axS α β γ), rfl⟩)
  | axDNE α =>
    exact PropTheory.Proves.ax (by rw [hth]; exact Or.inr ⟨_, Or.inr (.axDNE α), rfl⟩)
  | mp _ _ ih₁ ih₂ => exact hclW.1 _ _ (hclW.1 _ _ (hK _ _) ih₁) ih₂

/-- Theorem `bases-ilm` (part 2): `M` is a submodel of `generatedILMModel M hTree hCwf`. -/
theorem generatedILMModel_isSubmodel (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) :
    M.IsSubmodel (generatedILMModel M hTree hCwf) := ⟨rfl, rfl, fun w φ hprov ↦ by
  by_cases hw : M.Accessible w
  · exact PropTheory.Proves.ax (by
      rw [generatedILMModel_theory_of_accessible M hTree hCwf hw]
      exact Or.inl (Or.inl (Or.inl hprov)))
  · rw [generatedILMModel_theory_of_not_accessible M hTree hCwf hw]; exact hprov⟩

/-- Local minimality: if `M'` extends `M` and agrees with `generatedILMModel M` on
`TrueDep`-successors of `w`, then `(generatedILMModel M).theory w ⊆ M'.theory w`. -/
theorem generatedILMModel_local_minimal (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {M' : ILMProvabilityPreModel W P} (hM' : M'.IsProvabilityModel) (hNec' : M'.HasNec)
    (hSub : M.IsSubmodel M') {w : W}
    (hAgree : ∀ z, TrueDep M.rel w z →
      ((generatedILMModel M hTree hCwf).theory z).TheoryEquiv (M'.theory z)) :
    ((generatedILMModel M hTree hCwf).theory w).TheorySub (M'.theory w) := by
  by_cases hw : M.Accessible w
  · have hw' : M'.Accessible w := by
      rcases hw with ⟨u, hu⟩
      exact ⟨u, hSub.1 ▸ hu⟩
    have hcl' := hM'.1 w hw'
    have hth := generatedILMModel_theory_of_accessible M hTree hCwf hw
    have hbase : ∀ ψ ∈ generatedILMBase M hTree hCwf w, (M'.theory w).Proves ψ := by
      intro ψ hψ
      rw [mem_generatedILMBase_iff] at hψ
      rcases hψ with (hM | ⟨hpm, hplus⟩) | htaut
      · exact hSub.2.2 w ψ hM
      · rw [ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred
          (M := generatedILMModel M hTree hCwf) hCwf] at hplus
        rcases hplus with ⟨p, hpw, hall⟩
        refine hM'.2 w ψ hpm ⟨p, hSub.1 ▸ hpw.1, fun v hpv ↦ ?_⟩
        have hpvM : relPlus M.rel p v := hSub.1.symm ▸ hpv
        exact (ILMProvabilityPreModel.satisfies_congr_of_isPurelyModal
          (fun _ ↦ by rw [generatedILMModel_rel, hSub.1])
          (fun z hvz ↦ hAgree z (trueDep_of_immediatePred_relPlus_rel hpw hpvM hvz)) hpm).mp
          (hall v hpvM)
      · exact hcl'.2 ψ htaut
    intro φ hprov
    refine hcl'.proves_of_derivesCL
      (derivesCL_of_proves_mpOnlyILM (by rw [hth]) hprov) fun ψ hψ ↦ ?_
    rw [hth] at hψ
    exact hψ.elim (hbase ψ) fun ⟨χ, hχ, heq⟩ ↦ heq ▸ hNec' w hw' χ (hbase χ hχ)
  · rw [generatedILMModel_theory_of_not_accessible M hTree hCwf hw]; exact hSub.2.2 w

/-- Theorem `bases-ilm` (part 3, repaired `⊆`-minimality): `generatedILMModel M hTree hCwf` is a
minimal `ILM` provability model with necessitation including `M`. -/
theorem generatedILMModel_minimal (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {M' : ILMProvabilityPreModel W P} (hM' : M'.IsProvabilityModel) (hNec' : M'.HasNec)
    (hSub : M.IsSubmodel M') (hLe : M'.IsSubmodel (generatedILMModel M hTree hCwf)) :
    (generatedILMModel M hTree hCwf).IsLIsomorphic M' :=
  ⟨hSub.1, hSub.2.1, fun w ↦ WellFounded.induction (cwf_trueDep hTree hCwf)
    (C := fun w ↦ ((generatedILMModel M hTree hCwf).theory w).TheoryEquiv (M'.theory w)) w
    fun w ih ↦ ⟨generatedILMModel_local_minimal M hTree hCwf hM' hNec' hSub ih, hLe.2.2 w⟩⟩

end BasesILM

end Papers.arxiv_2510_06696
