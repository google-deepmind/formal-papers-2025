module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Bouyer, B Srivathsan, Vaishnavi
   Vishwanath, "Model-checking real-time systems: revisiting the alternating automaton route",
   arXiv:2501.17576, https://arxiv.org/abs/2501.17576. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17576.BoundedWidth

/-!
# Variable-Count Bounded-Width Termination Without Index-Reuse Assumptions

This module strengthens `boundedWidth_termination` (`BoundedWidth.lean`) by removing the assumption
that active variable indices `x.2` stay uniformly bounded by `k` (canonical variable-index reuse).
Instead, we formalize:

* `BoundedNodeEntailsIso`: renaming-invariant bounded-width entailment up to a location-preserving
  bijection `e : Var(Z) ≃ Var(Z')`.
* `boundedNodeEntailsIso_reaches_accepting`: unconditional soundness of `BoundedNodeEntailsIso`
  pruning in the 1-ATA zone graph.
* `ZoneNode.canonicalizeVars`: canonical per-location reindexing of active variables into
  `{1, ..., w_q}`, preserving zone-node semantics identically (`canonicalizeVars_semantics`).
* `boundedWidth_termination_of_loc_card_le` and `boundedWidth_termination_of_card_le`:
  unconditional termination of bounded-width zone sequences bounded solely by active variable
  cardinality (`((seq n).zone.vars.filter (·.1 = q)).card ≤ k` or `(seq n).zone.vars.card ≤ k`),
  with arbitrary variable indices in `ℕ`.
-/

public section

namespace Papers.arxiv_2501_17576

/-- Renaming-invariant bounded-width entailment `N ⊑^{b,iso}_M N'`: `IA ⊆ IA'` and there exists
a location-preserving bijection `e : Var(Z) ≃ Var(Z')` such that every valuation `v'` of `Z'` is
`M`-region equivalent via `e` to some valuation `v` of `Z`, without assuming identical variable
indices. -/
@[expose] def BoundedNodeEntailsIso {Q : Type*} (M : ℕ) (N N' : ZoneNode Q) : Prop :=
  N.inactive ⊆ N'.inactive ∧
  ∃ e : {x // x ∈ N.zone.vars} ≃ {y // y ∈ N'.zone.vars},
    (∀ x, (e x).1.1 = x.1.1) ∧
    ∀ v' : {y // y ∈ N'.zone.vars} → ℝ, N'.zone.SatVal v' →
      ∃ v : {x // x ∈ N.zone.vars} → ℝ,
        N.zone.SatVal v ∧ ValRegionEquiv M v (fun x ↦ v' (e x))

theorem BoundedNodeEntails.toIso {Q : Type*} {M : ℕ} {N N' : ZoneNode Q}
    (h : BoundedNodeEntails M N N') : BoundedNodeEntailsIso M N N' := by
  rcases h with ⟨hvars, hIA, hval⟩
  let e : {x // x ∈ N.zone.vars} ≃ {y // y ∈ N'.zone.vars} :=
    { toFun := fun x ↦ ⟨x.1, hvars ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, hvars.symm ▸ y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  exact ⟨hIA, e, fun _ ↦ rfl, hval⟩

theorem boundedNodeEntailsIso_implies_valNodeEntails {Q : Type*} (M : ℕ) {N N' : ZoneNode Q}
    (h : BoundedNodeEntailsIso M N N') : ValNodeEntails M N N' := by
  rcases h with ⟨hIA, e, heLoc, hval⟩
  refine ⟨hIA, fun v' hv' ↦ ?_⟩
  obtain ⟨v, hv, hreq⟩ := hval v' hv'
  exact ⟨⟨e.toEmbedding, heLoc⟩, v, hv, hreq⟩

theorem boundedNodeEntailsIso_implies_nodeEntails_of_separated {Q : Type*} (M : ℕ)
    {N N' : ZoneNode Q} (hne' : N'.zone.IsNonempty)
    (hsep : N.zone.SeparatesSameLoc) (hsep' : N'.zone.SeparatesSameLoc)
    (h : BoundedNodeEntailsIso M N N') : NodeEntails M N N' :=
  (nodeEntails_iff_valNodeEntails_of_separated M hne' hsep hsep').2
    (boundedNodeEntailsIso_implies_valNodeEntails M h)

/-- **Unconditional soundness of renaming-invariant bounded-width pruning**: if
`BoundedNodeEntailsIso M N N'`, `N'` is non-empty, and `N'` reaches an accepting zone node in the
zone graph of a 1-ATA `A` with constants bounded by `M`, then `N` also reaches an accepting zone
node. -/
theorem boundedNodeEntailsIso_reaches_accepting {Q S : Type*}
    (A : OneATA Q S) (M : ℕ) (hM : A.ConstBoundedBy M) {N N' : ZoneNode Q}
    (hne' : N'.zone.IsNonempty) (hb : BoundedNodeEntailsIso M N N')
    (hreach' : ∃ Nf, ZoneGraph.Reachable A N' Nf ∧ Nf.IsAccepting A) :
    ∃ Nf, ZoneGraph.Reachable A N Nf ∧ Nf.IsAccepting A := by
  classical
  rcases hreach' with ⟨Nacc', hreach, haccN'⟩
  have hneAcc' : Nacc'.zone.IsNonempty := ZoneGraph.reachable_nonempty hne' hreach
  obtain ⟨γacc', hγacc'⟩ := (ZoneNode.semantics_nonempty_iff Nacc').2 hneAcc'
  obtain ⟨w, γ', γacc₀', hγ', hsub, hrun'⟩ := ZoneGraph.sound_aux hreach hγacc'
  have hfin' : Config.IsAccepting A.accepting γacc₀' :=
    Config.isAccepting_mono hsub ((ZoneNode.isAccepting_iff_of_mem hγacc').1 haccN')
  rw [ZoneNode.mem_semantics_iff, ZoneNode.satConfig_iff] at hγ'
  rcases hγ' with ⟨hAct', hsat', hmemγ'⟩
  rcases hb with ⟨hIA, e, heLoc, hval⟩
  obtain ⟨v, hsat, hreq⟩ := hval (fun y ↦ (hAct' y : ℝ)) hsat'
  have hvnn := ((Zone.satVal_iff N.zone v).1 hsat).1
  let hAct : {x // x ∈ N.zone.vars} → NNReal := fun x ↦ ⟨v x, hvnn x⟩
  let γ : Config Q := N.configOf hAct
  have hsim : RegionSim M γ γ' := by
    have hpick : ∀ s : {s // s ∈ γ},
        ∃ (t : {t // t ∈ γ'}),
          t.1.1 = s.1.1 ∧
          ((s.1.2 = .inactive ∧ t.1.2 = .inactive) ∨
           ∃ x : {x // x ∈ N.zone.vars},
             s.1.2 = .active (hAct x) ∧
             t.1.2 = .active (hAct' (e x))) := by
      rintro ⟨s, hs⟩
      rcases (ZoneNode.mem_configOf_iff N hAct s).1 hs with ⟨x, rfl⟩ | ⟨q, hq, rfl⟩
      · have ht : ((e x).1.1, ClockVal.active (hAct' (e x))) ∈ γ' :=
          (hmemγ' _).2 (Or.inl ⟨e x, rfl⟩)
        exact ⟨⟨((e x).1.1, .active (hAct' (e x))), ht⟩, heLoc x, Or.inr ⟨x, rfl, rfl⟩⟩
      · have ht : (q, ClockVal.inactive) ∈ γ' := (hmemγ' _).2 (Or.inr ⟨q, hIA hq, rfl⟩)
        exact ⟨⟨(q, .inactive), ht⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
    let f : {s // s ∈ γ} → {t // t ∈ γ'} := fun s ↦ (hpick s).choose
    refine ⟨f, fun s ↦ (hpick s).choose_spec.1, fun s ↦ ?_, fun s₁ s₂ ↦ ?_⟩
    · rcases (hpick s).choose_spec.2 with ⟨hs, hf⟩ | ⟨x, hs, hf⟩
      · rw [hs, hf]; exact ClockRegionEquiv.refl M .inactive
      · rw [hs, hf]
        refine ⟨by simp, ?_, fun x₁ x₂ h1 h2 hx₁ ↦ ?_⟩
        · rw [ClockVal.isBounded_active, ClockVal.isBounded_active]
          exact hreq.2.1 x
        · injection h1 with hx1; injection h2 with hx2; subst hx1; subst hx2
          exact hreq.2.2.1 x hx₁
    · intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hb₁ hb₂
      rcases (hpick s₁).choose_spec.2 with ⟨hs₁, _⟩ | ⟨z₁, hs₁, hf₁⟩
      · rw [hs₁] at hx₁; cases hx₁
      · rcases (hpick s₂).choose_spec.2 with ⟨hs₂, _⟩ | ⟨z₂, hs₂, hf₂⟩
        · rw [hs₂] at hx₂; cases hx₂
        · rw [hs₁] at hx₁; rw [hs₂] at hx₂; rw [hf₁] at hy₁; rw [hf₂] at hy₂
          injection hx₁ with h1; injection hx₂ with h2
          injection hy₁ with h3; injection hy₂ with h4
          subst h1; subst h2; subst h3; subst h4
          exact hreq.2.2.2 z₁ z₂ hb₁ hb₂
  obtain ⟨w₁, hacc₁⟩ := regionSim_acceptsFrom hM hsim
    ((OneATA.acceptsFrom_iff _ _ _).2 ⟨γacc₀', hrun', hfin'⟩)
  rw [OneATA.acceptsFrom_iff] at hacc₁
  rcases hacc₁ with ⟨γacc, hrun₁, hfin₁⟩
  obtain ⟨Nacc, hreach₁, hγacc⟩ :=
    ZoneGraph.complete_aux (ZoneNode.configOf_mem_semantics hsat) hrun₁
  exact ⟨Nacc, hreach₁, (ZoneNode.isAccepting_iff_of_mem hγacc).2 hfin₁⟩

/-- Canonical per-location 1-based index of a variable `x` inside `N.zone.vars`. -/
@[expose] noncomputable def ZoneNode.canonIdx {Q : Type*} (N : ZoneNode Q) (x : ZoneVar Q) : ℕ := by
  classical
  exact 1 + (N.zone.vars.filter (fun y ↦ y.1 = x.1 ∧ y.2 < x.2)).card

/-- Canonical per-location renaming `x ↦ (x.1, N.canonIdx x)`. -/
@[expose] noncomputable def ZoneNode.canonVar {Q : Type*} (N : ZoneNode Q) (x : ZoneVar Q) :
    ZoneVar Q :=
  (x.1, N.canonIdx x)

theorem ZoneNode.canonVar_injOn {Q : Type*} (N : ZoneNode Q) :
    Set.InjOn N.canonVar (N.zone.vars : Set (ZoneVar Q)) := by
  classical
  intro x₁ hx₁ x₂ hx₂ hEq
  have hloc : x₁.1 = x₂.1 := by simpa [ZoneNode.canonVar] using congrArg Prod.fst hEq
  have hcard :
      (N.zone.vars.filter (fun y ↦ y.1 = x₁.1 ∧ y.2 < x₁.2)).card =
      (N.zone.vars.filter (fun y ↦ y.1 = x₂.1 ∧ y.2 < x₂.2)).card := by
    have hidx := congrArg Prod.snd hEq
    simpa [ZoneNode.canonVar, ZoneNode.canonIdx] using hidx
  have h2 : x₁.2 = x₂.2 := by
    rcases lt_trichotomy x₁.2 x₂.2 with hlt | heq | hgt
    · have hss : N.zone.vars.filter (fun y ↦ y.1 = x₁.1 ∧ y.2 < x₁.2) ⊂
          N.zone.vars.filter (fun y ↦ y.1 = x₂.1 ∧ y.2 < x₂.2) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨x₁, Finset.mem_filter.2 ⟨hx₁, hloc, hlt⟩, ?_⟩
          simp
        · intro y hy
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, hloc ▸ hy.2.1, hy.2.2.trans hlt⟩
      exact absurd hcard (Nat.ne_of_lt (Finset.card_lt_card hss))
    · exact heq
    · have hss : N.zone.vars.filter (fun y ↦ y.1 = x₂.1 ∧ y.2 < x₂.2) ⊂
          N.zone.vars.filter (fun y ↦ y.1 = x₁.1 ∧ y.2 < x₁.2) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨x₂, Finset.mem_filter.2 ⟨hx₂, hloc.symm, hgt⟩, ?_⟩
          simp
        · intro y hy
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, hloc.symm ▸ hy.2.1, hy.2.2.trans hgt⟩
      exact absurd hcard.symm (Nat.ne_of_lt (Finset.card_lt_card hss))
  exact Prod.ext hloc h2

/-- Canonicalized variable set `N.zone.vars.image N.canonVar`. -/
@[expose] noncomputable def ZoneNode.canonVars {Q : Type*} (N : ZoneNode Q) :
    Finset (ZoneVar Q) := by
  classical
  exact N.zone.vars.image N.canonVar

/-- Location-preserving bijection between `N.zone.vars` and `N.canonVars`. -/
@[expose] noncomputable def ZoneNode.canonEquiv {Q : Type*} (N : ZoneNode Q) :
    {x // x ∈ N.zone.vars} ≃ {y // y ∈ N.canonVars} :=
  Equiv.ofBijective
    (fun x ↦ ⟨N.canonVar x.1, by classical exact Finset.mem_image_of_mem _ x.2⟩)
    ⟨fun a b h ↦ Subtype.ext (N.canonVar_injOn a.2 b.2 (congrArg Subtype.val h)),
     fun ⟨y, hy⟩ ↦ by
       classical
       rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
       exact ⟨⟨x, hx⟩, rfl⟩⟩

private theorem ZoneNode.canonEquiv_loc {Q : Type*} (N : ZoneNode Q)
    (x : {x // x ∈ N.zone.vars}) : (N.canonEquiv x).1.1 = x.1.1 := rfl

private theorem ZoneNode.canonEquiv_symm_loc {Q : Type*} (N : ZoneNode Q)
    (y : {y // y ∈ N.canonVars}) : (N.canonEquiv.symm y).1.1 = y.1.1 := by
  have h := N.canonEquiv_loc (N.canonEquiv.symm y)
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm

private theorem ZoneNode.canonIdx_le_loc_card {Q : Type*} (N : ZoneNode Q)
    {x : ZoneVar Q} (hx : x ∈ N.zone.vars) :
    N.canonIdx x ≤ by classical exact (N.zone.vars.filter (fun y ↦ y.1 = x.1)).card := by
  classical
  have hsub : N.zone.vars.filter (fun y ↦ y.1 = x.1 ∧ y.2 < x.2) ⊆
      (N.zone.vars.filter (fun y ↦ y.1 = x.1)).erase x := by
    intro y hy
    rw [Finset.mem_filter] at hy
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨hy.1, hy.2.1⟩⟩
    intro hyx
    have hlt := hy.2.2
    rw [hyx] at hlt
    exact lt_irrefl _ hlt
  have hle := Finset.card_le_card hsub
  have hxmem : x ∈ N.zone.vars.filter (fun y ↦ y.1 = x.1) := Finset.mem_filter.2 ⟨hx, rfl⟩
  rw [Finset.card_erase_of_mem hxmem] at hle
  have hpos : 0 < (N.zone.vars.filter (fun y ↦ y.1 = x.1)).card :=
    Finset.card_pos.2 ⟨x, hxmem⟩
  unfold ZoneNode.canonIdx
  omega

/-- Reindex the active variables of a zone node `N` canonically per location into `{1, ..., w_q}`,
preserving the difference graph, inactive set, and concrete configuration semantics. -/
@[expose] noncomputable def ZoneNode.canonicalizeVars {Q : Type*} (N : ZoneNode Q) :
    ZoneNode Q where
  zone :=
    { vars := N.canonVars
      graph := ⟨fun u v ↦
        N.zone.graph.weight (u.map N.canonEquiv.symm) (v.map N.canonEquiv.symm)⟩ }
  inactive := N.inactive

@[simp]
theorem ZoneNode.canonicalizeVars_vars {Q : Type*} (N : ZoneNode Q) :
    N.canonicalizeVars.zone.vars = N.canonVars := rfl

@[simp]
theorem ZoneNode.canonicalizeVars_inactive {Q : Type*} (N : ZoneNode Q) :
    N.canonicalizeVars.inactive = N.inactive := rfl

theorem ZoneNode.canonicalizeVars_satVal_iff {Q : Type*} (N : ZoneNode Q)
    (v' : {y // y ∈ N.canonicalizeVars.zone.vars} → ℝ) :
    N.canonicalizeVars.zone.SatVal v' ↔ N.zone.SatVal (fun x ↦ v' (N.canonEquiv x)) := by
  let v0 : {y // y ∈ N.canonVars} → ℝ := v'
  have heval : ∀ u : Option {x // x ∈ N.zone.vars},
      DistGraph.evalVal v0 (u.map N.canonEquiv) =
      DistGraph.evalVal (fun x ↦ v0 (N.canonEquiv x)) u := by
    intro u
    cases u with
    | none => simp [DistGraph.evalVal_none]
    | some x => simp [DistGraph.evalVal_some]
  rw [Zone.satVal_iff, Zone.satVal_iff, DistGraph.sat_iff, DistGraph.sat_iff]
  constructor
  · rintro ⟨hnn, hsat⟩
    refine ⟨fun x ↦ hnn (N.canonEquiv x), fun u v ↦ ?_⟩
    have h := hsat (u.map N.canonEquiv) (v.map N.canonEquiv)
    change (N.zone.graph.weight ((u.map N.canonEquiv).map N.canonEquiv.symm)
        ((v.map N.canonEquiv).map N.canonEquiv.symm)).Sat
      (DistGraph.evalVal v0 (v.map N.canonEquiv) -
        DistGraph.evalVal v0 (u.map N.canonEquiv)) at h
    simp only [Option.map_map] at h
    have hmap : ∀ w : Option {x // x ∈ N.zone.vars},
        Option.map (N.canonEquiv.symm ∘ N.canonEquiv) w = w := fun w ↦ by
      cases w <;> simp
    rw [hmap u, hmap v, heval u, heval v] at h
    exact h
  · rintro ⟨hnn, hsat⟩
    refine ⟨fun y ↦ ?_, fun u v ↦ ?_⟩
    · let y0 : {y // y ∈ N.canonVars} := y
      have hy : 0 ≤ v0 (N.canonEquiv (N.canonEquiv.symm y0)) := hnn (N.canonEquiv.symm y0)
      rw [Equiv.apply_symm_apply] at hy
      exact hy
    · let u0 : Option {y // y ∈ N.canonVars} := u
      let v0' : Option {y // y ∈ N.canonVars} := v
      have h := hsat (u0.map N.canonEquiv.symm) (v0'.map N.canonEquiv.symm)
      rw [← heval (u0.map N.canonEquiv.symm), ← heval (v0'.map N.canonEquiv.symm)] at h
      simp only [Option.map_map] at h
      have hmap : ∀ w : Option {y // y ∈ N.canonVars},
          Option.map (N.canonEquiv ∘ N.canonEquiv.symm) w = w := fun w ↦ by
        cases w <;> simp
      rw [hmap u0, hmap v0'] at h
      exact h

theorem ZoneNode.canonicalizeVars_semantics {Q : Type*} (N : ZoneNode Q) :
    N.canonicalizeVars.semantics = N.semantics := by
  ext γ
  simp only [mem_semantics_iff, satConfig_iff, canonicalizeVars_inactive]
  constructor
  · rintro ⟨hAct', hsat', hmem⟩
    refine ⟨fun x ↦ hAct' (N.canonEquiv x), (N.canonicalizeVars_satVal_iff _).1 hsat', fun s ↦ ?_⟩
    rw [hmem s]
    constructor
    · rintro (⟨y, rfl⟩ | hIA)
      · exact Or.inl ⟨N.canonEquiv.symm y,
          Prod.ext (N.canonEquiv_symm_loc y).symm
            (congrArg ClockVal.active (congrArg hAct' (Equiv.apply_symm_apply _ y)).symm)⟩
      · exact Or.inr hIA
    · rintro (⟨x, rfl⟩ | hIA)
      · exact Or.inl ⟨N.canonEquiv x, Prod.ext (N.canonEquiv_loc x).symm rfl⟩
      · exact Or.inr hIA
  · rintro ⟨hAct, hsat, hmem⟩
    have hsat' : N.canonicalizeVars.zone.SatVal (fun y ↦ (hAct (N.canonEquiv.symm y) : ℝ)) :=
      (N.canonicalizeVars_satVal_iff (fun y ↦ (hAct (N.canonEquiv.symm y) : ℝ))).2
        (by simpa using hsat)
    refine ⟨fun y ↦ hAct (N.canonEquiv.symm y), hsat', fun s ↦ ?_⟩
    rw [hmem s]
    constructor
    · rintro (⟨x, rfl⟩ | hIA)
      · exact Or.inl ⟨N.canonEquiv x,
          Prod.ext (N.canonEquiv_loc x).symm
            (congrArg ClockVal.active (congrArg hAct (Equiv.symm_apply_apply _ x)).symm)⟩
      · exact Or.inr hIA
    · rintro (⟨y, rfl⟩ | hIA)
      · exact Or.inl ⟨N.canonEquiv.symm y, Prod.ext (N.canonEquiv_symm_loc y).symm rfl⟩
      · exact Or.inr hIA

theorem boundedNodeEntails_canonicalizeVars_implies_iso {Q : Type*} {M : ℕ} {N N' : ZoneNode Q}
    (h : BoundedNodeEntails M N.canonicalizeVars N'.canonicalizeVars) :
    BoundedNodeEntailsIso M N N' := by
  rcases h with ⟨hvars, hIA, hval⟩
  have hvars' : N.canonVars = N'.canonVars := hvars
  let eCast : {y // y ∈ N.canonVars} ≃ {y // y ∈ N'.canonVars} :=
    { toFun := fun y ↦ ⟨y.1, hvars' ▸ y.2⟩
      invFun := fun y ↦ ⟨y.1, hvars'.symm ▸ y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let e : {x // x ∈ N.zone.vars} ≃ {y // y ∈ N'.zone.vars} :=
    (N.canonEquiv.trans eCast).trans N'.canonEquiv.symm
  refine ⟨hIA, e, fun x ↦ ?_, fun v' hv' ↦ ?_⟩
  · have h1 : (N'.canonEquiv (e x)).1.1 = (e x).1.1 := N'.canonEquiv_loc (e x)
    have h2 : N'.canonEquiv (e x) = eCast (N.canonEquiv x) := by
      dsimp only [e]
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [← h1, h2]
    rfl
  · let w' : {y // y ∈ N'.canonicalizeVars.zone.vars} → ℝ :=
      fun y ↦ v' (N'.canonEquiv.symm y)
    have hw' : N'.canonicalizeVars.zone.SatVal w' :=
      (N'.canonicalizeVars_satVal_iff w').2 (by simpa [w'] using hv')
    obtain ⟨w, hw, hreq⟩ := hval w' hw'
    refine ⟨fun x ↦ w (N.canonEquiv x), (N.canonicalizeVars_satVal_iff w).1 hw, ?_⟩
    have hcomp :
        (fun x ↦ v' (e x)) = fun x ↦ w' ⟨(N.canonEquiv x).1, hvars ▸ (N.canonEquiv x).2⟩ := by
      funext x
      rfl
    rw [hcomp]
    refine ⟨fun x ↦ hreq.1 (N.canonEquiv x), fun x ↦ hreq.2.1 (N.canonEquiv x),
      fun x hx ↦ hreq.2.2.1 (N.canonEquiv x) hx,
      fun x y hx hy ↦ hreq.2.2.2 (N.canonEquiv x) (N.canonEquiv y) hx hy⟩

/-- **Variable-count bounded-width termination theorem (per-location width bound)**:
for any finite `Q` and any sequence `seq : ℕ → ZoneNode Q` with at most `k` active variables per
location (`∀ n q, ((seq n).zone.vars.filter (·.1 = q)).card ≤ k`) — without any variable-index
reuse assumption — there exist `m < n` with `BoundedNodeEntailsIso M (seq m) (seq n)` (and hence
`ValNodeEntails M (seq m) (seq n)` and
`BoundedNodeEntails M (seq m).canonicalizeVars (seq n).canonicalizeVars`). -/
theorem boundedWidth_termination_of_loc_card_le {Q : Type*} [Finite Q] (M k : ℕ)
    (seq : ℕ → ZoneNode Q)
    (hbnd : ∀ n q, by classical exact ((seq n).zone.vars.filter (fun y ↦ y.1 = q)).card ≤ k) :
    ∃ m n, m < n ∧
      BoundedNodeEntails M (seq m).canonicalizeVars (seq n).canonicalizeVars ∧
      BoundedNodeEntailsIso M (seq m) (seq n) := by
  classical
  obtain ⟨m, n, hmn, hc⟩ := boundedWidth_termination M k (fun r ↦ (seq r).canonicalizeVars)
    (fun r y hy ↦ by
      rw [ZoneNode.canonicalizeVars_vars, ZoneNode.canonVars, Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact le_trans (ZoneNode.canonIdx_le_loc_card (seq r) hx) (hbnd r x.1))
  exact ⟨m, n, hmn, hc, boundedNodeEntails_canonicalizeVars_implies_iso hc⟩

/-- **Variable-count bounded-width termination theorem (total active-variable bound)**:
for any finite `Q` and any sequence `seq : ℕ → ZoneNode Q` with at most `k` active variables
(`∀ n, (seq n).zone.vars.card ≤ k`) — without any assumption on variable indices `x.2` — there
exist `m < n` with `BoundedNodeEntailsIso M (seq m) (seq n)` (and
`ValNodeEntails M (seq m) (seq n)`). -/
theorem boundedWidth_termination_of_card_le {Q : Type*} [Finite Q] (M k : ℕ)
    (seq : ℕ → ZoneNode Q) (hbnd : ∀ n, (seq n).zone.vars.card ≤ k) :
    ∃ m n, m < n ∧ BoundedNodeEntailsIso M (seq m) (seq n) := by
  classical
  obtain ⟨m, n, hmn, _, hiso⟩ := boundedWidth_termination_of_loc_card_le M k seq
    (fun n q ↦ le_trans (Finset.card_filter_le _ _) (hbnd n))
  exact ⟨m, n, hmn, hiso⟩

end Papers.arxiv_2501_17576
