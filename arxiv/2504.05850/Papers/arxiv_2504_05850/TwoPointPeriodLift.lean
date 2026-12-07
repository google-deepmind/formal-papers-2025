module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.TwoPointSphereDuality

/-!
# Spin-0 Closed Period Lifts for Two-Point Functions

Section 5 of `arXiv:2504.05850v2` (`gft2.tex:650--686`): closing a two-point graph $G$ with
spin tensor $\sigma \in \Pi_1^I$ into the spin-0 period graph $G \cup g^{\sigma^0}
Q_{\nu_{01}}^{\sigma^1}$ (`\label{PGpi1}`), dual-period representation $P_{G,\pi} =
P_{G_{\hat\pi}}$ (`\label{PGpihat}`), spin-0 period expansion (`\label{AGPhat}`), real/rational
graph-algebra lift consistency, and explicit small-spin dual lifts (`\label{ex2pta}`).

## Main declarations

* `closeTwoPointSpinGraph`, `scalingWeight_onePointGraph_closeTwoPointSpinGraph`,
  `onePointIntegral_closeTwoPointSpinGraph_eq_sum`.
* `twoPointCoeff_eq_closedPeriod`, `twoPointIntegral_eq_sum_closedPeriod`.
* `twoPointDualLiftReal`, `twoPointIntegral_eq_dualLift1`.
* `dualLiftEval1_fin1_eq`, `dualLiftEval1_fin2_pPair_eq`, `dualLiftEval1_fin2_pSing_eq`,
  `dualLiftEval1_fin3_p12_3_eq`, `dualLiftEval1_fin3_pSing3_eq`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 5
(`\label{PGpi1}`, `\label{PGpihat}`, `\label{AGPhat}`, `\label{ex2pta}`, lines 650--686).

## Formalization notes

None (uses the repaired closing weight `nu01` from `TwoPointSphereDuality`).
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Metric Set ProbabilityTheory
open scoped RealInnerProductSpace Topology Matrix

/-! ### Spin-0 closed period graphs $G \cup g^{\sigma^0} Q_{\nu_{01}}^{\sigma^1}$ -/

/-- Partition indices paired by `σ` (`i < σ.pair i` under `Fintype.equivFin I`). -/
noncomputable def stabPairSet {I : Type*} [Fintype I] (σ : PairPartition1 I) :
    Finset I :=
  Finset.univ.filter fun i : I ↦ Fintype.equivFin I i < Fintype.equivFin I (σ.pair i)

/-- Partition indices fixed by `σ` (`σ.pair i = i`). -/
noncomputable def stabSingSet {I : Type*} [Fintype I] [DecidableEq I]
    (σ : PairPartition1 I) : Finset I :=
  Finset.univ.filter fun i : I ↦ σ.pair i = i

private noncomputable def stabSingEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (σ : PairPartition1 I) : Fin (stabSingSet σ).card ≃ stabSingSet σ :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (stabSingSet σ))).symm

private noncomputable def stabWiringEquiv {I C : Type*} [Fintype I] [DecidableEq I]
    (σ : PairPartition1 I) :
    (I ⊕ stabSingSet σ) ⊕ (C × Bool) ≃
      Fin 0 ⊕ ((C ⊕ stabPairSet σ ⊕ stabSingSet σ) × Bool) :=
  let eI := Fintype.equivFin I
  let S := stabPairSet σ
  let F := stabSingSet σ
  have hinv : ∀ i, σ.pair (σ.pair i) = i := σ.apply_apply
  have hS_pair : ∀ i : I, i ∉ S → i ∉ F → σ.pair i ∈ S := fun i hiS hiF ↦ by
    have hne : σ.pair i ≠ i := by simpa [F, stabSingSet] using hiF
    simp only [S, stabPairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiS ⊢
    rw [hinv i]
    exact lt_of_le_of_ne (not_lt.mp hiS) fun h ↦ hne (eI.injective h)
  have hS_not : ∀ p : S, σ.pair p.1 ∉ S := fun p h ↦ by
    have hp := (Finset.mem_filter.mp p.2).2
    have hMp := (Finset.mem_filter.mp h).2
    rw [hinv p.1] at hMp
    exact lt_irrefl _ (hp.trans hMp)
  have hS_notF : ∀ p : S, σ.pair p.1 ∉ F := fun p h ↦ by
    have hp := (Finset.mem_filter.mp p.2).2
    have hMp : σ.pair (σ.pair p.1) = σ.pair p.1 := (Finset.mem_filter.mp h).2
    rw [hinv p.1] at hMp
    rw [← hMp] at hp
    exact lt_irrefl _ hp
  have hSF : ∀ p : S, p.1 ∉ F := fun p h ↦ by
    have hp := (Finset.mem_filter.mp p.2).2
    have hF : σ.pair p.1 = p.1 := (Finset.mem_filter.mp h).2
    rw [hF] at hp
    exact lt_irrefl _ hp
  { toFun := fun s ↦ match s with
      | Sum.inl (Sum.inl i) =>
        if hS : i ∈ S then Sum.inr (Sum.inr (Sum.inl ⟨i, hS⟩), false)
        else if hF : i ∈ F then Sum.inr (Sum.inr (Sum.inr ⟨i, hF⟩), false)
        else Sum.inr (Sum.inr (Sum.inl ⟨σ.pair i, hS_pair i hS hF⟩), true)
      | Sum.inl (Sum.inr q) => Sum.inr (Sum.inr (Sum.inr q), true)
      | Sum.inr (c, b) => Sum.inr (Sum.inl c, b)
    invFun := fun t ↦ match t with
      | Sum.inr (Sum.inl c, b) => Sum.inr (c, b)
      | Sum.inr (Sum.inr (Sum.inl p), false) => Sum.inl (Sum.inl p.1)
      | Sum.inr (Sum.inr (Sum.inl p), true) => Sum.inl (Sum.inl (σ.pair p.1))
      | Sum.inr (Sum.inr (Sum.inr q), false) => Sum.inl (Sum.inl q.1)
      | Sum.inr (Sum.inr (Sum.inr q), true) => Sum.inl (Sum.inr q)
      | Sum.inl j => Fin.elim0 j
    left_inv := fun s ↦ match s with
      | Sum.inl (Sum.inl i) => by
        dsimp only
        by_cases hS : i ∈ S
        · simp [hS]
        · by_cases hF : i ∈ F
          · simp [hS, hF]
          · simp [hS, hF, hinv i]
      | Sum.inl (Sum.inr q) => rfl
      | Sum.inr (c, b) => rfl
    right_inv := fun t ↦ match t with
      | Sum.inr (Sum.inl c, b) => rfl
      | Sum.inr (Sum.inr (Sum.inl p), false) => by
        dsimp only
        rw [dite_eq_left p.2]
      | Sum.inr (Sum.inr (Sum.inl p), true) => by
        dsimp only
        rw [dite_eq_right (hS_not p), dite_eq_right (hS_notF p)]
        simp [hinv p.1]
      | Sum.inr (Sum.inr (Sum.inr q), false) => by
        have hqS : q.1 ∉ S := fun hs ↦ hSF ⟨q.1, hs⟩ q.2
        dsimp only
        rw [dite_eq_right hqS, dite_eq_left q.2]
      | Sum.inr (Sum.inr (Sum.inr q), true) => rfl
      | Sum.inl j => Fin.elim0 j }

/-- Closed spin-0 period graph $G \cup g^{\sigma^0} Q_{\nu_{01}}^{\sigma^1}$ (`\label{PGpi1}`,
`\label{PGpihat}`, `gft2.tex:652--661`). -/
noncomputable def closeTwoPointSpinGraph {Vint E I C : Type*} (D : ℕ) [Fintype Vint]
    [Fintype E] [Fintype I] [DecidableEq I]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) (σ : PairPartition1 I) :
    PeriodSpinGraph (Fin 2 ⊕ Vint) (Option E) (Fin 0)
      (C ⊕ stabPairSet σ ⊕ stabSingSet σ) where
  edge := Option.elim'
    ⟨Sum.inl 0, Sum.inl 1, nu01 D (scalingWeight D G), .numerator, (stabSingSet σ).card⟩
    G.edge
  wiring :=
    let eSing := stabSingEquiv σ
    let eOpt : (Σ e : Option E, Fin ((Option.elim'
        ⟨Sum.inl 0, Sum.inl 1, nu01 D (scalingWeight D G), .numerator, (stabSingSet σ).card⟩
        G.edge e).spin)) ≃ (I ⊕ stabSingSet σ) ⊕ (C × Bool) :=
      { toFun := fun ⟨e, j⟩ ↦ match e with
          | none => Sum.inl (Sum.inr (eSing j))
          | some e' => match G.wiring ⟨e', j⟩ with
            | Sum.inl i => Sum.inl (Sum.inl i)
            | Sum.inr cb => Sum.inr cb
        invFun := fun s ↦ match s with
          | Sum.inl (Sum.inl i) =>
            ⟨some (G.wiring.symm (Sum.inl i)).1, (G.wiring.symm (Sum.inl i)).2⟩
          | Sum.inl (Sum.inr q) => ⟨none, eSing.symm q⟩
          | Sum.inr cb =>
            ⟨some (G.wiring.symm (Sum.inr cb)).1, (G.wiring.symm (Sum.inr cb)).2⟩
        left_inv := fun ⟨e, j⟩ ↦ match e with
          | none => congrArg (Sigma.mk none) (eSing.symm_apply_apply j)
          | some e' => by
            cases h : G.wiring ⟨e', j⟩ with
            | inl i =>
              have hp : G.wiring.symm (Sum.inl i) = ⟨e', j⟩ := by
                rw [← h, G.wiring.symm_apply_apply]
              dsimp only
              rw [h]
              exact congrArg (fun p : Σ e : E, Fin (G.edge e).spin ↦
                (⟨some p.1, p.2⟩ : Σ e : Option E, Fin ((Option.elim'
                  ⟨Sum.inl 0, Sum.inl 1, nu01 D (scalingWeight D G), .numerator,
                    (stabSingSet σ).card⟩ G.edge) e).spin)) hp
            | inr cb =>
              have hp : G.wiring.symm (Sum.inr cb) = ⟨e', j⟩ := by
                rw [← h, G.wiring.symm_apply_apply]
              dsimp only
              rw [h]
              exact congrArg (fun p : Σ e : E, Fin (G.edge e).spin ↦
                (⟨some p.1, p.2⟩ : Σ e : Option E, Fin ((Option.elim'
                  ⟨Sum.inl 0, Sum.inl 1, nu01 D (scalingWeight D G), .numerator,
                    (stabSingSet σ).card⟩ G.edge) e).spin)) hp
        right_inv := fun s ↦ match s with
          | Sum.inl (Sum.inl i) => by simp
          | Sum.inl (Sum.inr q) => by simp
          | Sum.inr cb => by simp }
    eOpt.trans (stabWiringEquiv σ)

private lemma closeTwoPointSpinGraph_wiring_some {Vint E I C : Type*} (D : ℕ) [Fintype Vint]
    [Fintype E] [Fintype I] [DecidableEq I]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) (σ : PairPartition1 I)
    (e : E) (j : Fin (G.edge e).spin) :
    (closeTwoPointSpinGraph D G σ).wiring ⟨some e, j⟩ =
      stabWiringEquiv σ (match G.wiring ⟨e, j⟩ with
        | Sum.inl i => Sum.inl (Sum.inl i)
        | Sum.inr cb => Sum.inr cb) := rfl

private lemma closeTwoPointSpinGraph_wiring_none {Vint E I C : Type*} (D : ℕ) [Fintype Vint]
    [Fintype E] [Fintype I] [DecidableEq I]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) (σ : PairPartition1 I)
    (j : Fin (stabSingSet σ).card) :
    (closeTwoPointSpinGraph D G σ).wiring ⟨none, j⟩ =
      Sum.inr (Sum.inr (Sum.inr (stabSingEquiv σ j)), true) := rfl

private lemma edgePropagator_cast_eq {kind : PropagatorKind} {D : ℕ} {w : ℝ} {k₁ k₂ : ℕ}
    (hk : k₁ = k₂) (α₁ : Fin k₁ → Fin D) (α₂ : Fin k₂ → Fin D)
    (hα : ∀ (j₁ : Fin k₁) (j₂ : Fin k₂), j₁.1 = j₂.1 → α₁ j₁ = α₂ j₂)
    (x y : EuclideanSpace ℝ (Fin D)) :
    edgePropagator kind D w α₁ x y = edgePropagator kind D w α₂ x y := by
  subst hk
  exact congrArg (fun idx ↦ edgePropagator kind D w idx x y) (funext fun j ↦ hα j j rfl)

private lemma closeTwoPointSpinGraph_wiring_some_cast {Vint E I C : Type*} (D : ℕ) [Fintype Vint]
    [Fintype E] [Fintype I] [DecidableEq I]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) (σ : PairPartition1 I) (e : E)
    (j₁ : Fin ((closeTwoPointSpinGraph D G σ).edge (some e)).spin)
    (j₂ : Fin (G.edge e).spin) (h : j₁.1 = j₂.1) :
    (closeTwoPointSpinGraph D G σ).wiring ⟨some e, j₁⟩ =
      (closeTwoPointSpinGraph D G σ).wiring ⟨some e, j₂⟩ := by
  have hspin : ((closeTwoPointSpinGraph D G σ).edge (some e)).spin = (G.edge e).spin := by
    dsimp only [closeTwoPointSpinGraph, Option.elim']
  have hmk : (⟨some e, j₁⟩ :
      Σ e' : Option E, Fin ((closeTwoPointSpinGraph D G σ).edge e').spin) =
      ⟨some e, j₂⟩ := by
    refine Sigma.ext rfl ?_
    have hfun : ∀ (k : ℕ) (hk : k = (G.edge e).spin) (a : Fin k) (b : Fin (G.edge e).spin),
        a.1 = b.1 → HEq a b := fun k hk a b hab ↦ by subst hk; exact heq_of_eq (Fin.ext hab)
    exact hfun _ hspin j₁ j₂ h
  rw [hmk]

/-- The closed spin-0 graph `closeTwoPointSpinGraph D G σ` has scaling weight `0` (`\label{nu01}`,
`gft2.tex:655`). -/
theorem scalingWeight_onePointGraph_closeTwoPointSpinGraph {Vint E I C : Type*} (D : ℕ)
    [Fintype Vint] [DecidableEq Vint] [Fintype E] [Fintype I] [DecidableEq I]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) (σ : PairPartition1 I) :
    scalingWeight D (onePointGraph (closeTwoPointSpinGraph D G σ) (Sum.inl 0)) = 0 := by
  have hcard : Fintype.card {v : Fin 2 ⊕ Vint // v ≠ Sum.inl 0} = Fintype.card Vint + 1 := by
    let e : {v : Fin 2 ⊕ Vint // v ≠ Sum.inl 0} ≃ Option Vint :=
      { toFun := fun ⟨v, hv⟩ ↦ match v with
          | Sum.inl 0 => False.elim (hv rfl)
          | Sum.inl 1 => none
          | Sum.inr w => some w
        invFun := fun o ↦ match o with
          | none => ⟨Sum.inl 1, by simp⟩
          | some w => ⟨Sum.inr w, by simp⟩
        left_inv := by
          rintro ⟨v, hv⟩
          match v with
          | Sum.inl 0 => exact False.elim (hv rfl)
          | Sum.inl 1 => rfl
          | Sum.inr w => rfl
        right_inv := by rintro (_ | w) <;> rfl }
    rw [Fintype.card_congr e, Fintype.card_option]
  have hesum : (∑ e : Option E,
      ((onePointGraph (closeTwoPointSpinGraph D G σ) (Sum.inl 0)).edge e).weight) =
      nu01 D (scalingWeight D G) + ∑ e : E, (G.edge e).weight := by
    rw [Fintype.sum_option, onePointGraph_def]
    dsimp only [closeTwoPointSpinGraph, Option.elim']
  rw [scalingWeight_def, hesum, hcard, scalingWeight_def, nu01_def]
  push_cast; ring

private lemma feynmanIntegral_closeTwoPointSpinGraph_at_sphere {Vint E I C : Type*} {D : ℕ}
    [Fintype Vint] [DecidableEq Vint] [Fintype E] [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 2) Vint E I C)
    (σ : PairPartition1 I) (u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1)
    (hint : ∀ β : I → Fin D,
      Integrable (feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] β)) :
    feynmanIntegral D (promoteVertex (closeTwoPointSpinGraph D G σ) (Sum.inl 0) (Sum.inl 1))
        ![0, (u : EuclideanSpace ℝ (Fin D))] Fin.elim0 =
      ∑ α : I → Fin D, twoPointIntegral D G 0 (u : EuclideanSpace ℝ (Fin D)) α *
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) σ α := by
  let Gσ := closeTwoPointSpinGraph D G σ
  let Pσ := promoteVertex Gσ (Sum.inl 0) (Sum.inl 1)
  let V' := {v : Fin 2 ⊕ Vint // v ≠ Sum.inl 0 ∧ v ≠ Sum.inl 1}
  let eV : Vint ≃ V' :=
    { toFun := fun v ↦ ⟨Sum.inr v, by simp, by simp⟩
      invFun := fun ⟨v, hv⟩ ↦ match v with
        | Sum.inl 0 => False.elim (hv.1 rfl)
        | Sum.inl 1 => False.elim (hv.2 rfl)
        | Sum.inr w => w
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨v, hv⟩
        match v with
        | Sum.inl 0 => exact False.elim (hv.1 rfl)
        | Sum.inl 1 => exact False.elim (hv.2 rfl)
        | Sum.inr w => rfl }
  let ePi := MeasurableEquiv.arrowCongr' eV (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin D)))
  have hp_pres : MeasurePreserving ePi.symm volume volume :=
    volume_preserving_arrowCongr' eV.symm (MeasurableEquiv.refl _) (MeasurePreserving.id _)
  let S := stabPairSet σ
  let F := stabSingSet σ
  have hS_part : ∀ i : I, i ∈ S ∨ i ∈ F ∨ σ.pair i ∈ S := fun i ↦ by
    by_cases hS : i ∈ S
    · exact Or.inl hS
    · by_cases hF : i ∈ F
      · exact Or.inr (Or.inl hF)
      · right; right
        have hne : σ.pair i ≠ i := by simpa [F, stabSingSet] using hF
        simp only [S, stabPairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        rw [σ.apply_apply i]
        exact lt_of_le_of_ne (not_lt.mp hS) fun h ↦ hne ((Fintype.equivFin I).injective h)
  have hS_not : ∀ p : S, σ.pair p.1 ∉ S := fun p h ↦ by
    have hp := (Finset.mem_filter.mp p.2).2
    have hMp := (Finset.mem_filter.mp h).2
    rw [σ.apply_apply p.1] at hMp
    exact lt_irrefl _ (hp.trans hMp)
  have hSF : ∀ p : S, p.1 ∉ F := fun p h ↦ by
    have hp := (Finset.mem_filter.mp p.2).2
    have hF : σ.pair p.1 = p.1 := (Finset.mem_filter.mp h).2
    rw [hF] at hp
    exact lt_irrefl _ hp
  have hS_notF : ∀ p : S, σ.pair p.1 ∉ F := fun p h ↦ by
    have hp := (Finset.mem_filter.mp p.2).2
    have hMp : σ.pair (σ.pair p.1) = σ.pair p.1 := (Finset.mem_filter.mp h).2
    rw [σ.apply_apply p.1] at hMp
    rw [← hMp] at hp
    exact lt_irrefl _ hp
  have hint_expand : ∀ x : V' → EuclideanSpace ℝ (Fin D),
      feynmanIntegrand D Pσ ![0, (u : EuclideanSpace ℝ (Fin D))] Fin.elim0 x =
        ∑ α : I → Fin D,
          feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] α (ePi.symm x) *
            pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) σ α := fun x ↦ by
    let E' := {α : I → Fin D // ∀ i : I, α (σ.pair i) = α i}
    let e_idx : (S → Fin D) × (F → Fin D) ≃ E' :=
      { toFun := fun ⟨gS, gF⟩ ↦ ⟨fun i ↦
          if hS : i ∈ S then gS ⟨i, hS⟩
          else if hF : i ∈ F then gF ⟨i, hF⟩
          else gS ⟨σ.pair i, (hS_part i).resolve_left hS |>.resolve_left hF⟩, fun i ↦ by
            dsimp only
            by_cases hS : i ∈ S
            · have hMS := hS_not ⟨i, hS⟩
              have hMF := hS_notF ⟨i, hS⟩
              rw [dite_eq_right hMS, dite_eq_right hMF, dite_eq_left hS]
              exact congrArg gS (Subtype.ext (σ.apply_apply i))
            · by_cases hF : i ∈ F
              · have hi_eq : σ.pair i = i := (Finset.mem_filter.mp hF).2
                have hMS : σ.pair i ∉ S := by rw [hi_eq]; exact hS
                have hMF : σ.pair i ∈ F := by rw [hi_eq]; exact hF
                rw [dite_eq_right hMS, dite_eq_left hMF, dite_eq_right hS, dite_eq_left hF]
                exact congrArg gF (Subtype.ext hi_eq)
              · have hMS := (hS_part i).resolve_left hS |>.resolve_left hF
                rw [dite_eq_left hMS, dite_eq_right hS, dite_eq_right hF]⟩
        invFun := fun α ↦ (fun p ↦ α.1 p.1, fun q ↦ α.1 q.1)
        left_inv := fun ⟨gS, gF⟩ ↦ Prod.ext
          (funext fun ⟨p, hp⟩ ↦ dite_eq_left hp)
          (funext fun ⟨q, hq⟩ ↦ by
            have hqS : q ∉ S := fun hs ↦ hSF ⟨q, hs⟩ hq
            dsimp only; rw [dite_eq_right hqS, dite_eq_left hq])
        right_inv := fun ⟨α, hα⟩ ↦ Subtype.ext (funext fun i ↦ by
          dsimp only
          by_cases hS : i ∈ S
          · rw [dite_eq_left hS]
          · by_cases hF : i ∈ F
            · rw [dite_eq_right hS, dite_eq_left hF]
            · rw [dite_eq_right hS, dite_eq_right hF]; exact hα i) }
    rw [feynmanIntegrand_def]
    have hsplit_c : (∑ γ : C ⊕ S ⊕ F → Fin D,
        ∏ e : Option E, edgePropagator (Pσ.edge e).kind D (Pσ.edge e).weight
          (edgeSpinIndices Pσ Fin.elim0 γ e)
          (Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] x (Pσ.edge e).src)
          (Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] x (Pσ.edge e).dst)) =
        ∑ p : (C → Fin D) × ((S → Fin D) × (F → Fin D)),
          (∏ e : E, edgePropagator (G.edge e).kind D (G.edge e).weight
            (edgeSpinIndices G (e_idx p.2).1 p.1 e)
            (Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] (ePi.symm x) (G.edge e).src)
            (Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] (ePi.symm x) (G.edge e).dst)) *
          ∏ q : F, (u : EuclideanSpace ℝ (Fin D)) (p.2.2 q) := by
      let eC : (C ⊕ S ⊕ F → Fin D) ≃ (C → Fin D) × ((S → Fin D) × (F → Fin D)) :=
        { toFun := fun γ ↦ (fun c ↦ γ (Sum.inl c),
            (fun s ↦ γ (Sum.inr (Sum.inl s)), fun f ↦ γ (Sum.inr (Sum.inr f))))
          invFun := fun ⟨γC, γS, γF⟩ ↦ Sum.elim γC (Sum.elim γS γF)
          left_inv := fun γ ↦ funext fun z ↦ match z with
            | Sum.inl c => rfl
            | Sum.inr (Sum.inl s) => rfl
            | Sum.inr (Sum.inr f) => rfl
          right_inv := fun ⟨γC, γS, γF⟩ ↦ rfl }
      rw [← eC.sum_comp]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Fintype.prod_option]
      dsimp only [Pσ]
      simp_rw [edgePropagator_promoteVertex]
      rw [mul_comm]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ ↦ ?_) ?_
      · have hmap : ∀ v : Fin 2 ⊕ Vint, Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] x
            (if h₀ : v = Sum.inl 0 then Sum.inl 0
             else if h₁ : v = Sum.inl 1 then Sum.inl 1
             else Sum.inr ⟨v, ⟨h₀, h₁⟩⟩) =
            Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] (ePi.symm x) v := fun v ↦ match v with
          | Sum.inl 0 => by simp
          | Sum.inl 1 => by simp
          | Sum.inr w => by simp only [Sum.elim_inr]; rfl
        have he_src : Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] x
            (if h₀ : (Gσ.edge (some e)).src = Sum.inl 0 then Sum.inl 0
             else if h₁ : (Gσ.edge (some e)).src = Sum.inl 1 then Sum.inl 1
             else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩) =
            Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] (ePi.symm x) (G.edge e).src := by
          dsimp only [Gσ, closeTwoPointSpinGraph, Option.elim']
          exact hmap (G.edge e).src
        have he_dst : Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] x
            (if h₀ : (Gσ.edge (some e)).dst = Sum.inl 0 then Sum.inl 0
             else if h₁ : (Gσ.edge (some e)).dst = Sum.inl 1 then Sum.inl 1
             else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩) =
            Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] (ePi.symm x) (G.edge e).dst := by
          dsimp only [Gσ, closeTwoPointSpinGraph, Option.elim']
          exact hmap (G.edge e).dst
        rw [he_src, he_dst]
        have hkind : (Gσ.edge (some e)).kind = (G.edge e).kind := by
          dsimp only [Gσ, closeTwoPointSpinGraph, Option.elim']
        have hwt : (Gσ.edge (some e)).weight = (G.edge e).weight := by
          dsimp only [Gσ, closeTwoPointSpinGraph, Option.elim']
        have hsp : (Gσ.edge (some e)).spin = (G.edge e).spin := by
          dsimp only [Gσ, closeTwoPointSpinGraph, Option.elim']
        rw [hkind, hwt]
        refine edgePropagator_cast_eq hsp _ _ (fun j₁ j₂ hj ↦ ?_) _ _
        dsimp only [Gσ]
        rw [closeTwoPointSpinGraph_wiring_some_cast D G σ e j₁ j₂ hj,
          closeTwoPointSpinGraph_wiring_some, edgeSpinIndices_def]
        cases hw : G.wiring ⟨e, j₂⟩ with
        | inl i =>
          dsimp only [stabWiringEquiv, e_idx, eC]
          by_cases hS : i ∈ stabPairSet σ
          · simp [S, hS]
          · by_cases hF : i ∈ stabSingSet σ
            · have hqS : i ∉ S := hS
              simp [S, F, hqS, hF]
            · have hqS : i ∉ S := hS
              have hqF : i ∉ F := hF
              simp [S, F, hqS, hqF]
        | inr cb =>
          cases cb with
          | mk c b => simp [stabWiringEquiv, eC]
      · have hsrc : Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] x
            (if h₀ : (Gσ.edge none).src = Sum.inl 0 then Sum.inl 0
             else if h₁ : (Gσ.edge none).src = Sum.inl 1 then Sum.inl 1
             else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩) = 0 := by
          dsimp only [Gσ, closeTwoPointSpinGraph, Option.elim']; simp
        have hdst : Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] x
            (if h₀ : (Gσ.edge none).dst = Sum.inl 0 then Sum.inl 0
             else if h₁ : (Gσ.edge none).dst = Sum.inl 1 then Sum.inl 1
             else Sum.inr ⟨_, ⟨h₀, h₁⟩⟩) = (u : EuclideanSpace ℝ (Fin D)) := by
          dsimp only [Gσ, closeTwoPointSpinGraph, Option.elim']; simp
        rw [hsrc, hdst]
        have hu1 : ‖(u : EuclideanSpace ℝ (Fin D))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
        have hne : (0 : EuclideanSpace ℝ (Fin D)) ≠ (u : EuclideanSpace ℝ (Fin D)) := by
          intro h; rw [← h, norm_zero] at hu1; exact zero_ne_one hu1
        change edgePropagator (.numerator) D (nu01 D (scalingWeight D G)) _
          0 (u : EuclideanSpace ℝ (Fin D)) = _
        rw [edgePropagator_numerator, numPropagator_of_ne _ _ _ hne,
          sub_zero, hu1, Real.one_rpow, mul_one]
        change (∏ j : Fin F.card,
            ((u : EuclideanSpace ℝ (Fin D))
              (match (closeTwoPointSpinGraph D G σ).wiring ⟨none, j⟩ with
               | Sum.inl i => Fin.elim0 i
               | Sum.inr (c, _) => γ c) - 0)) = _
        let eSing : Fin F.card ≃ F := stabSingEquiv σ
        rw [← eSing.prod_comp]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [closeTwoPointSpinGraph_wiring_none, sub_zero]
        rfl
    have hq_eq : ∀ p2 : (S → Fin D) × (F → Fin D),
        (∏ q : F, (u : EuclideanSpace ℝ (Fin D)) (p2.2 q)) =
          ∏ q : F, (u : EuclideanSpace ℝ (Fin D)) ((e_idx p2).1 q.1) := fun p2 ↦
      Finset.prod_congr rfl fun q _ ↦ by
        have h1 : (e_idx.symm (e_idx p2)).2 q = p2.2 q :=
          congrFun (congrArg Prod.snd (e_idx.left_inv p2)) q
        exact congrArg (fun k ↦ (u : EuclideanSpace ℝ (Fin D)) k) h1.symm
    rw [hsplit_c, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hq_eq]
    rw [Equiv.sum_comp e_idx (fun α' : E' ↦
      (∑ γC : C → Fin D, ∏ e : E, edgePropagator (G.edge e).kind D (G.edge e).weight
        (edgeSpinIndices G α'.1 γC e)
        (Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] (ePi.symm x) (G.edge e).src)
        (Sum.elim ![0, (u : EuclideanSpace ℝ (Fin D))] (ePi.symm x) (G.edge e).dst)) *
      ∏ q : F, (u : EuclideanSpace ℝ (Fin D)) (α'.1 q.1))]
    have hrhs : (∑ α : I → Fin D,
          feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] α (ePi.symm x) *
            pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) σ α) =
        ∑ α ∈ Finset.univ.filter (fun α : I → Fin D ↦ ∀ i : I, α (σ.pair i) = α i),
          feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] α (ePi.symm x) *
            ∏ q ∈ Finset.univ.filter (fun i : I ↦ σ.pair i = i),
              (u : EuclideanSpace ℝ (Fin D)) (α q) := by
      have hite : ∀ α : I → Fin D,
          feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] α (ePi.symm x) *
            pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) σ α =
          if ∀ i : I, α (σ.pair i) = α i then
            feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] α (ePi.symm x) *
              ∏ q ∈ Finset.univ.filter (fun i : I ↦ σ.pair i = i),
                (u : EuclideanSpace ℝ (Fin D)) (α q)
          else 0 := fun α ↦ by
        rw [pairTensor1_def, pairTensor_eq_ite]
        split_ifs with h
        · rw [one_mul]
        · simp
      simp_rw [hite, ← Finset.sum_filter]
    rw [hrhs]
    refine Finset.sum_bij (fun α _ ↦ α.1)
      (fun α _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun α hα ↦ ⟨⟨α, (Finset.mem_filter.mp hα).2⟩, Finset.mem_univ _, rfl⟩)
      fun α _ ↦ ?_
    rw [feynmanIntegrand_def]
    congr 1
    exact Finset.prod_coe_sort F fun q ↦ (u : EuclideanSpace ℝ (Fin D)) (α.1 q)
  dsimp only [V', Pσ, Gσ] at hint_expand
  rw [feynmanIntegral_def, Fintype.card_congr eV.symm]
  simp_rw [hint_expand]
  have hint_alpha : ∀ α : I → Fin D, Integrable (fun x : V' → EuclideanSpace ℝ (Fin D) ↦
      feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] α (ePi.symm x) *
        pairTensor1 ℝ (u : EuclideanSpace ℝ (Fin D)) σ α) volume := fun α ↦ by
    have hcomp : Integrable (fun x : V' → EuclideanSpace ℝ (Fin D) ↦
        feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] α (ePi.symm x)) volume :=
      (hp_pres.integrable_comp_emb ePi.symm.measurableEmbedding).mpr (hint α)
    exact hcomp.mul_const _
  dsimp only [V'] at hint_alpha
  rw [MeasureTheory.integral_finsetSum Finset.univ fun α _ ↦ hint_alpha α, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_mul_const, twoPointIntegral_def, feynmanIntegral_def, hp_pres.integral_comp']
  ring

private lemma twoPoint_pairTensor1_dot_eq_of_sphere {Vint E I C : Type*} {D : ℕ}
    [Fintype Vint] [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) {u₁ u₂ : EuclideanSpace ℝ (Fin D)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hint : ∀ β : I → Fin D, Integrable (feynmanIntegrand D G ![0, u₁] β))
    (σ : PairPartition1 I) :
    (∑ α : I → Fin D, twoPointIntegral D G 0 u₁ α * pairTensor1 ℝ u₁ σ α) =
      ∑ α : I → Fin D, twoPointIntegral D G 0 u₂ α * pairTensor1 ℝ u₂ σ α := by
  let U := householderEquiv u₁ u₂
  have hUu : U u₁ = u₂ := householderEquiv_apply u₁ u₂ hu₁ hu₂
  have hcov : ∀ α : I → Fin D, twoPointIntegral D G 0 u₂ α =
      ∑ β : I → Fin D, (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
        twoPointIntegral D G 0 u₁ β := fun α ↦ by
    have hvec : (![0, u₂] : Fin 2 → EuclideanSpace ℝ (Fin D)) = fun j ↦ U (![0, u₁] j) := by
      ext j μ; fin_cases j
      · simp
      · change u₂ μ = (U u₁) μ; rw [hUu]
    simp_rw [twoPointIntegral_def]
    rw [hvec, feynmanIntegral_comp_linearIsometryEquiv U G ![0, u₁] hint α]
  have hten : ∀ α : I → Fin D, pairTensor1 ℝ u₂ σ α =
      ∑ β : I → Fin D, (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
        pairTensor1 ℝ u₁ σ β := fun α ↦ by
    rw [← hUu]; exact pairTensor1_linearIsometryEquiv U u₁ σ α
  have horth_col : ∀ b₁ b₂ : Fin D,
      (∑ a : Fin D, U (EuclideanSpace.single b₁ (1 : ℝ)) a *
        U (EuclideanSpace.single b₂ (1 : ℝ)) a) = if b₁ = b₂ then 1 else 0 := fun b₁ b₂ ↦ by
    have h1 : ⟪U (EuclideanSpace.single b₁ (1 : ℝ)), U (EuclideanSpace.single b₂ (1 : ℝ))⟫ =
        ∑ a : Fin D, U (EuclideanSpace.single b₁ (1 : ℝ)) a *
          U (EuclideanSpace.single b₂ (1 : ℝ)) a := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [← h1, U.inner_map_map, EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]
  symm
  simp_rw [hcov, hten, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
  rw [Finset.sum_comm]
  have hβ : ∀ β₂ : I → Fin D, (∑ α : I → Fin D,
      (∏ i : I, U (EuclideanSpace.single (β₁ i) (1 : ℝ)) (α i)) *
        twoPointIntegral D G 0 u₁ β₁ *
        ((∏ i : I, U (EuclideanSpace.single (β₂ i) (1 : ℝ)) (α i)) *
          pairTensor1 ℝ u₁ σ β₂)) =
      (if β₁ = β₂ then 1 else 0) *
        (twoPointIntegral D G 0 u₁ β₁ * pairTensor1 ℝ u₁ σ β₂) := fun β₂ ↦ by
    have hfac : (∑ α : I → Fin D,
        (∏ i : I, U (EuclideanSpace.single (β₁ i) (1 : ℝ)) (α i)) *
          twoPointIntegral D G 0 u₁ β₁ *
          ((∏ i : I, U (EuclideanSpace.single (β₂ i) (1 : ℝ)) (α i)) *
            pairTensor1 ℝ u₁ σ β₂)) =
        (∑ α : I → Fin D, ∏ i : I,
          U (EuclideanSpace.single (β₁ i) (1 : ℝ)) (α i) *
            U (EuclideanSpace.single (β₂ i) (1 : ℝ)) (α i)) *
          (twoPointIntegral D G 0 u₁ β₁ * pairTensor1 ℝ u₁ σ β₂) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.prod_mul_distrib]; ring
    rw [hfac]; congr 1
    rw [← Fintype.prod_sum (fun (i : I) (a : Fin D) ↦
      U (EuclideanSpace.single (β₁ i) (1 : ℝ)) a * U (EuclideanSpace.single (β₂ i) (1 : ℝ)) a)]
    simp_rw [horth_col]
    by_cases h12 : β₁ = β₂
    · subst h12; simp
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h12
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀), ite_eq_right h12]
  simp_rw [hβ]; simp

/-- Period evaluation of the closed spin-0 graph $G \cup g^{\sigma^0} Q_{\nu_{01}}^{\sigma^1}$
equals the tensor contraction $A_G^\alpha(0, u_0) \, g^{\sigma^0} u_0^{\sigma^1}$
(`\label{PGpi1}`, `gft2.tex:652--661`). -/
theorem onePointIntegral_closeTwoPointSpinGraph_eq_sum {Vint E I C : Type*} {D : ℕ} (hD : D ≠ 2)
    [Fintype Vint] [DecidableEq Vint] [Fintype E] [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 2) Vint E I C)
    (σ : PairPartition1 I) {u₀ : EuclideanSpace ℝ (Fin D)} (hu₀ : ‖u₀‖ = 1)
    (hint : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1, ∀ β : I → Fin D,
      Integrable (feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] β))
    {r : ℝ} (hr : 0 < r) :
    onePointIntegral D (closeTwoPointSpinGraph D G σ) (Sum.inl 0) (Sum.inl 1) r Fin.elim0 =
      ∑ α : I → Fin D, twoPointIntegral D G 0 u₀ α * pairTensor1 ℝ u₀ σ α := by
  have hv : (Sum.inl 1 : Fin 2 ⊕ Vint) ≠ Sum.inl 0 := by simp
  rw [onePointIntegral_eq_one hD _ hv
      (scalingWeight_onePointGraph_closeTwoPointSpinGraph D G σ) hr,
    onePointIntegral_def, one_pow, one_mul]
  have hconst : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
      feynmanIntegral D (promoteVertex (closeTwoPointSpinGraph D G σ) (Sum.inl 0) (Sum.inl 1))
        ![0, (1 : ℝ) • (u : EuclideanSpace ℝ (Fin D))] Fin.elim0 =
        ∑ α : I → Fin D, twoPointIntegral D G 0 u₀ α * pairTensor1 ℝ u₀ σ α := fun u ↦ by
    rw [one_smul, feynmanIntegral_closeTwoPointSpinGraph_at_sphere G σ u (hint u)]
    have hu : ‖(u : EuclideanSpace ℝ (Fin D))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    exact twoPoint_pairTensor1_dot_eq_of_sphere G hu hu₀ (hint u) σ
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) :=
    ⟨⟨0, u₀, fun h ↦ by rw [← h, norm_zero] at hu₀; exact zero_ne_one hu₀⟩⟩
  simp_rw [hconst]
  rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- Closed-period representation (`\label{PGpihat}`, `gft2.tex:660`):
$P_{G,\pi} = \sum_{\sigma \in \Pi_1^I} \langle \pi, \hat\sigma \rangle_1 P_{G_\sigma}$. -/
theorem twoPointCoeff_eq_closedPeriod {Vint E I C : Type*} {D : ℕ} (hD : D ≠ 2)
    [Fintype Vint] [DecidableEq Vint] [Fintype E] [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 2) Vint E I C)
    {u₀ : EuclideanSpace ℝ (Fin D)} (hu₀ : ‖u₀‖ = 1)
    (hint : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1, ∀ β : I → Fin D,
      Integrable (feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] β))
    {r : ℝ} (hr : 0 < r) (π : PairPartition1 I) :
    twoPointCoeff D G u₀ π =
      ∑ σ : PairPartition1 I, twoPointDualReal I D π σ *
        onePointIntegral D (closeTwoPointSpinGraph D G σ) (Sum.inl 0) (Sum.inl 1) r Fin.elim0 := by
  rw [twoPointCoeff_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [onePointIntegral_closeTwoPointSpinGraph_eq_sum hD G σ hu₀ hint hr]

/-- Closed-period expansion (`\label{AGPhat}`, `gft2.tex:664`): for $2 + |I|/2 \le D$, $D \neq 2$,
and $z_1 \neq 0$, $A_G^\alpha(0, z_1) = \|z_1\|^{-2\lambda N_G} \sum_{\pi \in \Pi_1^I}
P_{G_{\hat\pi}} g^{\pi^0} \hat z_1^{\pi^1}$. -/
theorem twoPointIntegral_eq_sum_closedPeriod {Vint E I C : Type*} {D : ℕ}
    [Fintype Vint] [DecidableEq Vint] [Fintype E] [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] (hD : 2 + Fintype.card I / 2 ≤ D) (hD2 : D ≠ 2)
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) {z₁ : EuclideanSpace ℝ (Fin D)} (hz : z₁ ≠ 0)
    (hint : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1, ∀ β : I → Fin D,
      Integrable (feynmanIntegrand D G ![0, (u : EuclideanSpace ℝ (Fin D))] β))
    {r : ℝ} (hr : 0 < r) (α : I → Fin D) :
    twoPointIntegral D G 0 z₁ α =
      ‖z₁‖ ^ (-(2 * lambdaDim D * scalingWeight D G)) *
        ∑ π : PairPartition1 I,
          (∑ σ : PairPartition1 I, twoPointDualReal I D π σ *
            onePointIntegral D (closeTwoPointSpinGraph D G σ)
              (Sum.inl 0) (Sum.inl 1) r Fin.elim0) *
            pairTensor1 ℝ (‖z₁‖⁻¹ • z₁) π α := by
  let u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
    ⟨‖z₁‖⁻¹ • z₁, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)), inv_mul_cancel₀ (norm_pos_iff.mpr hz).ne']⟩
  have hu : ‖(u : EuclideanSpace ℝ (Fin D))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  rw [twoPointIntegral_eq_sum_pairTensor1 hD hD2 G hz (hint u) α]
  congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [← twoPointCoeff_eq_closedPeriod hD2 G hu hint hr π]

/-- Real dual lift $P_{G_{\hat\pi}}$ on `PairPartition1 I` (`\label{PGpihat}`, `gft2.tex:659`). -/
def twoPointDualLiftReal (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ)
    (F : PairPartition1 I → ℝ) (π : PairPartition1 I) : ℝ :=
  ∑ σ : PairPartition1 I, twoPointDualReal I D π σ * F σ

theorem twoPointDualLiftReal_def (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ)
    (F : PairPartition1 I → ℝ) (π : PairPartition1 I) :
    twoPointDualLiftReal I D F π = ∑ σ : PairPartition1 I, twoPointDualReal I D π σ * F σ := by
  unfold twoPointDualLiftReal; rfl

/-- Real and `RatFunc ℚ` two-point graph-algebra lift consistency (`\label{PGpi1}`,
`\label{PGpihat}`, `gft2.tex:650--661`). -/
theorem twoPointIntegral_eq_dualLift1 {Vint E I C : Type*} (D : ℕ)
    [Fintype Vint] [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) (u : EuclideanSpace ℝ (Fin D))
    (P : PairPartition1 I → RatFunc ℚ) (π : PairPartition1 I) :
    twoPointDualLiftReal I D
      (fun σ ↦ ∑ α : I → Fin D, twoPointIntegral D G 0 u α * pairTensor1 ℝ u σ α) π =
      twoPointCoeff D G u π ∧
    dualLiftEval1 I (fun σ ↦ ∑ τ : PairPartition1 I, P τ * pairBilin1 τ σ) π = P π :=
  ⟨by rw [twoPointDualLiftReal_def, twoPointCoeff_def], dualLiftEval1_eq_coeff I P π⟩

/-- Example 9 (`\label{ex2pta}`, `gft2.tex:671`):
spin-1 graph-algebra lift $G_{\widehat{(\emptyset, 1)}}$. -/
theorem dualLiftEval1_fin1_eq {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
    (F : PairPartition1 (Fin 1) → W) :
    dualLiftEval1 (Fin 1) F pSing1 = F pSing1 := by
  have huniv : (Finset.univ : Finset (PairPartition1 (Fin 1))) = {pSing1} := by
    ext τ; simp [eq_pSing1 τ]
  rw [dualLiftEval1_def, huniv, Finset.sum_singleton, dualPartition1_fin1, one_smul]

/-- Example 9 (`\label{ex2pta}`, `gft2.tex:675`): spin-2 graph-algebra lift
$G_{\widehat{(\{12\}, \emptyset)}}$. -/
theorem dualLiftEval1_fin2_pPair_eq {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
    (F : PairPartition1 (Fin 2) → W) :
    dualLiftEval1 (Fin 2) F pPair =
      ((1 : RatFunc ℚ) / (RatFunc.X - 1)) • F pPair +
      ((-1 : RatFunc ℚ) / (RatFunc.X - 1)) • F pSing := by
  have hne : pPair ≠ pSing := by
    intro h
    have h0 := congrArg (fun π : PairPartition1 (Fin 2) ↦ π.pair 0) h
    rw [pPair_def, pSing_def] at h0
    revert h0; decide
  rw [dualLiftEval1_def, univ_pairPartition1_fin2, Finset.sum_pair hne,
    dualPartition1_fin2_pPair pPair, dualPartition1_fin2_pPair pSing,
    ite_eq_left rfl, ite_eq_right hne.symm]

/-- Example 9 (`\label{ex2pta}`, `gft2.tex:676--677`): spin-2 graph-algebra lift
$G_{\widehat{(\emptyset, 12)}}$. -/
theorem dualLiftEval1_fin2_pSing_eq {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
    (F : PairPartition1 (Fin 2) → W) :
    dualLiftEval1 (Fin 2) F pSing =
      ((-1 : RatFunc ℚ) / (RatFunc.X - 1)) • F pPair +
      ((RatFunc.X : RatFunc ℚ) / (RatFunc.X - 1)) • F pSing := by
  have hne : pPair ≠ pSing := by
    intro h
    have h0 := congrArg (fun π : PairPartition1 (Fin 2) ↦ π.pair 0) h
    rw [pPair_def, pSing_def] at h0
    revert h0; decide
  rw [dualLiftEval1_def, univ_pairPartition1_fin2, Finset.sum_pair hne,
    dualPartition1_fin2_pSing pPair, dualPartition1_fin2_pSing pSing,
    ite_eq_left rfl, ite_eq_right hne.symm]

private lemma fin3_pairPartition1_ne :
    p12_3 ≠ p13_2 ∧ p12_3 ≠ p23_1 ∧ p12_3 ≠ pSing3 ∧
      p13_2 ≠ p23_1 ∧ p13_2 ≠ pSing3 ∧ p23_1 ≠ pSing3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h
     have h0 := congrArg (fun π : PairPartition1 (Fin 3) ↦ π.pair 0) h
     have h1 := congrArg (fun π : PairPartition1 (Fin 3) ↦ π.pair 1) h
     try rw [p12_3_def] at h0 h1
     try rw [p13_2_def] at h0 h1
     try rw [p23_1_def] at h0 h1
     try rw [pSing3_def] at h0 h1
     revert h0 h1; decide)

/-- Example 9 (`\label{ex2pta}`, `gft2.tex:681`): spin-3 graph-algebra lift
$G_{\widehat{(\{12\}, 3)}}$. -/
theorem dualLiftEval1_fin3_p12_3_eq {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
    (F : PairPartition1 (Fin 3) → W) :
    dualLiftEval1 (Fin 3) F p12_3 =
      ((1 : RatFunc ℚ) / (RatFunc.X - 1)) • F p12_3 +
      ((-1 : RatFunc ℚ) / (RatFunc.X - 1)) • F pSing3 := by
  rcases fin3_pairPartition1_ne with ⟨h12, h13, h14, h23, h24, h34⟩
  rw [dualLiftEval1_def, univ_pairPartition1_fin3,
    Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]),
    Finset.sum_pair h34,
    dualPartition1_fin3_p12_3 p12_3, dualPartition1_fin3_p12_3 p13_2,
    dualPartition1_fin3_p12_3 p23_1, dualPartition1_fin3_p12_3 pSing3]
  simp [h12.symm, h13.symm, h14.symm, h24, h34]

/-- Example 9 (`\label{ex2pta}`, `gft2.tex:682--683`): spin-3 graph-algebra lift
$G_{\widehat{(\emptyset, 123)}}$. -/
theorem dualLiftEval1_fin3_pSing3_eq {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
    (F : PairPartition1 (Fin 3) → W) :
    dualLiftEval1 (Fin 3) F pSing3 =
      ((-1 : RatFunc ℚ) / (RatFunc.X - 1)) • F p12_3 +
      (((-1 : RatFunc ℚ) / (RatFunc.X - 1)) • F p13_2 +
      (((-1 : RatFunc ℚ) / (RatFunc.X - 1)) • F p23_1 +
      (((RatFunc.X : RatFunc ℚ) + 2) / (RatFunc.X - 1)) • F pSing3)) := by
  rcases fin3_pairPartition1_ne with ⟨h12, h13, h14, h23, h24, h34⟩
  rw [dualLiftEval1_def, univ_pairPartition1_fin3,
    Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]),
    Finset.sum_pair h34,
    dualPartition1_fin3_pSing3 p12_3, dualPartition1_fin3_pSing3 p13_2,
    dualPartition1_fin3_pSing3 p23_1, dualPartition1_fin3_pSing3 pSing3]
  simp [h14, h24, h34]

end Papers.arxiv_2504_05850
end
