module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chong Zheng, "Connecting Discrete Morse
   Functions via Birth-Death Transitions", arXiv:2508.15736, https://arxiv.org/abs/2508.15736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15736.BirthDeathTransitions
public import Papers.arxiv_2508_15736.FormanAndTopology

/-!
# Verified Source Discrepancy Counterexamples for `arXiv:2508.15736v2`

Formal counterexamples on genuine `AbstractSimplicialComplex` and `IsDiscreteMorse` realizations
under standard Lean axioms for Chong Zheng, *Connecting Discrete Morse Functions via Birth-Death
Transitions* (`arXiv:2508.15736v2`; see `README.md#formalization-notes`):
`section3_cardinalityOnly_not_chainMap`, `section3_cardinalityOnly_not_criticalSubset`,
`lemma32_and_lemma33_literal_counterexamples`, `lemma33_eq3_eq5_literal_counterexamples`,
`lemma37_converse_false`, `prop55_iso_step_asymmetry`, `theorem56_infinite_false`.
-/

public section
noncomputable section
open CategoryTheory AbstractSimplicialComplex
universe v
namespace Papers.arxiv_2508_15736

section FiniteHelpers
open TauCeti.OrderedSimplicialChain (boundaryCell boundaryCell_def)

private instance instDecidablePredTopFin (n : ℕ) :
    DecidablePred (· ∈ (⊤ : AbstractSimplicialComplex (Fin n))) :=
  fun s ↦ decidable_of_iff s.Nonempty Iff.rfl
private abbrev PL (n : ℕ) := List (Finset (Fin n) × Finset (Fin n))
private abbrev ridx {n : ℕ} (L : List (List (Finset (Fin n)))) (s : Finset (Fin n)) : ℕ :=
  L.findIdx (s ∈ ·)
private abbrev pairsAvoid {n : ℕ} (P : PL n) (s : Finset (Fin n)) : Prop :=
  (P.all fun ab ↦ decide (s ≠ ab.1 ∧ s ≠ ab.2)) = true
private lemma pairsAvoid_iff {n : ℕ} (P : PL n) (s : Finset (Fin n)) :
    pairsAvoid P s ↔ ∀ ab ∈ P, s ≠ ab.1 ∧ s ≠ ab.2 := by simp [pairsAvoid]
private lemma pv_eq_iff {ι : Type*} {K : AbstractSimplicialComplex ι}
    {a b : K.PrimitiveVectorField} : (a.lower.1, a.upper.1) = (b.lower.1, b.upper.1) ↔ a = b :=
  ⟨fun h ↦ PrimitiveVectorField.ext (Subtype.ext (Prod.ext_iff.mp h).1)
    (Subtype.ext (Prod.ext_iff.mp h).2), (· ▸ rfl)⟩
private lemma gf_of_nat {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) [DecidablePred (· ∈ K)]
    (g : Finset (Fin n) → ℕ) (P : PL n)
    (hco : ∀ σ ∈ K, (Finset.univ.filter fun τ ↦
      τ ∈ K ∧ σ ⊂ τ ∧ τ.card = σ.card + 1 ∧ g τ ≤ g σ).card ≤ 1)
    (hfa : ∀ σ ∈ K, (Finset.univ.filter fun ν ↦
      ν ∈ K ∧ ν ⊂ σ ∧ σ.card = ν.card + 1 ∧ g σ ≤ g ν).card ≤ 1)
    (hp : ∀ σ τ : Finset (Fin n),
      (σ ∈ K ∧ τ ∈ K ∧ σ ⊆ τ ∧ τ.card = σ.card + 1 ∧ g τ ≤ g σ) ↔ (σ, τ) ∈ P) :
    ∃ (f : TauCeti.SetLike.Face K → ℝ) (hf : K.IsDiscreteMorse f),
      (∀ p : K.PrimitiveVectorField,
        p ∈ (K.gradientFieldOfMorse hf).pairs ↔ (p.lower.1, p.upper.1) ∈ P) ∧
      (∀ σ : TauCeti.SetLike.Face K,
        K.IsCriticalFace (K.gradientFieldOfMorse hf) σ ↔ pairsAvoid P σ.1) := by
  let f : TauCeti.SetLike.Face K → ℝ := fun σ ↦ (g σ.1 : ℝ)
  have mk {S : Finset (Fin n) → Prop} [DecidablePred S] {τ : TauCeti.SetLike.Face K}
      (h : S τ.1) : τ.1 ∈ Finset.univ.filter fun t ↦ t ∈ K ∧ S t := by simp [τ.2, h]
  have hf : K.IsDiscreteMorse f := K.isDiscreteMorse_iff.mpr fun σ ↦ ⟨fun _ h₁ _ h₂ ↦
    Subtype.ext <| Finset.card_le_one.mp (hco σ.1 σ.2) _ (mk <| by simpa [K.mem_cofaceBadSet_iff,
    f] using h₁) _ (mk <| by simpa [K.mem_cofaceBadSet_iff, f] using h₂), fun _ h₁ _ h₂ ↦
    Subtype.ext <| Finset.card_le_one.mp (hfa σ.1 σ.2) _ (mk <| by simpa [K.mem_faceBadSet_iff,
    f] using h₁) _ (mk <| by simpa [K.mem_faceBadSet_iff, f] using h₂)⟩
  have hm (p : K.PrimitiveVectorField) : p ∈ (K.gradientFieldOfMorse hf).pairs ↔
      (p.lower.1, p.upper.1) ∈ P := by
    rw [K.gradientFieldOfMorse_pairs, K.mem_gradientPairs_iff, ← hp p.lower.1 p.upper.1]
    exact ⟨fun h ↦ ⟨p.lower.2, p.upper.2, p.subset, p.card_eq, Nat.cast_le.mp h⟩,
      fun h ↦ Nat.cast_le.mpr h.2.2.2.2⟩
  refine ⟨f, hf, hm, fun σ ↦ ?_⟩; rw [K.isCriticalFace_iff, pairsAvoid_iff]
  exact ⟨fun h ab hab ↦ have ⟨h1, h2, hs, hc, _⟩ := (hp ab.1 ab.2).mpr hab
    let e := h ⟨⟨ab.1, h1⟩, ⟨ab.2, h2⟩, hs, hc⟩ ((hm _).mpr hab)
    ⟨fun x ↦ e.1 (Subtype.ext x), fun x ↦ e.2 (Subtype.ext x)⟩, fun h p h' ↦
    ⟨fun x ↦ (h _ ((hm p).mp h')).1 (congrArg Subtype.val x),
     fun x ↦ (h _ ((hm p).mp h')).2 (congrArg Subtype.val x)⟩⟩
section FinN
variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {V : K.DiscreteGradientField}
private abbrev MP (V : K.DiscreteGradientField) (P : PL n) : Prop :=
  ∀ p : K.PrimitiveVectorField, p ∈ V.pairs ↔ (p.lower.1, p.upper.1) ∈ P

private lemma cell_ne' {q : ℕ} {x y : K.RealizationCell q} (a b : Finset (Fin n))
    (hx : x.1.1 = a) (hy : y.1.1 = b) (hab : a ≠ b) : x ≠ y :=
  fun h ↦ hab (by subst h; exact hx.symm.trans hy)
private lemma cell_val {q : ℕ} (R : Type v) [Ring R] (x y : K.RealizationCell q) :
    Finsupp.single x (1 : R) y = ((if y.1.1 = x.1.1 then (1 : ℤ) else 0 : ℤ) : R) := by
  by_cases h : y.1.1 = x.1.1 <;> [simp [RealizationCell.ext h.symm];
    simp [h, cell_ne' _ _ rfl rfl (Ne.symm h)]]
private lemma crit_val {q : ℕ} (R : Type v) [Ring R] (x y : K.CriticalCell V q) :
    Finsupp.single x (1 : R) y = ((if y.1.1.1 = x.1.1.1 then (1 : ℤ) else 0 : ℤ) : R) := by
  by_cases h : y.1.1.1 = x.1.1.1 <;> [simp [CriticalCell.ext h.symm];
    simp [h, mt (congrArg (fun z : K.CriticalCell V q ↦ z.1.1.1)) (Ne.symm h)]]
private lemma pair_mem {q : ℕ} {P : PL n} (hV : MP V P) {α : K.RealizationCell q}
    {β : K.RealizationCell (q + 1)} (a b : Finset (Fin n)) (ha : α.1.1 = a) (hb : β.1.1 = b)
    (h : a ⊆ b ∧ b.card = a.card + 1 ∧ (a, b) ∈ P) :
    ∃ u ∈ V.pairs, u.lower = α.1 ∧ u.upper = β.1 := by
  rw [← ha, ← hb] at h; exact ⟨⟨α.1, β.1, h.1, h.2.1⟩, (hV _).mpr h.2.2, rfl, rfl⟩
private lemma not_lower {q : ℕ} {P : PL n} (hV : MP V P) {α : K.RealizationCell q}
    (a : Finset (Fin n)) (ha : α.1.1 = a) (h : (P.all fun ab ↦ decide (a ≠ ab.1)) = true) :
    ∀ u ∈ V.pairs, u.lower ≠ α.1 := fun u hu hl ↦ of_decide_eq_true
  (List.all_eq_true.mp h _ ((hV u).mp hu)) (ha.symm.trans (congrArg Subtype.val hl.symm))
private lemma flow_pairs {q : ℕ} [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {P : PL n} (hV : MP V P) {α : K.RealizationCell q} (a : Finset (Fin n)) (ha : α.1.1 = a)
    (h : (P.all fun ab ↦ decide (a ≠ ab.1)) = true) : K.downUpFlow R V q
    (Finsupp.single α 1) = Finsupp.single α 1 :=
  K.downUpFlow_single_eq_self_of_not_lower R V (not_lower hV a ha h)
private lemma not_upper {q : ℕ} {P : PL n} (hV : MP V P) {σ : K.RealizationCell (q + 1)}
    (b : Finset (Fin n)) (hb : σ.1.1 = b) (h : (P.all fun ab ↦ decide (b ≠ ab.2)) = true) :
    ∀ u ∈ V.pairs, u.upper ≠ σ.1 := fun u hu hl ↦ of_decide_eq_true
  (List.all_eq_true.mp h _ ((hV u).mp hu)) (hb.symm.trans (congrArg Subtype.val hl.symm))
private lemma card_crit [DecidablePred (· ∈ K)] (P : PL n)
    (hc : ∀ σ : TauCeti.SetLike.Face K, K.IsCriticalFace V σ ↔ pairsAvoid P σ.1) (q : ℕ) :
    Nat.card (K.CriticalCell V q) = (Finset.univ.filter
      fun s : Finset (Fin n) ↦ s ∈ K ∧ s.card = q + 1 ∧ pairsAvoid P s).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]; exact Fintype.card_congr
    ⟨fun c ↦ ⟨c.1.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.1.1.2, c.1.2, (hc _).mp c.2⟩⟩,
     fun s ↦ have hs := (Finset.mem_filter.mp s.2).2; ⟨⟨⟨s.1, hs.1⟩, hs.2.1⟩,
       (hc ⟨s.1, hs.1⟩).mpr hs.2.2⟩, fun _ ↦ CriticalCell.ext rfl, fun _ ↦ Subtype.ext rfl⟩
private lemma face_pair {σ : K.RealizationCell 1} {a b : Fin n} (hab : a < b)
    (hσ : σ.1.1 = {a, b}) : (σ.face 0).1.1 = {b} ∧ (σ.face 1).1.1 = {a} := by
  have hm (j : Fin 2) : σ.vertexEmbedding j = a ∨ σ.vertexEmbedding j = b := by
    simpa [hσ] using σ.vertexEmbedding_mem j
  have := σ.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  rcases hm 0 with h0 | h0 <;> rcases hm 1 with h1 | h1 <;> try order
  exact ⟨by rw [RealizationCell.face_val, h0, hσ, Finset.erase_insert (by simp [hab.ne])],
    by rw [RealizationCell.face_val, h1, hσ, Finset.erase_insert_of_ne hab.ne]; simp⟩
private lemma face_triple {τ : K.RealizationCell 2} {a b c : Fin n} (hab : a < b)
    (hbc : b < c) (hτ : τ.1.1 = {a, b, c}) :
    (τ.face 0).1.1 = {b, c} ∧ (τ.face 1).1.1 = {a, c} ∧ (τ.face 2).1.1 = {a, b} := by
  have hac := hab.trans hbc; have := τ.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)
  have := τ.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)
  have hm (j : Fin 3) : τ.vertexEmbedding j = a ∨ τ.vertexEmbedding j = b ∨
      τ.vertexEmbedding j = c := by simpa [hτ] using τ.vertexEmbedding_mem j
  rcases hm 0 with h0 | h0 | h0 <;> rcases hm 1 with h1 | h1 | h1 <;>
    rcases hm 2 with h2 | h2 | h2 <;> try order
  exact ⟨by rw [RealizationCell.face_val, h0, hτ, Finset.erase_insert (by simp [hab.ne, hac.ne])],
    by rw [RealizationCell.face_val, h1, hτ, Finset.insert_comm a b {c},
      Finset.erase_insert (by simp [hab.ne.symm, hbc.ne])], by rw [RealizationCell.face_val, h2,
      hτ, Finset.erase_insert_of_ne hac.ne, Finset.erase_insert_of_ne hbc.ne]; simp⟩
private lemma bcell_pair (R : Type v) [Ring R] {σ : K.RealizationCell 1} {a b : Fin n}
    (hab : a < b) (hσ : σ.1.1 = {a, b}) (va vb : K.RealizationCell 0) (hva : va.1.1 = {a})
    (hvb : vb.1.1 = {b}) : boundaryCell R σ = Finsupp.single vb 1 - Finsupp.single va 1 := by
  obtain ⟨h0, h1⟩ := face_pair hab hσ; rw [boundaryCell_def, Fin.sum_univ_two,
    RealizationCell.ext (h0.trans hvb.symm), RealizationCell.ext (h1.trans hva.symm)]
  simp [sub_eq_add_neg]
private lemma bcell_triple (R : Type v) [Ring R] {τ : K.RealizationCell 2} {a b c : Fin n}
    (hab : a < b) (hbc : b < c) (hτ : τ.1.1 = {a, b, c}) (ebc eac eab : K.RealizationCell 1)
    (hebc : ebc.1.1 = {b, c}) (heac : eac.1.1 = {a, c}) (heab : eab.1.1 = {a, b}) :
    boundaryCell R τ = Finsupp.single ebc 1 - Finsupp.single eac 1 + Finsupp.single eab 1 := by
  obtain ⟨h0, h1, h2⟩ := face_triple hab hbc hτ
  rw [boundaryCell_def, Fin.sum_univ_three, RealizationCell.ext (h0.trans hebc.symm),
    RealizationCell.ext (h1.trans heac.symm), RealizationCell.ext (h2.trans heab.symm)]
  simp [sub_eq_add_neg]
private lemma inc_pair (R : Type v) [Ring R] {σ : K.RealizationCell 1} (α : K.RealizationCell 0)
    {a b : Fin n} (hab : a < b) (hσ : σ.1.1 = {a, b}) : K.incidenceSign R σ α =
    ((if α.1.1 = {b} then (1 : ℤ) else if α.1.1 = {a} then -1 else 0 : ℤ) : R) := by
  have hne : ({a} : Finset (Fin n)) ≠ {b} := fun h ↦ hab.ne (Finset.singleton_injective h)
  obtain ⟨h0, h1⟩ := face_pair hab hσ; rw [K.incidenceSign_def, bcell_pair R hab hσ _ _ h1 h0,
    Finsupp.sub_apply, cell_val, cell_val, h0, h1]; by_cases hb : α.1.1 = {b} <;>
    [simp [hb, hne.symm]; (by_cases ha : α.1.1 = {a} <;> simp [hb, ha, hne])]
private lemma inc_triple (R : Type v) [Ring R] {τ : K.RealizationCell 2} (σ : K.RealizationCell 1)
    {a b c : Fin n} (hab : a < b) (hbc : b < c) (hτ : τ.1.1 = {a, b, c}) :
    K.incidenceSign R τ σ = ((if σ.1.1 = {b, c} then (1 : ℤ) else
      if σ.1.1 = {a, c} then -1 else if σ.1.1 = {a, b} then 1 else 0 : ℤ) : R) := by
  have hac := hab.trans hbc; have pne {x y z w : Fin n} (h1 : x ≠ z) (h2 : x ≠ w) :
    ({x, y} : Finset (Fin n)) ≠ {z, w} :=
    fun h ↦ by have := h ▸ Finset.mem_insert_self x {y}; simp [h1, h2] at this
  have h01 := pne (y := c) (w := c) hab.ne hac.ne; have h02 := pne (y := b) (w := c) hab.ne hac.ne
  have h12 : ({a, b} : Finset (Fin n)) ≠ {a, c} := Finset.pair_comm a b ▸ pne hab.ne.symm hbc.ne
  obtain ⟨h0, h1, h2⟩ := face_triple hab hbc hτ; rw [K.incidenceSign_def,
    bcell_triple R hab hbc hτ _ _ _ h0 h1 h2, Finsupp.add_apply, Finsupp.sub_apply, cell_val,
    cell_val, cell_val, h0, h1, h2]
  by_cases c1 : σ.1.1 = {b, c} <;> [simp [c1, h01.symm, h02.symm]; (by_cases c2 : σ.1.1 = {a, c}
    <;> [simp [c2, h01, h12.symm];
      (by_cases c3 : σ.1.1 = {a, b} <;> simp [c1, c2, c3, h02, h12])])]
private lemma step0_pair (R : Type v) [Ring R] {α γ : K.RealizationCell 0}
    {β : K.RealizationCell 1} {a b : Fin n} (hne : a ≠ b) (hα : α.1.1 = {a}) (hγ : γ.1.1 = {b})
    (hβ : β.1.1 = {a, b}) (hp : ∃ u ∈ V.pairs, u.lower = α.1 ∧ u.upper = β.1) :
    K.downUpStep R V 0 (Finsupp.single α 1) = Finsupp.single γ 1 := by
  have hne' : ({a} : Finset (Fin n)) ≠ {b} := fun h ↦ hne (Finset.singleton_injective h)
  ext δ; rw [K.downUpStep_single_apply_of_pair R V hp, Finsupp.single_apply]
  rcases hne.lt_or_gt with h | h <;> [rw [inc_pair R α h hβ, inc_pair R δ h hβ];
    rw [inc_pair R α h (hβ.trans (Finset.pair_comm a b)),
      inc_pair R δ h (hβ.trans (Finset.pair_comm a b))]] <;>
  · by_cases hδα : δ = α; · subst hδα; simp [cell_ne' {b} {a} hγ hα hne'.symm]
    have hnα : δ.1.1 ≠ {a} := fun e ↦ hδα (RealizationCell.ext (e.trans hα.symm))
    by_cases hγδ : γ = δ; · subst hγδ; simp [hα, hγ, hne', hne.symm, hδα]
    have hnγ : δ.1.1 ≠ {b} := fun e ↦ hγδ (RealizationCell.ext (hγ.trans e.symm))
    simp [hα, hne', hδα, hγδ, hnα, hnγ]
private lemma flow0_pair [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    {α γ : K.RealizationCell 0} {β : K.RealizationCell 1} {a b : Fin n} (hne : a ≠ b)
    (hα : α.1.1 = {a}) (hγ : γ.1.1 = {b}) (hβ : β.1.1 = {a, b})
    (hp : ∃ u ∈ V.pairs, u.lower = α.1 ∧ u.upper = β.1) : K.downUpFlow R V 0
    (Finsupp.single α 1) = Finsupp.single α 1 + K.downUpFlow R V 0 (Finsupp.single γ 1) := by
  nth_rw 1 [K.downUpFlow_eq_id_add_comp_step]; simp [step0_pair R hne hα hγ hβ hp]
private lemma upDown_ne_lift [Finite (TauCeti.SetLike.Face K)] (R : Type v) [CommRing R]
    {σ τ : K.RealizationCell 1} {va vb γ : K.RealizationCell 0} {a b : Fin n} (hab : a < b)
    (hσ : σ.1.1 = {a, b}) (hne : σ.1.1 ≠ τ.1.1) (hva : va.1.1 = {a}) (hvb : vb.1.1 = {b})
    (hnu : ∀ u ∈ V.pairs, u.upper ≠ σ.1) (hp : ∃ u ∈ V.pairs, u.lower = γ.1 ∧ u.upper = τ.1) :
    K.upDownCoeff R V σ τ = (K.downUpFlow R V 0 (Finsupp.single vb 1) γ -
      K.downUpFlow R V 0 (Finsupp.single va 1) γ) * (- K.incidenceSign R τ γ) := by
  rw [K.upDownCoeff_eq_downUpFlow, ite_eq_right (cell_ne' _ _ rfl rfl hne), zero_add,
    ← LinearMap.comp_assoc, ← K.morseChainHomotopyLinear_def, LinearMap.coe_comp,
    Function.comp_apply, K.morseChainHomotopyLinear_apply_of_pair R V _ hp,
    K.unpairedBoundary_single_of_not_upper R V hnu, bcell_pair R hab hσ va vb hva hvb, map_sub,
    Finsupp.sub_apply, mul_comm]
end FinN

private lemma bd_mem {ι : Type*} {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m) :
    ∃ u ∈ V₁.pairs, u.lower = bd.lowerCell.1 ∧ u.upper = bd.upperCell.1 :=
  ⟨bd.pair, bd.mem_fst, bd.lowerCell_val.symm, bd.upperCell_val.symm⟩
private lemma flow_sing {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (p : K.PrimitiveVectorField) {q : ℕ}
    {α : K.RealizationCell q} {β : K.RealizationCell (q + 1)} (hl : p.lower = α.1)
    (hu : p.upper = β.1) : K.downUpFlow R (DiscreteGradientField.singleton p) q
    (Finsupp.single α 1) = Finsupp.single α 1 + K.downUpStep R (DiscreteGradientField.singleton p)
    q (Finsupp.single α 1) := by
  have hp : ∃ u ∈ (DiscreteGradientField.singleton p).pairs, u.lower = α.1 ∧ u.upper = β.1 :=
    ⟨p, (DiscreteGradientField.singleton_pairs p).symm ▸ Set.mem_singleton p, hl, hu⟩
  rw [K.downUpFlow_eq_id_add_comp_step]; dsimp; rw [K.downUpFlow_eq_self_of_support_not_lower]
  intro γ hγ u hu' hlow; rw [DiscreteGradientField.singleton_pairs, Set.mem_singleton_iff] at hu'
  subst hu'; obtain rfl : γ = α := RealizationCell.ext (congrArg Subtype.val (hlow.symm.trans hl))
  simp [K.downUpStep_single_apply_of_pair R _ hp] at hγ
private lemma finrank_one {ι : Type*} {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V : K.DiscreteGradientField} {q : ℕ}
    (d : K.CriticalCell V q) (hd : ∀ σ : K.CriticalCell V q, σ = d) :
    Module.finrank ℚ (K.MorseChain ℚ V q) = 1 := by
  let _ := Fintype.ofFinite (K.CriticalCell V q); rw [Module.finrank_finsupp_self,
    Fintype.card_congr ⟨fun _ ↦ (0 : Fin 1), fun _ ↦ d, (hd · |>.symm),
      (Fin.fin_one_eq_zero · |>.symm)⟩, Fintype.card_fin]
private lemma sum_lift {ι : Type*} {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m)
    [Fintype (K.CriticalCell V₁ m)] (c : K.CriticalCell V₁ m → ℚ) (σ : K.CriticalCell V₁ m) :
    (∑ α : K.CriticalCell V₁ m, c α • Finsupp.single (bd.liftCrit α) (1 : ℚ)) (bd.liftCrit σ) =
      c σ := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem σ (Finset.mem_univ _) fun α _ h ↦
    by simp [Finsupp.single_eq_of_ne (fun e ↦ h (bd.liftCrit_injective e.symm))]]; simp

end FiniteHelpers

/-- **Counterexample to Section 3 cardinality-only setup (`L460–472`) and Section 2.3 remark**:
on two triangles sharing edge `{0, 1}` over `Fin 4`, `V₁` and `V₂` satisfy
`#Cr_0(V₂) = #Cr_0(V₁) + 1`, `#Cr_1(V₂) = #Cr_1(V₁) + 1`, identical critical faces in all
`q ≥ 2` (and `Cr_*(V₁) ⊆ Cr_*(V₂)`), plus `n^{V₂}({1,3}, {1}) ≠ 0`, yet `connectednessLinear`
fails to be a chain map in degree `1`. -/
theorem section3_cardinalityOnly_not_chainMap :
    let K : AbstractSimplicialComplex (Fin 4) :=
      { faces := {s | s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 1, 3})}
        isRelLowerSet_faces := fun {_} ⟨hn, hsub⟩ ↦
          ⟨hn, fun _ hts htn ↦ ⟨htn, hsub.imp hts.trans hts.trans⟩⟩
        singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v, by fin_cases v <;> decide⟩ }
    let p₀₁ : K.PrimitiveVectorField := ⟨⟨{0, 1}, ⟨by decide, Or.inl (by decide)⟩⟩,
      ⟨{0, 1, 2}, ⟨by decide, Or.inl (by decide)⟩⟩, by decide, by decide⟩
    let p₀ : K.PrimitiveVectorField := ⟨⟨{0}, ⟨by decide, Or.inl (by decide)⟩⟩,
      ⟨{0, 2}, ⟨by decide, Or.inl (by decide)⟩⟩, by decide, by decide⟩
    let p₁ : K.PrimitiveVectorField := ⟨⟨{1}, ⟨by decide, Or.inl (by decide)⟩⟩,
      ⟨{1, 3}, ⟨by decide, Or.inr (by decide)⟩⟩, by decide, by decide⟩
    let q₀₂ : K.PrimitiveVectorField := ⟨⟨{0, 2}, ⟨by decide, Or.inl (by decide)⟩⟩,
      ⟨{0, 1, 2}, ⟨by decide, Or.inl (by decide)⟩⟩, by decide, by decide⟩
    let q₀ : K.PrimitiveVectorField := ⟨⟨{0}, ⟨by decide, Or.inl (by decide)⟩⟩,
      ⟨{0, 1}, ⟨by decide, Or.inl (by decide)⟩⟩, by decide, by decide⟩
    ∃ (V₁ V₂ : K.DiscreteGradientField) (f₁ f₂ : TauCeti.SetLike.Face K → ℝ)
      (hf₁ : K.IsDiscreteMorse f₁) (hf₂ : K.IsDiscreteMorse f₂),
      K.gradientFieldOfMorse hf₁ = V₁ ∧ K.gradientFieldOfMorse hf₂ = V₂ ∧
      V₁.pairs = {p₀₁, p₀, p₁} ∧ V₂.pairs = {q₀₂, q₀} ∧
      Nat.card (K.CriticalCell V₂ 0) = Nat.card (K.CriticalCell V₁ 0) + 1 ∧
      Nat.card (K.CriticalCell V₂ 1) = Nat.card (K.CriticalCell V₁ 1) + 1 ∧
      (∀ q ≥ 2, ∀ c : K.RealizationCell q, K.IsCriticalFace V₁ c.1 ↔ K.IsCriticalFace V₂ c.1) ∧
      (∀ c : TauCeti.SetLike.Face K, K.IsCriticalFace V₁ c → K.IsCriticalFace V₂ c) ∧
      (∃ (α₂ : K.CriticalCell V₂ 0) (σ₂ : K.CriticalCell V₂ 1),
        α₂.1.1.1 = {1} ∧ σ₂.1.1.1 = {1, 3} ∧ K.morseBoundaryCoeff ℚ V₂ 0 σ₂.1 α₂.1 ≠ 0) ∧
      ((connectednessLinear K ℚ V₁ V₂ 1).comp (K.morseBoundaryLinear ℚ V₁ 1)) ≠
        ((K.morseBoundaryLinear ℚ V₂ 1).comp (connectednessLinear K ℚ V₁ V₂ 2)) ∧
      (∃ (τ : K.CriticalCell V₁ 2) (e : K.CriticalCell V₂ 1),
        τ.1.1.1 = {0, 1, 3} ∧ e.1.1.1 = {1, 2} ∧
        (((connectednessLinear K ℚ V₁ V₂ 1).comp (K.morseBoundaryLinear ℚ V₁ 1))
          (Finsupp.single τ 1)) e = -1 ∧
        (((K.morseBoundaryLinear ℚ V₂ 1).comp (connectednessLinear K ℚ V₁ V₂ 2))
          (Finsupp.single τ 1)) e = 0) := by
  intro K p₀₁ p₀ p₁ q₀₂ q₀
  let _ : DecidablePred (· ∈ K) :=
    fun s ↦ decidable_of_iff (s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 1, 3})) Iff.rfl
  let g₁ : Finset (Fin 4) → ℕ := ridx
    [[{2}, {3}], [{0, 2}, {0}, {1, 3}, {1}], [{0, 3}, {1, 2}], [{0, 1, 2}, {0, 1}]]
  let g₂ : Finset (Fin 4) → ℕ := ridx
    [[{1}, {2}, {3}], [{0, 1}, {0}], [{0, 3}, {1, 2}, {1, 3}], [{0, 1, 2}, {0, 2}]]
  let P₁ : PL 4 := [({0, 1}, {0, 1, 2}), ({0}, {0, 2}), ({1}, {1, 3})]
  let P₂ : PL 4 := [({0, 2}, {0, 1, 2}), ({0}, {0, 1})]
  obtain ⟨f₁, hf₁, hV₁_mem, hcrit₁⟩ := gf_of_nat K g₁ P₁ (by decide) (by decide) (by decide)
  obtain ⟨f₂, hf₂, hV₂_mem, hcrit₂⟩ := gf_of_nat K g₂ P₂ (by decide) (by decide) (by decide)
  let V₁ := K.gradientFieldOfMorse hf₁; let V₂ := K.gradientFieldOfMorse hf₂
  have hV₁_pairs : V₁.pairs = {p₀₁, p₀, p₁} := Set.ext fun p ↦ (hV₁_mem p).trans
    (by simp [P₁, ← pv_eq_iff, p₀₁, p₀, p₁])
  have hV₂_pairs : V₂.pairs = {q₀₂, q₀} := Set.ext fun p ↦ (hV₂_mem p).trans
    (by simp [P₂, ← pv_eq_iff, q₀₂, q₀])
  let α₂ : K.CriticalCell V₂ 0 := ⟨⟨⟨{1}, by decide⟩, by decide⟩, (hcrit₂ _).mpr (by decide)⟩
  let σ₂ : K.CriticalCell V₂ 1 := ⟨⟨⟨{1, 3}, by decide⟩, by decide⟩, (hcrit₂ _).mpr (by decide)⟩
  let τ : K.CriticalCell V₁ 2 := ⟨⟨⟨{0, 1, 3}, by decide⟩, by decide⟩, (hcrit₁ _).mpr (by decide)⟩
  let e : K.CriticalCell V₂ 1 := ⟨⟨⟨{1, 2}, by decide⟩, by decide⟩, (hcrit₂ _).mpr (by decide)⟩
  let e₀₁ : K.RealizationCell 1 := ⟨⟨{0, 1}, by decide⟩, by decide⟩
  have hLHS : (((connectednessLinear K ℚ V₁ V₂ 1).comp (K.morseBoundaryLinear ℚ V₁ 1))
      (Finsupp.single τ 1)) e = -1 := by
    let e₀₂ : K.RealizationCell 1 := ⟨⟨{0, 2}, by decide⟩, by decide⟩
    let κ₁₂ : K.CriticalCell V₁ 1 :=
      ⟨⟨⟨{1, 2}, by decide⟩, by decide⟩, (hcrit₁ _).mpr (by decide)⟩
    let κ₀₃ : K.CriticalCell V₁ 1 :=
      ⟨⟨⟨{0, 3}, by decide⟩, by decide⟩, (hcrit₁ _).mpr (by decide)⟩
    have hstep₀₁ : K.downUpStep ℚ V₁ 1 (Finsupp.single e₀₁ 1) =
        -Finsupp.single e.1 1 + Finsupp.single e₀₂ 1 := by
      ext δ; rw [K.downUpStep_single_apply_of_pair ℚ V₁ (β := ⟨⟨{0, 1, 2}, by decide⟩, by decide⟩)
        ⟨p₀₁, (hV₁_mem _).mpr (by dsimp [p₀₁, P₁]; decide), rfl, rfl⟩, inc_triple ℚ e₀₁
        (by decide : (0 : Fin 4) < 1) (by decide) rfl, inc_triple ℚ δ
        (by decide : (0 : Fin 4) < 1) (by decide) rfl]
      simp only [Finsupp.add_apply, Finsupp.neg_apply, cell_val]; dsimp only [e₀₁, e, e₀₂]
      by_cases c01 : δ.1.1 = {0, 1}; · rw [ite_eq_left (RealizationCell.ext c01), c01]; norm_cast
      rw [ite_eq_right (cell_ne' _ _ rfl rfl c01)]
      by_cases c12 : δ.1.1 = {1, 2}; · rw [c12]; norm_cast
      by_cases c02 : δ.1.1 = {0, 2}; · rw [c02]; norm_cast
      simp [c01, c12, c02]
    have hbd_val : K.morseBoundaryLinear ℚ V₁ 1 (Finsupp.single τ 1) =
        -Finsupp.single κ₀₃ 1 - Finsupp.single κ₁₂ 1 := by
      ext κ; rw [K.morseBoundaryLinear_single_apply, K.morseBoundaryCoeff_def, bcell_triple
        (K := K) ℚ (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3) (τ := τ.1) rfl
        σ₂.1 κ₀₃.1 e₀₁ rfl rfl rfl, map_add, map_sub, flow_pairs ℚ hV₁_mem {1, 3} rfl
        (by dsimp [P₁]; decide), flow_pairs ℚ hV₁_mem {0, 3} rfl (by dsimp [P₁]; decide),
        K.downUpFlow_eq_id_add_comp_step ℚ V₁ 1, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.coe_comp, Function.comp_apply, hstep₀₁, map_add, map_neg, flow_pairs ℚ
        hV₁_mem {1, 2} rfl (by dsimp [P₁]; decide), flow_pairs ℚ hV₁_mem {0, 2} rfl
        (by dsimp [P₁]; decide)]
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply, cell_val, crit_val]
      dsimp only [σ₂, e₀₁, e, e₀₂, κ₀₃, κ₁₂]
      rcases (by dsimp [P₁]; decide : ∀ s ∈ K, s.card = 2 → pairsAvoid P₁ s → s = {1, 2} ∨
        s = {0, 3}) κ.1.1.1 κ.1.1.2 κ.1.2 ((hcrit₁ κ.1.1).mp κ.2) with h | h <;>
        (rw [h]; norm_cast)
    have hnu := not_upper (σ := e.1) hV₁_mem {1, 2} rfl (by dsimp [P₁]; decide)
    simp [hbd_val, connectednessLinear_single_apply, connectednessCoeff_succ,
      K.upDownCoeff_eq_ite_of_not_upper ℚ V₁ hnu,
      cell_ne' {0, 3} {1, 2} (x := κ₀₃.1) (y := e.1) rfl rfl (by decide),
      (RealizationCell.ext rfl : κ₁₂.1 = e.1)]
  have hRHS : (((K.morseBoundaryLinear ℚ V₂ 1).comp (connectednessLinear K ℚ V₁ V₂ 2))
      (Finsupp.single τ 1)) e = 0 := by
    let τ₂ : K.CriticalCell V₂ 2 :=
      ⟨⟨⟨{0, 1, 3}, by decide⟩, by decide⟩, (hcrit₂ _).mpr (by decide)⟩
    rw [LinearMap.coe_comp, Function.comp_apply, show connectednessLinear K ℚ V₁ V₂ 2
      (Finsupp.single τ 1) = Finsupp.single τ₂ 1 from Finsupp.ext fun ω ↦ by
        simp [show ω = τ₂ from CriticalCell.ext ((by dsimp [P₂]; decide : ∀ s ∈ K, s.card = 3 →
          pairsAvoid P₂ s → s = {0, 1, 3}) ω.1.1.1 ω.1.1.2 ω.1.2 ((hcrit₂ _).mp ω.2)),
          connectednessLinear_single_apply, connectednessCoeff_succ,
          K.upDownCoeff_eq_ite_of_not_upper ℚ V₁ (not_upper (σ := τ₂.1) hV₁_mem {0, 1, 3} rfl
          (by dsimp [P₁]; decide)), (RealizationCell.ext rfl : τ.1 = τ₂.1)],
      K.morseBoundaryLinear_single_apply, K.morseBoundaryCoeff_def, bcell_triple (K := K) ℚ
      (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3) (τ := τ₂.1) rfl σ₂.1
      ⟨⟨{0, 3}, by decide⟩, by decide⟩ e₀₁ rfl rfl rfl, map_add, map_sub, flow_pairs ℚ hV₂_mem
      {1, 3} rfl (by dsimp [P₂]; decide), flow_pairs ℚ hV₂_mem {0, 3} rfl (by dsimp [P₂]; decide),
      flow_pairs ℚ hV₂_mem {0, 1} rfl (by dsimp [P₂]; decide)]
    simp only [Finsupp.add_apply, Finsupp.sub_apply, cell_val]; dsimp only [e]; norm_cast
  refine ⟨V₁, V₂, f₁, f₂, hf₁, hf₂, rfl, rfl, hV₁_pairs, hV₂_pairs,
    by rw [card_crit P₂ hcrit₂ 0, card_crit P₁ hcrit₁ 0]; decide,
    by rw [card_crit P₂ hcrit₂ 1, card_crit P₁ hcrit₁ 1]; decide,
    fun q _ c ↦ by rw [hcrit₁, hcrit₂]; exact (by dsimp [P₁, P₂]; decide : ∀ s ∈ K,
      3 ≤ s.card → (pairsAvoid P₁ s ↔ pairsAvoid P₂ s)) c.1.1 c.1.2 (by rw [c.2]; omega),
    fun c hc ↦ (hcrit₂ _).mpr ((by dsimp [P₁, P₂]; decide :
      ∀ s ∈ K, pairsAvoid P₁ s → pairsAvoid P₂ s) c.1 c.2 ((hcrit₁ _).mp hc)),
    ⟨α₂, σ₂, rfl, rfl, ?_⟩, fun h ↦ absurd (congrArg (· (Finsupp.single τ 1) e) h)
      (by rw [hLHS, hRHS]; norm_num), ⟨τ, e, rfl, rfl, hLHS, hRHS⟩⟩
  rw [K.morseBoundaryCoeff_def, bcell_pair (K := K) ℚ (by decide : (1 : Fin 4) < 3) (σ := σ₂.1)
    rfl α₂.1 ⟨⟨{3}, by decide⟩, by decide⟩ rfl rfl, map_sub, flow_pairs ℚ hV₂_mem {3} rfl
    (by dsimp [P₂]; decide), flow_pairs ℚ hV₂_mem {1} rfl (by dsimp [P₂]; decide),
    Finsupp.sub_apply, cell_val, cell_val]; dsimp only [α₂]; norm_cast

/-- **Corollary on `∂Δ²` (`Fin 3`)**: the Section 3 cardinality-only assumption does not even
imply `Cr_q(V₁) ⊆ Cr_q(V₂)` in degrees `i - 1, i`. -/
theorem section3_cardinalityOnly_not_criticalSubset :
    let K : AbstractSimplicialComplex (Fin 3) :=
      { faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
        isRelLowerSet_faces := fun {_} ⟨hn, hne⟩ ↦
          ⟨hn, fun _ hts htn ↦ ⟨htn, fun hu ↦ hne (Finset.eq_univ_iff_forall.mpr fun x ↦
            hts (Finset.eq_univ_iff_forall.mp hu x))⟩⟩
        singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v, by fin_cases v <;> decide⟩ }
    ∃ (V₁ V₂ : K.DiscreteGradientField) (f₁ f₂ : TauCeti.SetLike.Face K → ℝ)
      (hf₁ : K.IsDiscreteMorse f₁) (hf₂ : K.IsDiscreteMorse f₂),
      K.gradientFieldOfMorse hf₁ = V₁ ∧ K.gradientFieldOfMorse hf₂ = V₂ ∧
      Nat.card (K.CriticalCell V₂ 0) = Nat.card (K.CriticalCell V₁ 0) + 1 ∧
      Nat.card (K.CriticalCell V₂ 1) = Nat.card (K.CriticalCell V₁ 1) + 1 ∧
      (∀ q ≥ 2, ∀ c : K.RealizationCell q, K.IsCriticalFace V₁ c.1 ↔ K.IsCriticalFace V₂ c.1) ∧
      (∃ c : K.RealizationCell 0, K.IsCriticalFace V₁ c.1 ∧ ¬ K.IsCriticalFace V₂ c.1) ∧
      (∃ e : K.RealizationCell 1, K.IsCriticalFace V₁ e.1 ∧ ¬ K.IsCriticalFace V₂ e.1) := by
  intro K
  let _ : DecidablePred (· ∈ K) :=
    fun s ↦ decidable_of_iff (s.Nonempty ∧ s ≠ Finset.univ) Iff.rfl
  let g₁ : Finset (Fin 3) → ℕ := ridx [[{2}], [{1, 2}, {1}], [{0, 1}, {0}]]
  let g₂ : Finset (Fin 3) → ℕ := ridx [[{0}, {1}], [{0, 1}, {0, 2}, {2}]]
  let P₁ : PL 3 := [({0}, {0, 1}), ({1}, {1, 2})]
  let P₂ : PL 3 := [({2}, {0, 2})]
  obtain ⟨f₁, hf₁, _, hcrit₁⟩ := gf_of_nat K g₁ P₁ (by decide) (by decide) (by decide)
  obtain ⟨f₂, hf₂, _, hcrit₂⟩ := gf_of_nat K g₂ P₂ (by decide) (by decide) (by decide)
  let V₁ := K.gradientFieldOfMorse hf₁; let V₂ := K.gradientFieldOfMorse hf₂
  refine ⟨V₁, V₂, f₁, f₂, hf₁, hf₂, rfl, rfl,
    by rw [card_crit P₂ hcrit₂ 0, card_crit P₁ hcrit₁ 0]; decide,
    by rw [card_crit P₂ hcrit₂ 1, card_crit P₁ hcrit₁ 1]; decide,
    fun q _ c ↦ by have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr c.1.2.2)
                   have hcard := c.2; simp at hlt; omega,
    ⟨⟨⟨{2}, by decide⟩, by decide⟩, (hcrit₁ _).mpr (by decide), fun h ↦
      ((pairsAvoid_iff P₂ _).mp ((hcrit₂ _).mp h) ({2}, {0, 2}) (by decide)).1 rfl⟩,
    ⟨⟨⟨{0, 2}, by decide⟩, by decide⟩, (hcrit₁ _).mpr (by decide), fun h ↦
      ((pairsAvoid_iff P₂ _).mp ((hcrit₂ _).mp h) ({2}, {0, 2}) (by decide)).2 rfl⟩⟩

private lemma exists_morse_sbot {ι : Type*} {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (p : K.PrimitiveVectorField) :
    ∃ (f₁ f₂ : TauCeti.SetLike.Face K → ℝ) (hf₁ : K.IsDiscreteMorse f₁)
      (hf₂ : K.IsDiscreteMorse f₂), K.gradientFieldOfMorse hf₁ =
      DiscreteGradientField.singleton p ∧ K.gradientFieldOfMorse hf₂ = ⊥ :=
  have ⟨f₁, hf₁, h⟩ :=
    K.exists_isDiscreteMorse_of_discreteGradientField (DiscreteGradientField.singleton p)
  ⟨f₁, K.dimDiscreteMorse, hf₁, K.isDiscreteMorse_dimDiscreteMorse, h,
    K.gradientFieldOfMorse_dimDiscreteMorse⟩
private lemma sing_neq {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (p : K.PrimitiveVectorField) (f : K.PrimitiveVectorField → TauCeti.SetLike.Face K)
    {s : TauCeti.SetLike.Face K} (h : (f p).1 ≠ s.1) :
    ∀ u ∈ (DiscreteGradientField.singleton p).pairs, f u ≠ s := by
  intro u hu; rw [DiscreteGradientField.singleton_pairs, Set.mem_singleton_iff] at hu
  subst hu; exact fun e ↦ h (congrArg Subtype.val e)
private lemma sing_crit_ne {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (p : K.PrimitiveVectorField) {σ : TauCeti.SetLike.Face K} {a b : Finset (Fin n)}
    (ha : p.lower.1 = a) (hb : p.upper.1 = b) (h1 : σ.1 ≠ a) (h2 : σ.1 ≠ b) :
    K.IsCriticalFace (DiscreteGradientField.singleton p) σ := K.isCriticalFace_iff.mpr fun u hu ↦
  ⟨(sing_neq p (·.lower) (ha ▸ h1.symm) u hu).symm,
    (sing_neq p (·.upper) (hb ▸ h2.symm) u hu).symm⟩

/-- **Counterexamples to literal Lemma 3.2, Lemma 3.3 Eq `(4)`, and Theorem 3.6 proof
identities**:
- **(a)** On `Δ²`, `g₁(α̃)` with `n^{V₂}` (`upDownCoeff ℚ V₂`) is `0`, whereas
  `deathTransition bd ℚ 1 (Finsupp.single bd.lowerCrit 1)` has `{0, 1}`-coord `1 ≠ 0`;
  likewise literal Eq `(4)` with `n^{V₂}` fails on `Δ²`.
- **(b)** On `Δ¹`, `bd.sign ℚ = -1`, `downUpCoeff ℚ V₁ α̃ {1} = 1`, `downUpCoeff ℚ V₂ α̃ {1} = 0`,
  and `∂_0^{V₂}(σ̃) = -{0} + {1}`, refuting literal `n^{V₂}` and `+ k • downUpCoeff V₁`.
- **(c)** On `Δ¹`, `(h₀ ∘ g₀)(α̃) = {1} ≠ -{0} ± {1}`; on `Δ²` with `({0}, {0, 1})`,
  `(h₁ ∘ g₁)({0, 2})` has nonzero `{0, 1}`-coordinate `-1 ≠ 0`. -/
theorem lemma32_and_lemma33_literal_counterexamples :
    let D2 : AbstractSimplicialComplex (Fin 3) := ⊤
    let p₀₂ : D2.PrimitiveVectorField :=
      ⟨⟨{0, 2}, by decide⟩, ⟨{0, 1, 2}, by decide⟩, by decide, by decide⟩
    let V₁ := DiscreteGradientField.singleton p₀₂; let V₂ : D2.DiscreteGradientField := ⊥
    let bd₂ : BirthDeathPair D2 V₁ V₂ 1 := ⟨p₀₂,
      (DiscreteGradientField.singleton_pairs p₀₂).symm ▸ Set.mem_singleton _,
      (D2.bot_pairs).symm ▸ Set.notMem_empty _,
      by rw [DiscreteGradientField.singleton_pairs, D2.bot_pairs]; ext x; simp, by decide⟩
    let D1 : AbstractSimplicialComplex (Fin 2) := ⊤
    let p₀₁ : D1.PrimitiveVectorField :=
      ⟨⟨{0}, by decide⟩, ⟨{0, 1}, by decide⟩, by decide, by decide⟩
    let W₁ := DiscreteGradientField.singleton p₀₁; let W₂ : D1.DiscreteGradientField := ⊥
    let bd₁ : BirthDeathPair D1 W₁ W₂ 0 := ⟨p₀₁,
      (DiscreteGradientField.singleton_pairs p₀₁).symm ▸ Set.mem_singleton _,
      (D1.bot_pairs).symm ▸ Set.notMem_empty _,
      by rw [DiscreteGradientField.singleton_pairs, D1.bot_pairs]; ext x; simp, by decide⟩
    let q₀₁ : D2.PrimitiveVectorField :=
      ⟨⟨{0}, by decide⟩, ⟨{0, 1}, by decide⟩, by decide, by decide⟩
    let U₁ := DiscreteGradientField.singleton q₀₁; let U₂ : D2.DiscreteGradientField := ⊥
    let bd₀ : BirthDeathPair D2 U₁ U₂ 0 := ⟨q₀₁,
      (DiscreteGradientField.singleton_pairs q₀₁).symm ▸ Set.mem_singleton _,
      (D2.bot_pairs).symm ▸ Set.notMem_empty _,
      by rw [DiscreteGradientField.singleton_pairs, D2.bot_pairs]; ext x; simp, by decide⟩
    (∃ (f₁ f₂ : TauCeti.SetLike.Face D2 → ℝ) (hf₁ : D2.IsDiscreteMorse f₁)
        (hf₂ : D2.IsDiscreteMorse f₂), D2.gradientFieldOfMorse hf₁ = V₁ ∧
        D2.gradientFieldOfMorse hf₂ = V₂) ∧
    (∃ e₀₁ : D2.CriticalCell V₁ 1, e₀₁.1.1.1 = {0, 1} ∧
      (let _ := Fintype.ofFinite (D2.CriticalCell V₁ 1); ∑ α : D2.CriticalCell V₁ 1,
        D2.upDownCoeff ℚ V₂ bd₂.lowerCell α.1 • Finsupp.single α (1 : ℚ)) = 0 ∧
      (deathTransition bd₂ ℚ 1 (Finsupp.single bd₂.lowerCrit 1)) e₀₁ = 1 ∧
      deathTransition bd₂ ℚ 1 (Finsupp.single bd₂.lowerCrit 1) ≠ 0 ∧
      (let _ := Fintype.ofFinite (D2.CriticalCell V₁ 1);
        bd₂.sign ℚ • Finsupp.single bd₂.lowerCrit (1 : ℚ) - ∑ α : D2.CriticalCell V₁ 1,
          (bd₂.sign ℚ * D2.upDownCoeff ℚ V₂ bd₂.lowerCell α.1) •
            Finsupp.single (bd₂.liftCrit α) (1 : ℚ)) ≠
        D2.morseBoundaryLinear ℚ V₂ 1 (Finsupp.single bd₂.upperCrit 1)) ∧
    (∃ (f₁ f₂ : TauCeti.SetLike.Face D1 → ℝ) (hf₁ : D1.IsDiscreteMorse f₁)
        (hf₂ : D1.IsDiscreteMorse f₂), D1.gradientFieldOfMorse hf₁ = W₁ ∧
        D1.gradientFieldOfMorse hf₂ = W₂) ∧
    (∃ v₁ : D1.CriticalCell W₁ 0, v₁.1.1.1 = {1} ∧ bd₁.sign ℚ = -1 ∧
      D1.downUpCoeff ℚ W₁ bd₁.lowerCell v₁.1 = 1 ∧ D1.downUpCoeff ℚ W₂ bd₁.lowerCell v₁.1 = 0 ∧
      D1.morseBoundaryLinear ℚ W₂ 0 (Finsupp.single bd₁.upperCrit 1) =
        Finsupp.single (bd₁.liftCrit v₁) 1 - Finsupp.single bd₁.lowerCrit 1 ∧
      (let _ := Fintype.ofFinite (D1.CriticalCell W₁ 0);
        bd₁.sign ℚ • Finsupp.single bd₁.lowerCrit (1 : ℚ) + ∑ α : D1.CriticalCell W₁ 0,
          (bd₁.sign ℚ * D1.downUpCoeff ℚ W₂ bd₁.lowerCell α.1) •
            Finsupp.single (bd₁.liftCrit α) (1 : ℚ)) ≠
        D1.morseBoundaryLinear ℚ W₂ 0 (Finsupp.single bd₁.upperCrit 1) ∧
      (let _ := Fintype.ofFinite (D1.CriticalCell W₁ 0);
        bd₁.sign ℚ • Finsupp.single bd₁.lowerCrit (1 : ℚ) + ∑ α : D1.CriticalCell W₁ 0,
          (bd₁.sign ℚ * D1.downUpCoeff ℚ W₁ bd₁.lowerCell α.1) •
            Finsupp.single (bd₁.liftCrit α) (1 : ℚ)) ≠
        D1.morseBoundaryLinear ℚ W₂ 0 (Finsupp.single bd₁.upperCrit 1) ∧
      birthTransition bd₁ ℚ 0 (deathTransition bd₁ ℚ 0 (Finsupp.single bd₁.lowerCrit 1)) =
        Finsupp.single (bd₁.liftCrit v₁) 1 ∧
      birthTransition bd₁ ℚ 0 (deathTransition bd₁ ℚ 0 (Finsupp.single bd₁.lowerCrit 1)) ≠
        -Finsupp.single bd₁.lowerCrit 1 - Finsupp.single (bd₁.liftCrit v₁) 1 ∧
      birthTransition bd₁ ℚ 0 (deathTransition bd₁ ℚ 0 (Finsupp.single bd₁.lowerCrit 1)) ≠
        -Finsupp.single bd₁.lowerCrit 1 + Finsupp.single (bd₁.liftCrit v₁) 1) ∧
    (∃ (f₁ f₂ : TauCeti.SetLike.Face D2 → ℝ) (hf₁ : D2.IsDiscreteMorse f₁)
        (hf₂ : D2.IsDiscreteMorse f₂), D2.gradientFieldOfMorse hf₁ = U₁ ∧
        D2.gradientFieldOfMorse hf₂ = U₂) ∧
    (∃ σ₀₂ : D2.CriticalCell U₁ 1, σ₀₂.1.1.1 = {0, 2} ∧
      (birthTransition bd₀ ℚ 1
        (deathTransition bd₀ ℚ 1 (Finsupp.single (bd₀.liftCrit σ₀₂) 1))) bd₀.upperCrit = -1 ∧
      birthTransition bd₀ ℚ 1 (deathTransition bd₀ ℚ 1 (Finsupp.single (bd₀.liftCrit σ₀₂) 1)) ≠
        Finsupp.single (bd₀.liftCrit σ₀₂) 1) := by
  intro D2 p₀₂ V₁ V₂ bd₂ D1 p₀₁ W₁ W₂ bd₁ q₀₁ U₁ U₂ bd₀
  let _ := Fintype.ofFinite (D2.CriticalCell V₁ 1)
  let _ := Fintype.ofFinite (D1.CriticalCell W₁ 0)
  have h2l : bd₂.lowerCell.1.1 = {0, 2} := congrArg Subtype.val bd₂.lowerCell_val
  have h2u : bd₂.upperCell.1.1 = {0, 1, 2} := congrArg Subtype.val bd₂.upperCell_val
  let e₀₁ : D2.CriticalCell V₁ 1 := ⟨⟨⟨{0, 1}, by decide⟩, by decide⟩,
    sing_crit_ne p₀₂ rfl rfl (by decide) (by decide)⟩
  have hup0 (α : D2.CriticalCell V₁ 1) : D2.upDownCoeff ℚ V₂ bd₂.lowerCell α.1 = 0 := by
    rw [D2.upDownCoeff_eq_ite_of_not_upper ℚ V₂ (fun _ h ↦ (D2.bot_pairs ▸ h).elim),
      ite_eq_right fun h : bd₂.lowerCell = α.1 ↦ bd₂.not_isCritical_fst_lower
        (bd₂.lowerCell_val ▸ (congrArg (fun x : D2.RealizationCell 1 ↦ x.1) h.symm) ▸ α.2)]
  have hdu0 : D2.downUpCoeff ℚ V₁ bd₂.lowerCell e₀₁.1 = 1 := by
    rw [D2.downUpCoeff_def, flow_sing ℚ p₀₂ bd₂.lowerCell_val.symm bd₂.upperCell_val.symm,
      Finsupp.add_apply, cell_val, D2.downUpStep_single_apply_of_pair ℚ V₁ (bd_mem bd₂),
      ite_eq_right (cell_ne' {0, 1} {0, 2} rfl h2l (by decide)), inc_triple ℚ bd₂.lowerCell
      (by decide : (0 : Fin 3) < 1) (by decide) h2u, inc_triple ℚ e₀₁.1 (a := (0 : Fin 3))
      (b := 1) (c := 2) (by decide) (by decide) h2u, h2l]; dsimp only [e₀₁]; norm_cast
  have hde01 : (deathTransition bd₂ ℚ 1 (Finsupp.single bd₂.lowerCrit 1)) e₀₁ = 1 := by
    simp [deathTransition_single_lowerCrit bd₂ ℚ, Finsupp.finsetSum_apply, Finsupp.single_apply,
      hdu0]
  have h1l : bd₁.lowerCell.1.1 = {0} := congrArg Subtype.val bd₁.lowerCell_val
  have h1u : bd₁.upperCell.1.1 = {0, 1} := congrArg Subtype.val bd₁.upperCell_val
  let v₁ : D1.CriticalCell W₁ 0 := ⟨⟨⟨{1}, by decide⟩, by decide⟩,
    sing_crit_ne p₀₁ rfl rfl (by decide) (by decide)⟩
  have hv₁ (α : D1.CriticalCell W₁ 0) : α = v₁ := CriticalCell.ext <| ((by decide : ∀ s : Finset
    (Fin 2), s.Nonempty → s.card = 1 → s = {0} ∨ s = {1}) _ α.1.1.2 α.1.2).resolve_left fun h0 ↦
    ((D1.isCriticalFace_iff.mp α.2) p₀₁ ((DiscreteGradientField.singleton_pairs p₀₁).symm ▸
      Set.mem_singleton _)).1 (Subtype.ext h0)
  have hbd1_s : bd₁.sign ℚ = -1 := by rw [BirthDeathPair.sign_def, inc_pair ℚ bd₁.lowerCell
    (a := (0 : Fin 2)) (b := 1) (by decide) h1u, h1l]; norm_cast
  have hdu1 : D1.downUpCoeff ℚ W₁ bd₁.lowerCell v₁.1 = 1 := by
    rw [D1.downUpCoeff_def, flow_sing ℚ p₀₁ bd₁.lowerCell_val.symm bd₁.upperCell_val.symm,
      step0_pair ℚ (γ := v₁.1) (β := bd₁.upperCell) (b := 1) (by decide) h1l rfl h1u
      (bd_mem bd₁), Finsupp.add_apply, cell_val, Finsupp.single_eq_same, h1l]
    dsimp only [v₁]; norm_cast
  have hdu2 : D1.downUpCoeff ℚ W₂ bd₁.lowerCell v₁.1 = 0 := by
    rw [D1.downUpCoeff_eq_ite_of_not_lower ℚ W₂ (fun _ h ↦ (D1.bot_pairs ▸ h).elim),
      ite_eq_right (cell_ne' {0} {1} h1l rfl (by decide))]
  have hbd1_eq : D1.morseBoundaryLinear ℚ W₂ 0 (Finsupp.single bd₁.upperCrit 1) =
      Finsupp.single (bd₁.liftCrit v₁) 1 - Finsupp.single bd₁.lowerCrit 1 := by
    rw [morseBoundaryLinear_snd_upperCrit bd₁ ℚ, hbd1_s]; dsimp only
    rw [Finset.sum_eq_single_of_mem v₁ (Finset.mem_univ _) (fun α _ h ↦ absurd (hv₁ α) h),
      hdu1, mul_one, neg_one_smul, neg_one_smul]; abel
  have hlit_ne (c : D1.CriticalCell W₁ 0 → ℚ) (hc0 : c v₁ ≠ -1) : (bd₁.sign ℚ • Finsupp.single
      bd₁.lowerCrit (1 : ℚ) + ∑ α : D1.CriticalCell W₁ 0, (bd₁.sign ℚ * c α) • Finsupp.single
      (bd₁.liftCrit α) (1 : ℚ)) ≠
      D1.morseBoundaryLinear ℚ W₂ 0 (Finsupp.single bd₁.upperCrit 1) := fun h ↦ hc0 <| by
    have hc := congrArg (· (bd₁.liftCrit v₁)) h
    simp only [Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_of_ne (bd₁.liftCrit_ne_lowerCrit v₁), mul_zero, zero_add, sum_lift,
      hbd1_s, hbd1_eq, Finsupp.sub_apply, Finsupp.single_eq_same, sub_zero] at hc; linarith
  have hhg0 : birthTransition bd₁ ℚ 0 (deathTransition bd₁ ℚ 0 (Finsupp.single bd₁.lowerCrit 1)) =
      Finsupp.single (bd₁.liftCrit v₁) 1 := by
    rw [deathTransition_single_lowerCrit bd₁ ℚ, Finset.sum_eq_single_of_mem v₁ (Finset.mem_univ _)
      (fun α _ h ↦ absurd (hv₁ α) h), hdu1, one_smul, birthTransition_single_ne bd₁ ℚ (by omega)]
  have hhg0_ne (s : ℚ) : birthTransition bd₁ ℚ 0 (deathTransition bd₁ ℚ 0
      (Finsupp.single bd₁.lowerCrit 1)) ≠ -Finsupp.single bd₁.lowerCrit 1 +
      s • Finsupp.single (bd₁.liftCrit v₁) 1 := fun h ↦ by
    have hc := congrArg (fun f : D1.MorseChain ℚ W₂ 0 ↦ f bd₁.lowerCrit) h
    simp [hhg0, Finsupp.single_eq_of_ne (bd₁.liftCrit_ne_lowerCrit v₁).symm] at hc
  have h0l : bd₀.lowerCell.1.1 = {0} := congrArg Subtype.val bd₀.lowerCell_val
  have h0u : bd₀.upperCell.1.1 = {0, 1} := congrArg Subtype.val bd₀.upperCell_val
  let σ₀₂ : D2.CriticalCell U₁ 1 := ⟨⟨⟨{0, 2}, by decide⟩, by decide⟩,
    sing_crit_ne q₀₁ rfl rfl (by decide) (by decide)⟩
  have hhg1 : (birthTransition bd₀ ℚ 1
      (deathTransition bd₀ ℚ 1 (Finsupp.single (bd₀.liftCrit σ₀₂) 1))) bd₀.upperCrit = -1 := by
    rw [deathTransition_single_ne bd₀ ℚ (bd₀.liftCrit σ₀₂)
        (fun h ↦ absurd (congrArg (·.1.1) h) (by rw [bd₀.liftCrit_coe]; decide))
        (fun h ↦ absurd (congrArg (·.1.1) h) (by rw [bd₀.liftCrit_coe]; decide)),
      show (⟨(bd₀.liftCrit σ₀₂).1, _⟩ : D2.CriticalCell U₁ 1) = σ₀₂ from CriticalCell.ext
        (congrArg (·.1.1) (bd₀.liftCrit_coe σ₀₂)), birthTransition_single_succ bd₀ ℚ σ₀₂,
      Finsupp.add_apply, Finsupp.single_eq_of_ne (bd₀.liftCrit_ne_upperCrit σ₀₂).symm, zero_add,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      upDown_ne_lift (V := U₁) (σ := σ₀₂.1) (τ := bd₀.upperCell) (va := bd₀.lowerCell)
        (vb := ⟨⟨{2}, by decide⟩, by decide⟩) ℚ (by decide : (0 : Fin 3) < 2) rfl
        (fun h ↦ (by decide : ({0, 2} : Finset (Fin 3)) ≠ {0, 1}) (h.trans h0u)) h0l rfl
        (sing_neq q₀₁ (·.upper) (by decide)) (bd_mem bd₀),
      D2.downUpFlow_single_eq_self_of_not_lower ℚ U₁ (sing_neq q₀₁ (·.lower)
        (s := ⟨{2}, by decide⟩) (by simp [q₀₁])),
      flow_sing ℚ q₀₁ bd₀.lowerCell_val.symm bd₀.upperCell_val.symm, step0_pair ℚ
        (γ := ⟨⟨{1}, by decide⟩, by decide⟩) (β := bd₀.upperCell) (b := 1) (by decide) h0l
        rfl h0u (bd_mem bd₀), inc_pair ℚ bd₀.lowerCell (by decide : (0 : Fin 3) < 1) h0u]
    simp only [Finsupp.add_apply, cell_val, h0l]; norm_cast
  refine ⟨exists_morse_sbot p₀₂, ⟨e₀₁, rfl, Finset.sum_eq_zero fun α _ ↦ by simp [hup0 α],
    hde01, fun h ↦ absurd (congrArg (· e₀₁) h) (by simp [hde01]), fun heq ↦ absurd
      (congrArg (· (bd₂.liftCrit e₀₁)) heq) (by simp only [Finsupp.sub_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne (bd₂.liftCrit_ne_lowerCrit e₀₁),
        mul_zero, zero_sub, sub_zero, sum_lift, hup0 e₀₁, morseBoundaryLinear_snd_upperCrit bd₂ ℚ,
        hdu0, mul_one, BirthDeathPair.sign_def, inc_triple ℚ bd₂.lowerCell (a := (0 : Fin 3))
        (b := 1) (c := 2) (by decide) (by decide) h2u, h2l]; norm_cast)⟩,
    exists_morse_sbot p₀₁, ⟨v₁, rfl, hbd1_s, hdu1, hdu2, hbd1_eq,
      hlit_ne _ (by rw [hdu2]; norm_num), hlit_ne _ (by rw [hdu1]; norm_num), hhg0,
      by simpa [sub_eq_add_neg] using hhg0_ne (-1), by simpa using hhg0_ne 1⟩,
    exists_morse_sbot q₀₁, ⟨σ₀₂, rfl, hhg1, fun h ↦ absurd (congrArg (· bd₀.upperCrit) h) (by
      rw [hhg1, Finsupp.single_eq_of_ne (bd₀.liftCrit_ne_upperCrit σ₀₂).symm]; norm_num)⟩⟩

/-- **Refutation of the converse of Lemma 3.7**:
on `Δ²` (`Fin 3`), two distinct discrete gradient fields `V₁ ≠ V₂` realized by discrete Morse
functions `f₁, f₂` have identical critical simplices in every degree (the unique critical cell is
`{2}` in degree `0`) and identity connectedness maps `h = g = id` over any ring `R`. -/
theorem lemma37_converse_false :
    let K : AbstractSimplicialComplex (Fin 3) := ⊤
    ∃ (f₁ f₂ : TauCeti.SetLike.Face K → ℝ)
      (hf₁ : K.IsDiscreteMorse f₁) (hf₂ : K.IsDiscreteMorse f₂),
      let V₁ := K.gradientFieldOfMorse hf₁
      let V₂ := K.gradientFieldOfMorse hf₂
      V₁ ≠ V₂ ∧
      (∀ c : TauCeti.SetLike.Face K, K.IsCriticalFace V₁ c ↔ K.IsCriticalFace V₂ c) ∧
      (∀ c : K.CriticalCell V₁ 0, c.1.1.1 = {2}) ∧
      (∀ c : K.CriticalCell V₂ 0, c.1.1.1 = {2}) ∧
      (∀ q ≥ 1, IsEmpty (K.CriticalCell V₁ q) ∧ IsEmpty (K.CriticalCell V₂ q)) ∧
      (∀ (R : Type v) [Ring R] (q : ℕ) (σ₁ : K.CriticalCell V₁ q) (σ₂ : K.CriticalCell V₂ q),
        connectednessCoeff K R V₁ V₂ q σ₁.1 σ₂.1 =
          (by classical exact if σ₁.1 = σ₂.1 then 1 else 0) ∧
        connectednessCoeff K R V₂ V₁ q σ₂.1 σ₁.1 =
          (by classical exact if σ₂.1 = σ₁.1 then 1 else 0)) := by
  intro K
  let g₁ : Finset (Fin 3) → ℕ := ridx [[{2}], [{1, 2}, {1}], [{0, 1}, {0}]]
  let g₂ : Finset (Fin 3) → ℕ := ridx [[{2}], [{0, 2}, {0}], [{0, 1}, {1}]]
  let P₁ : PL 3 := [({0}, {0, 1}), ({1}, {1, 2}), ({0, 2}, {0, 1, 2})]
  let P₂ : PL 3 := [({0}, {0, 2}), ({1}, {0, 1}), ({1, 2}, {0, 1, 2})]
  obtain ⟨f₁, hf₁, hV₁_mem, hcrit₁⟩ := gf_of_nat K g₁ P₁ (by decide) (by decide) (by decide)
  obtain ⟨f₂, hf₂, hV₂_mem, hcrit₂⟩ := gf_of_nat K g₂ P₂ (by decide) (by decide) (by decide)
  have h1 (σ) : K.IsCriticalFace (K.gradientFieldOfMorse hf₁) σ ↔ σ.1 = {2} := by
    rw [hcrit₁]; exact (by dsimp [P₁]; decide : ∀ s ∈ K, pairsAvoid P₁ s ↔ s = {2}) σ.1 σ.2
  have h2 (σ) : K.IsCriticalFace (K.gradientFieldOfMorse hf₂) σ ↔ σ.1 = {2} := by
    rw [hcrit₂]; exact (by dsimp [P₂]; decide : ∀ s ∈ K, pairsAvoid P₂ s ↔ s = {2}) σ.1 σ.2
  refine ⟨f₁, f₂, hf₁, hf₂, fun heq ↦ (by decide : (({0}, {0, 1}) : Finset (Fin 3) ×
      Finset (Fin 3)) ∉ P₂) ((hV₂_mem ⟨⟨{0}, by decide⟩, ⟨{0, 1}, by decide⟩, by decide,
      by decide⟩).mp (heq ▸ (hV₁_mem _).mpr (by decide))), fun c ↦ (h1 c).trans (h2 c).symm,
    fun c ↦ (h1 c.1.1).mp c.2, fun c ↦ (h2 c.1.1).mp c.2, fun _ _ ↦ ⟨⟨fun c ↦ by
      have hc := (h1 c.1.1).mp c.2; have h := c.1.2; rw [hc] at h; simp at h; omega⟩,
      ⟨fun c ↦ by have hc := (h2 c.1.1).mp c.2; have h := c.1.2; rw [hc] at h; simp at h; omega⟩⟩,
    fun R _ q σ₁ σ₂ ↦ ?_⟩
  cases q with
  | zero => rw [connectednessCoeff_zero, connectednessCoeff_zero,
      K.downUpCoeff_eq_ite_of_not_lower R _
        (not_lower hV₂_mem {2} ((h1 σ₁.1.1).mp σ₁.2) (by dsimp [P₂]; decide)),
      K.downUpCoeff_eq_ite_of_not_lower R _
        (not_lower hV₁_mem {2} ((h2 σ₂.1.1).mp σ₂.2) (by dsimp [P₁]; decide))]; exact ⟨rfl, rfl⟩
  | succ _ => have hc := (h1 σ₁.1.1).mp σ₁.2; have h := σ₁.1.2; rw [hc] at h; simp at h

/-- **Asymmetry of connectedness maps between chain-isomorphic Morse complexes (Section 5.1)**:
on the 4-vertex path `0 — 1 — 2 — 3`, `h = connectednessLinear K ℚ V₁ V₂` is a chain-complex
isomorphism `C_*^{V₁} ≅ C_*^{V₂}`, whereas `g₁ = connectednessLinear K ℚ V₂ V₁ 1 = 0`. -/
theorem prop55_iso_step_asymmetry :
    let K : AbstractSimplicialComplex (Fin 4) :=
      { faces := {s | s ∈ ([{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}] : List (Finset (Fin 4)))}
        isRelLowerSet_faces := fun {_} hs ↦
          ⟨(by decide : ∀ a ∈ ([{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}] :
              List (Finset (Fin 4))), a.Nonempty) _ hs,
           fun b htb hbn ↦ (by decide : ∀ a ∈ ([{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}] :
              List (Finset (Fin 4))), ∀ t ⊆ a, t.Nonempty → t ∈ _) _ hs b htb hbn⟩
        singleton_mem := fun v ↦ by fin_cases v <;> decide }
    ∃ (V₁ V₂ : K.DiscreteGradientField) (f₁ f₂ : TauCeti.SetLike.Face K → ℝ)
      (hf₁ : K.IsDiscreteMorse f₁) (hf₂ : K.IsDiscreteMorse f₂),
      K.gradientFieldOfMorse hf₁ = V₁ ∧ K.gradientFieldOfMorse hf₂ = V₂ ∧
      (∀ q : ℕ, (connectednessLinear K ℚ V₁ V₂ q).comp (K.morseBoundaryLinear ℚ V₁ q) =
        (K.morseBoundaryLinear ℚ V₂ q).comp (connectednessLinear K ℚ V₁ V₂ (q + 1))) ∧
      (∀ q : ℕ, ∃ inv : K.MorseChain ℚ V₂ q →ₗ[ℚ] K.MorseChain ℚ V₁ q,
        inv.comp (connectednessLinear K ℚ V₁ V₂ q) = LinearMap.id ∧
        (connectednessLinear K ℚ V₁ V₂ q).comp inv = LinearMap.id) ∧
      Nonempty (K.discreteMorseChainComplex ℚ V₁ ≅ K.discreteMorseChainComplex ℚ V₂) ∧
      Module.finrank ℚ (K.MorseChain ℚ V₁ 1) = 1 ∧
      Module.finrank ℚ (K.MorseChain ℚ V₂ 1) = 1 ∧
      connectednessLinear K ℚ V₂ V₁ 1 = 0 ∧
      ¬ Function.Bijective (connectednessLinear K ℚ V₂ V₁ 1) := by
  intro K
  let L : List (Finset (Fin 4)) := [{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}]
  let _ : DecidablePred (· ∈ K) := fun s ↦ decidable_of_iff (s ∈ L) Iff.rfl
  let g₁ : Finset (Fin 4) → ℕ := ridx [[{0}, {3}], [{0, 1}, {1}], [{1, 2}, {2}]]
  let g₂ : Finset (Fin 4) → ℕ := ridx [[{1}, {2}], [{0, 1}, {0}, {2, 3}, {3}]]
  let P₁ : PL 4 := [({1}, {0, 1}), ({2}, {1, 2})]
  let P₂ : PL 4 := [({0}, {0, 1}), ({3}, {2, 3})]
  obtain ⟨f₁, hf₁, hV₁_mem, hcrit₁⟩ := gf_of_nat K g₁ P₁ (by decide) (by decide) (by decide)
  obtain ⟨f₂, hf₂, hV₂_mem, hcrit₂⟩ := gf_of_nat K g₂ P₂ (by decide) (by decide) (by decide)
  let V₁ := K.gradientFieldOfMorse hf₁; let V₂ := K.gradientFieldOfMorse hf₂
  let e₀₁ : K.RealizationCell 1 := ⟨⟨{0, 1}, by decide⟩, by decide⟩
  let c₀ : K.CriticalCell V₁ 0 := ⟨⟨⟨{0}, by decide⟩, by decide⟩, (hcrit₁ _).mpr (by decide)⟩
  let c₃ : K.CriticalCell V₁ 0 := ⟨⟨⟨{3}, by decide⟩, by decide⟩, (hcrit₁ _).mpr (by decide)⟩
  let c₁ : K.CriticalCell V₂ 0 := ⟨⟨⟨{1}, by decide⟩, by decide⟩, (hcrit₂ _).mpr (by decide)⟩
  let c₂ : K.CriticalCell V₂ 0 := ⟨⟨⟨{2}, by decide⟩, by decide⟩, (hcrit₂ _).mpr (by decide)⟩
  let d₂₃ : K.CriticalCell V₁ 1 := ⟨⟨⟨{2, 3}, by decide⟩, by decide⟩, (hcrit₁ _).mpr (by decide)⟩
  let d₁₂ : K.CriticalCell V₂ 1 := ⟨⟨⟨{1, 2}, by decide⟩, by decide⟩, (hcrit₂ _).mpr (by decide)⟩
  have hc12 : c₁ ≠ c₂ := (by decide : ({1} : Finset (Fin 4)) ≠ {2}) ∘ CriticalCell.ext_iff.mp
  have hcr1_0 (α : K.CriticalCell V₁ 0) : α = c₀ ∨ α = c₃ := ((by dsimp [L, P₁]; decide : ∀ s ∈ L,
    s.card = 1 → pairsAvoid P₁ s → s = {0} ∨ s = {3}) _ α.1.1.2 α.1.2 ((hcrit₁ _).mp α.2)).imp
    CriticalCell.ext CriticalCell.ext
  have hcr2_0 (β : K.CriticalCell V₂ 0) : β = c₁ ∨ β = c₂ := ((by dsimp [L, P₂]; decide : ∀ s ∈ L,
    s.card = 1 → pairsAvoid P₂ s → s = {1} ∨ s = {2}) _ β.1.1.2 β.1.2 ((hcrit₂ _).mp β.2)).imp
    CriticalCell.ext CriticalCell.ext
  have hcr1_1 (σ : K.CriticalCell V₁ 1) : σ = d₂₃ := CriticalCell.ext ((by dsimp [L, P₁]; decide :
    ∀ s ∈ L, s.card = 2 → pairsAvoid P₁ s → s = {2, 3}) _ σ.1.1.2 σ.1.2 ((hcrit₁ _).mp σ.2))
  have hcr2_1 (τ : K.CriticalCell V₂ 1) : τ = d₁₂ := CriticalCell.ext ((by dsimp [L, P₂]; decide :
    ∀ s ∈ L, s.card = 2 → pairsAvoid P₂ s → s = {1, 2}) _ τ.1.1.2 τ.1.2 ((hcrit₂ _).mp τ.2))
  have hcr_ge2 (V) q (hq : q ≥ 2) : IsEmpty (K.CriticalCell V q) := ⟨fun σ ↦ by
    have := (by dsimp [L]; decide : ∀ s ∈ L, s.card ≤ 2) _ σ.1.1.2; have := σ.1.2; omega⟩
  have hh0_c0 : connectednessLinear K ℚ V₁ V₂ 0 (Finsupp.single c₀ 1) = Finsupp.single c₁ 1 := by
    ext β; rw [connectednessLinear_single_apply, connectednessCoeff_zero, K.downUpCoeff_def,
      flow0_pair ℚ (γ := c₁.1) (β := e₀₁) (by decide) rfl rfl rfl (pair_mem hV₂_mem {0} {0, 1} rfl
        rfl (by decide)), flow_pairs ℚ hV₂_mem {1} rfl (by dsimp [P₂]; decide)]
    rcases hcr2_0 β with rfl | rfl <;> simp [Finsupp.add_apply, c₀, c₁, c₂, Finset.singleton_inj]
  have hh0_c3 : connectednessLinear K ℚ V₁ V₂ 0 (Finsupp.single c₃ 1) = Finsupp.single c₂ 1 := by
    ext β; rw [connectednessLinear_single_apply, connectednessCoeff_zero, K.downUpCoeff_def,
      flow0_pair ℚ (γ := c₂.1) (β := d₂₃.1) (by decide) rfl rfl (Finset.pair_comm 2 3) (pair_mem
        hV₂_mem {3} {2, 3} rfl rfl (by decide)), flow_pairs ℚ hV₂_mem {2} rfl
        (by dsimp [P₂]; decide)]
    rcases hcr2_0 β with rfl | rfl <;> simp [Finsupp.add_apply, c₁, c₂, c₃, Finset.singleton_inj]
  have hflow1_2 : K.downUpFlow ℚ V₁ 0 (Finsupp.single c₂.1 1) =
      Finsupp.single c₂.1 1 + Finsupp.single c₁.1 1 + Finsupp.single c₀.1 1 := by
    rw [flow0_pair ℚ (γ := c₁.1) (β := d₁₂.1) (by decide : (2 : Fin 4) ≠ 1) rfl rfl
      (Finset.pair_comm 1 2) (pair_mem hV₁_mem {2} {1, 2} rfl rfl (by decide)), flow0_pair ℚ
      (γ := c₀.1) (β := e₀₁) (by decide : (1 : Fin 4) ≠ 0) rfl rfl (Finset.pair_comm 0 1)
      (pair_mem hV₁_mem {1} {0, 1} rfl rfl (by decide)), flow_pairs ℚ hV₁_mem {0} rfl
      (by dsimp [P₁]; decide), add_assoc]
  have hh1_d23 :
      connectednessLinear K ℚ V₁ V₂ 1 (Finsupp.single d₂₃ 1) = Finsupp.single d₁₂ 1 := by
    ext τ; rw [hcr2_1 τ, connectednessLinear_single_apply, connectednessCoeff_succ,
      upDown_ne_lift ℚ (va := c₂.1) (vb := c₃.1) (γ := c₂.1) (by decide : (2 : Fin 4) < 3) rfl
      (by decide : ({2, 3} : Finset (Fin 4)) ≠ {1, 2}) rfl rfl (not_upper hV₁_mem {2, 3} rfl
        (by dsimp [P₁]; decide)) (pair_mem hV₁_mem {2} {1, 2} rfl rfl (by decide)),
      flow_pairs ℚ hV₁_mem {3} rfl (by dsimp [P₁]; decide), hflow1_2,
      inc_pair ℚ c₂.1 (by decide : (1 : Fin 4) < 2) rfl, Finsupp.single_eq_same]
    simp only [Finsupp.add_apply, cell_val]; dsimp only [c₀, c₁, c₂, c₃]; norm_cast
  have hbd1_d23 : K.morseBoundaryLinear ℚ V₁ 0 (Finsupp.single d₂₃ 1) =
      Finsupp.single c₃ 1 - Finsupp.single c₀ 1 := by
    ext α; rw [K.morseBoundaryLinear_single_apply, K.morseBoundaryCoeff_def, bcell_pair (K := K) ℚ
      (by decide : (2 : Fin 4) < 3) rfl c₂.1 c₃.1 rfl rfl, map_sub, flow_pairs ℚ hV₁_mem {3} rfl
      (by dsimp [P₁]; decide), hflow1_2]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, cell_val, crit_val]
    rcases hcr1_0 α with rfl | rfl <;> (dsimp only [c₀, c₁, c₂, c₃]; norm_cast)
  have hbd2_d12 : K.morseBoundaryLinear ℚ V₂ 0 (Finsupp.single d₁₂ 1) =
      Finsupp.single c₂ 1 - Finsupp.single c₁ 1 := by
    ext β; rw [K.morseBoundaryLinear_single_apply, K.morseBoundaryCoeff_def, bcell_pair (K := K) ℚ
      (by decide : (1 : Fin 4) < 2) rfl c₁.1 c₂.1 rfl rfl, map_sub, flow_pairs ℚ hV₂_mem {2} rfl
      (by dsimp [P₂]; decide), flow_pairs ℚ hV₂_mem {1} rfl (by dsimp [P₂]; decide)]
    simp only [Finsupp.sub_apply, cell_val, crit_val]
  have hchain (q : ℕ) : (connectednessLinear K ℚ V₁ V₂ q).comp (K.morseBoundaryLinear ℚ V₁ q) =
      (K.morseBoundaryLinear ℚ V₂ q).comp (connectednessLinear K ℚ V₁ V₂ (q + 1)) :=
    Finsupp.lhom_ext' fun σ ↦ match q with
    | 0 => LinearMap.ext_ring (by simp [hcr1_1 σ, hbd1_d23, hh1_d23, hh0_c3, hh0_c0, hbd2_d12])
    | r + 1 => (hcr_ge2 V₁ (r + 2) (by omega)).elim σ
  let invMap : (q : ℕ) → K.MorseChain ℚ V₂ q →ₗ[ℚ] K.MorseChain ℚ V₁ q := fun
    | 0 => Finsupp.linearCombination ℚ fun β ↦ Finsupp.single (if β = c₁ then c₀ else c₃) 1
    | 1 => Finsupp.linearCombination ℚ fun _ ↦ Finsupp.single d₂₃ 1 | _ + 2 => 0
  have hinv (q : ℕ) : invMap q ∘ₗ connectednessLinear K ℚ V₁ V₂ q = LinearMap.id ∧
      connectednessLinear K ℚ V₁ V₂ q ∘ₗ invMap q = LinearMap.id := match q with
    | 0 => ⟨Finsupp.lhom_ext' fun α ↦ LinearMap.ext_ring (by rcases hcr1_0 α with rfl | rfl <;>
        simp [invMap, hh0_c0, hh0_c3, hc12.symm]), Finsupp.lhom_ext' fun β ↦ LinearMap.ext_ring
        (by rcases hcr2_0 β with rfl | rfl <;> simp [invMap, hh0_c0, hh0_c3, hc12.symm])⟩
    | 1 => ⟨Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring (by simp [hcr1_1 σ, invMap, hh1_d23]),
        Finsupp.lhom_ext' fun τ ↦ LinearMap.ext_ring (by simp [hcr2_1 τ, invMap, hh1_d23])⟩
    | r + 2 => ⟨Finsupp.lhom_ext' fun σ ↦ (hcr_ge2 V₁ (r + 2) (by omega)).elim σ,
        Finsupp.lhom_ext' fun σ ↦ (hcr_ge2 V₂ (r + 2) (by omega)).elim σ⟩
  have hid {A B C D : ModuleCat ℚ} (h₁ : A = B) (h₂ : D = C) {f : B ⟶ C} {g : C ⟶ B}
      (hc : f ≫ g = 𝟙 B) : (eqToHom h₁ ≫ f ≫ eqToHom h₂.symm) ≫
      (eqToHom h₂ ≫ g ≫ eqToHom h₁.symm) = 𝟙 A := by subst h₁; subst h₂; simp [hc]
  have hiso : Nonempty (K.discreteMorseChainComplex ℚ V₁ ≅ K.discreteMorseChainComplex ℚ V₂) :=
    ⟨HomologicalComplex.Hom.isoOfComponents (fun q ↦
      { hom := eqToHom (K.discreteMorseChainComplex_X ℚ V₁ q) ≫ ModuleCat.ofHom
          (connectednessLinear K ℚ V₁ V₂ q) ≫ eqToHom (K.discreteMorseChainComplex_X ℚ V₂ q).symm
        inv := eqToHom (K.discreteMorseChainComplex_X ℚ V₂ q) ≫ ModuleCat.ofHom (invMap q) ≫
          eqToHom (K.discreteMorseChainComplex_X ℚ V₁ q).symm
        hom_inv_id := hid _ _ (by rw [← ModuleCat.ofHom_comp, (hinv q).1, ModuleCat.ofHom_id])
        inv_hom_id := hid _ _ (by rw [← ModuleCat.ofHom_comp, (hinv q).2, ModuleCat.ofHom_id]) })
      fun _ j hij ↦ by
        rw [ComplexShape.down_Rel] at hij; subst hij; simp only [discreteMorseChainComplex_d,
          Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        conv_lhs => arg 2; rw [← Category.assoc, ← ModuleCat.ofHom_comp]
        conv_rhs => arg 2; rw [← Category.assoc, ← ModuleCat.ofHom_comp, hchain j]⟩
  have hg1_zero : connectednessLinear K ℚ V₂ V₁ 1 = 0 := Finsupp.lhom_ext' fun τ ↦
    LinearMap.ext_ring <| Finsupp.ext fun σ ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply,
        Finsupp.lsingle_apply, Finsupp.zero_apply, hcr2_1 τ, hcr1_1 σ,
        connectednessLinear_single_apply, connectednessCoeff_succ]
      rw [upDown_ne_lift ℚ (va := c₁.1) (vb := c₂.1) (γ := c₃.1) (by decide : (1 : Fin 4) < 2) rfl
          (by decide : ({1, 2} : Finset (Fin 4)) ≠ {2, 3}) rfl rfl (not_upper hV₂_mem {1, 2} rfl
            (by dsimp [P₂]; decide)) (pair_mem hV₂_mem {3} {2, 3} rfl rfl (by decide)),
        flow_pairs ℚ hV₂_mem {2} rfl (by dsimp [P₂]; decide),
        flow_pairs ℚ hV₂_mem {1} rfl (by dsimp [P₂]; decide)]
      simp [c₁, c₂, c₃, Finset.singleton_inj]
  exact ⟨V₁, V₂, f₁, f₂, hf₁, hf₂, rfl, rfl, hchain, fun q ↦ ⟨invMap q, hinv q⟩, hiso,
    finrank_one d₂₃ hcr1_1, finrank_one d₁₂ hcr2_1, hg1_zero, fun hbij ↦ by
      have ⟨_, hx⟩ := hbij.2 (Finsupp.single d₂₃ 1); simpa [hg1_zero] using congrArg (· d₂₃) hx⟩

/-- **Counterexamples to literal Lemma 3.3 Equations `(3)` and `(5)`**:
- **(Eq `(3)`)**: On `Δ²` with `({0}, {0, 1})`, `σ₀₂ = {0, 2}` has `n^{U₁}(σ₀₂, σ̃) = -1 ≠ 0`,
  refuting both the literal `+ k • ... n^{U₂}` formula and the `+` sign variant with `n^{U₁}`.
- **(Eq `(5)`)**: On `Δ²` with `({0, 2}, {0, 1, 2})`, summing over `α ∈ Cr₁(V₁)` using
  `n^{V₂}(α̃, α)` gives `0 ≠ ∂_1^{V₂}(α̃)`. -/
theorem lemma33_eq3_eq5_literal_counterexamples :
    let D2 : AbstractSimplicialComplex (Fin 3) := ⊤
    let q₀₁ : D2.PrimitiveVectorField :=
      ⟨⟨{0}, by decide⟩, ⟨{0, 1}, by decide⟩, by decide, by decide⟩
    let U₁ := DiscreteGradientField.singleton q₀₁; let U₂ : D2.DiscreteGradientField := ⊥
    let bd₀ : BirthDeathPair D2 U₁ U₂ 0 := ⟨q₀₁,
      (DiscreteGradientField.singleton_pairs q₀₁).symm ▸ Set.mem_singleton _,
      (D2.bot_pairs).symm ▸ Set.notMem_empty _,
      by rw [DiscreteGradientField.singleton_pairs, D2.bot_pairs]; ext x; simp, by decide⟩
    let p₀₂ : D2.PrimitiveVectorField :=
      ⟨⟨{0, 2}, by decide⟩, ⟨{0, 1, 2}, by decide⟩, by decide, by decide⟩
    let V₁ := DiscreteGradientField.singleton p₀₂; let V₂ : D2.DiscreteGradientField := ⊥
    let bd₂ : BirthDeathPair D2 V₁ V₂ 1 := ⟨p₀₂,
      (DiscreteGradientField.singleton_pairs p₀₂).symm ▸ Set.mem_singleton _,
      (D2.bot_pairs).symm ▸ Set.notMem_empty _,
      by rw [DiscreteGradientField.singleton_pairs, D2.bot_pairs]; ext x; simp, by decide⟩
    (∃ σ₀₂ : D2.CriticalCell U₁ 1, σ₀₂.1.1.1 = {0, 2} ∧
      D2.upDownCoeff ℚ U₁ σ₀₂.1 bd₀.upperCell = -1 ∧
      (let _ := Fintype.ofFinite (D2.CriticalCell U₁ 0)
      ((D2.morseBoundaryLinear ℚ U₁ 0 (Finsupp.single σ₀₂ 1)).mapDomain bd₀.liftCrit +
        D2.upDownCoeff ℚ U₁ σ₀₂.1 bd₀.upperCell •
          (bd₀.sign ℚ • Finsupp.single bd₀.lowerCrit (1 : ℚ) +
            ∑ α : D2.CriticalCell U₁ 0,
              (bd₀.sign ℚ * D2.downUpCoeff ℚ U₂ bd₀.lowerCell α.1) •
                Finsupp.single (bd₀.liftCrit α) (1 : ℚ))) ≠
        D2.morseBoundaryLinear ℚ U₂ 0 (Finsupp.single (bd₀.liftCrit σ₀₂) 1)) ∧
      (let _ := Fintype.ofFinite (D2.CriticalCell U₁ 0)
      ((D2.morseBoundaryLinear ℚ U₁ 0 (Finsupp.single σ₀₂ 1)).mapDomain bd₀.liftCrit +
        D2.upDownCoeff ℚ U₁ σ₀₂.1 bd₀.upperCell •
          (bd₀.sign ℚ • Finsupp.single bd₀.lowerCrit (1 : ℚ) +
            ∑ α : D2.CriticalCell U₁ 0,
              (bd₀.sign ℚ * D2.downUpCoeff ℚ U₁ bd₀.lowerCell α.1) •
                Finsupp.single (bd₀.liftCrit α) (1 : ℚ))) ≠
        D2.morseBoundaryLinear ℚ U₂ 0 (Finsupp.single (bd₀.liftCrit σ₀₂) 1))) ∧
    ((let _ := Fintype.ofFinite (D2.CriticalCell V₁ 1)
      ∑ α : D2.CriticalCell V₁ 1, D2.upDownCoeff ℚ V₂ bd₂.lowerCell α.1 •
        (D2.morseBoundaryLinear ℚ V₁ 0 (Finsupp.single α 1)).mapDomain bd₂.liftCrit) = 0 ∧
      D2.morseBoundaryLinear ℚ V₂ 0 (Finsupp.single bd₂.lowerCrit 1) ≠ 0) := by
  intro D2 q₀₁ U₁ U₂ bd₀ p₀₂ V₁ V₂ bd₂
  let _ := Fintype.ofFinite (D2.CriticalCell U₁ 0)
  let _ := Fintype.ofFinite (D2.CriticalCell V₁ 1)
  let σ₀₂ : D2.CriticalCell U₁ 1 := ⟨⟨⟨{0, 2}, by decide⟩, by decide⟩,
    sing_crit_ne q₀₁ rfl rfl (by decide) (by decide)⟩
  have h0l : bd₀.lowerCell.1.1 = {0} := congrArg Subtype.val bd₀.lowerCell_val
  have h0u : bd₀.upperCell.1.1 = {0, 1} := congrArg Subtype.val bd₀.upperCell_val
  have hup02 : D2.upDownCoeff ℚ U₁ σ₀₂.1 bd₀.upperCell = -1 := by
    rw [upDown_ne_lift (V := U₁) (σ := σ₀₂.1) (τ := bd₀.upperCell) (va := bd₀.lowerCell)
        (vb := ⟨⟨{2}, by decide⟩, by decide⟩) ℚ (by decide : (0 : Fin 3) < 2) rfl
        (fun h ↦ (by decide : ({0, 2} : Finset (Fin 3)) ≠ {0, 1}) (h.trans h0u)) h0l rfl
        (sing_neq q₀₁ (·.upper) (by decide)) (bd_mem bd₀),
      D2.downUpFlow_single_eq_self_of_not_lower ℚ U₁ (sing_neq q₀₁ (·.lower)
        (s := ⟨{2}, by decide⟩) (by simp [q₀₁])),
      flow_sing ℚ q₀₁ bd₀.lowerCell_val.symm bd₀.upperCell_val.symm, step0_pair ℚ
        (γ := ⟨⟨{1}, by decide⟩, by decide⟩) (β := bd₀.upperCell) (b := 1) (by decide) h0l
        rfl h0u (bd_mem bd₀), inc_pair ℚ bd₀.lowerCell (by decide : (0 : Fin 3) < 1) h0u]
    simp only [Finsupp.add_apply, cell_val, h0l]; norm_cast
  have heq3 (c : D2.CriticalCell U₁ 0 → ℚ) :
      ((D2.morseBoundaryLinear ℚ U₁ 0 (Finsupp.single σ₀₂ 1)).mapDomain bd₀.liftCrit +
        D2.upDownCoeff ℚ U₁ σ₀₂.1 bd₀.upperCell •
          (bd₀.sign ℚ • Finsupp.single bd₀.lowerCrit (1 : ℚ) +
            ∑ α : D2.CriticalCell U₁ 0,
              (bd₀.sign ℚ * c α) • Finsupp.single (bd₀.liftCrit α) (1 : ℚ))) ≠
        D2.morseBoundaryLinear ℚ U₂ 0 (Finsupp.single (bd₀.liftCrit σ₀₂) 1) := by
    intro h
    have hc := congrArg (fun f : D2.MorseChain ℚ U₂ 0 ↦ f bd₀.lowerCrit) h
    have hm1 : ((D2.morseBoundaryLinear ℚ U₁ 0 (Finsupp.single σ₀₂ 1)).mapDomain bd₀.liftCrit)
        bd₀.lowerCrit = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨α, hα⟩ ↦ bd₀.liftCrit_ne_lowerCrit α hα
    have hsum : (∑ α : D2.CriticalCell U₁ 0,
        ((bd₀.sign ℚ * c α) • Finsupp.single (bd₀.liftCrit α) (1 : ℚ))) bd₀.lowerCrit = 0 := by
      simp only [Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun α _ ↦ by
        rw [Finsupp.single_eq_of_ne (bd₀.liftCrit_ne_lowerCrit α).symm, mul_zero]
    have hs : bd₀.sign ℚ = -1 := by
      rw [BirthDeathPair.sign_def, inc_pair ℚ bd₀.lowerCell (a := (0 : Fin 3)) (b := 1)
        (by decide) h0u, h0l]; norm_cast
    have hm2 : (D2.morseBoundaryLinear ℚ U₂ 0 (Finsupp.single (bd₀.liftCrit σ₀₂) 1))
        bd₀.lowerCrit = -1 := by
      rw [D2.morseBoundaryLinear_single_apply, D2.morseBoundaryCoeff_def, bd₀.liftCrit_coe,
        bd₀.lowerCrit_val, bcell_pair ℚ (by decide : (0 : Fin 3) < 2) rfl
          bd₀.lowerCell ⟨⟨{2}, by decide⟩, by decide⟩ h0l rfl, map_sub,
        D2.downUpFlow_single_eq_self_of_not_lower ℚ U₂ (fun _ hm ↦ (D2.bot_pairs ▸ hm).elim),
        D2.downUpFlow_single_eq_self_of_not_lower ℚ U₂ (fun _ hm ↦ (D2.bot_pairs ▸ hm).elim)]
      simp only [Finsupp.sub_apply, cell_val, h0l]
      norm_cast
    simp only [Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same, mul_one, hup02, hs, hm1, hm2] at hc
    rw [Finsupp.finsetSum_apply] at hc
    have hsum' : (∑ x : D2.CriticalCell U₁ 0,
        ((-(1 : ℚ) * c x) • Finsupp.single (bd₀.liftCrit x) (1 : ℚ)) bd₀.lowerCrit) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by
        simp [Finsupp.single_eq_of_ne (bd₀.liftCrit_ne_lowerCrit α).symm]
    rw [hsum'] at hc
    norm_num at hc
  have hup0 : ∀ α : D2.CriticalCell V₁ 1, D2.upDownCoeff ℚ V₂ bd₂.lowerCell α.1 = 0 := fun α ↦ by
    rw [D2.upDownCoeff_eq_ite_of_not_upper ℚ V₂ (fun _ hm ↦ (D2.bot_pairs ▸ hm).elim),
      ite_eq_right fun h : bd₂.lowerCell = α.1 ↦ bd₂.not_isCritical_fst_lower
        (bd₂.lowerCell_val ▸ (congrArg (fun x : D2.RealizationCell 1 ↦ x.1) h.symm) ▸ α.2)]
  have hm2_ne : D2.morseBoundaryLinear ℚ V₂ 0 (Finsupp.single bd₂.lowerCrit 1) ≠ 0 := by
    intro h
    let v₂ : D2.CriticalCell V₂ 0 := ⟨⟨⟨{2}, by decide⟩, by decide⟩, D2.isCriticalFace_bot _⟩
    have hc := congrArg (fun f : D2.MorseChain ℚ V₂ 0 ↦ f v₂) h
    have h2l : bd₂.lowerCell.1.1 = {0, 2} := congrArg Subtype.val bd₂.lowerCell_val
    rw [Finsupp.zero_apply, D2.morseBoundaryLinear_single_apply, D2.morseBoundaryCoeff_def,
      bd₂.lowerCrit_val, bcell_pair ℚ (by decide : (0 : Fin 3) < 2) h2l
        ⟨⟨{0}, by decide⟩, by decide⟩ v₂.1 rfl rfl, map_sub,
      D2.downUpFlow_single_eq_self_of_not_lower ℚ V₂ (fun _ hm ↦ (D2.bot_pairs ▸ hm).elim),
      D2.downUpFlow_single_eq_self_of_not_lower ℚ V₂ (fun _ hm ↦ (D2.bot_pairs ▸ hm).elim)] at hc
    simp only [Finsupp.sub_apply, cell_val, v₂] at hc
    norm_num at hc
  exact ⟨⟨σ₀₂, rfl, hup02, heq3 _, heq3 _⟩,
    Finset.sum_eq_zero fun α _ ↦ by simp [hup0 α], hm2_ne⟩

private lemma finite_sdiff_of_transitivelyConnected {ι : Type*}
    {K : AbstractSimplicialComplex ι} {f₁ f₂ : MorseFunction K}
    (h : TransitivelyConnected K f₁ f₂) :
    ((K.gradientFieldOfMorse f₁.2).pairs \ (K.gradientFieldOfMorse f₂.2).pairs).Finite := by
  rw [transitivelyConnected_def] at h
  induction h with
  | refl => simp
  | @tail b c _ hbc ih =>
    have hstep : ((K.gradientFieldOfMorse b.2).pairs \
        (K.gradientFieldOfMorse c.2).pairs).Finite := by
      rw [isBirthDeathTransitionStep_iff] at hbc
      rcases hbc with heq | ⟨s⟩
      · rw [heq, Set.sdiff_self]; exact Set.finite_empty
      · rcases s with bd | bd
        · have hsub : (K.gradientFieldOfMorse b.2).pairs \
              (K.gradientFieldOfMorse c.2).pairs ⊆ {bd.pair} := by
            intro p hp
            rw [Set.mem_sdiff, bd.pairs_eq, Set.mem_insert_iff] at hp
            exact hp.1.resolve_right hp.2
          exact (Set.finite_singleton bd.pair).subset hsub
        · exact Set.finite_empty.subset fun _ hp ↦ (hp.2 (bd.le hp.1)).elim
    refine (ih.union hstep).subset fun p hp ↦ ?_
    by_cases hb : p ∈ (K.gradientFieldOfMorse b.2).pairs
    · exact Or.inr ⟨hb, hp.2⟩
    · exact Or.inl ⟨hp.1, hb⟩

/-- **Counterexample to literal Theorem 5.6 without `[Finite (TauCeti.SetLike.Face K)]`**:
on an infinite disjoint union of edges over `ℕ`, a genuine discrete Morse function `f` induces
infinitely many gradient pairs, so no finite sequence of `IsBirthDeathTransitionStep` steps can
connect `f` to `K.dimDiscreteMorse` (`⊥`), refuting `∀ f₁ f₂, TransitivelyConnected K f₁ f₂`. -/
theorem theorem56_infinite_false :
    let K : AbstractSimplicialComplex ℕ :=
      { faces := {s | ∃ n : ℕ, s = {2 * n} ∨ s = {2 * n + 1} ∨ s = {2 * n, 2 * n + 1}}
        isRelLowerSet_faces := by
          rintro s ⟨n, rfl | rfl | rfl⟩
          · refine ⟨Finset.singleton_nonempty _, fun t hts ht ↦ ⟨n, Or.inl ?_⟩⟩
            exact (Finset.subset_singleton_iff.mp hts).resolve_left ht.ne_empty
          · refine ⟨Finset.singleton_nonempty _, fun t hts ht ↦ ⟨n, Or.inr (Or.inl ?_)⟩⟩
            exact (Finset.subset_singleton_iff.mp hts).resolve_left ht.ne_empty
          · refine ⟨Finset.insert_nonempty _ _, fun t hts ht ↦ ⟨n, ?_⟩⟩
            by_cases h0 : 2 * n ∈ t <;> by_cases h1 : 2 * n + 1 ∈ t
            · refine Or.inr (Or.inr (Finset.Subset.antisymm hts ?_))
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact h0
              · rw [Finset.mem_singleton.mp hx']; exact h1
            · refine Or.inl (Finset.Subset.antisymm (fun x hx ↦ ?_) (by simpa))
              rcases Finset.mem_insert.mp (hts hx) with rfl | hx'
              · exact Finset.mem_singleton_self _
              · exact absurd (Finset.mem_singleton.mp hx' ▸ hx) h1
            · refine Or.inr (Or.inl (Finset.Subset.antisymm (fun x hx ↦ ?_) (by simpa)))
              rcases Finset.mem_insert.mp (hts hx) with rfl | hx'
              · exact absurd hx h0
              · exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp hx')
            · exfalso
              obtain ⟨x, hx⟩ := ht
              rcases Finset.mem_insert.mp (hts hx) with rfl | hx'
              · exact h0 hx
              · exact h1 (Finset.mem_singleton.mp hx' ▸ hx)
        singleton_mem := fun v ↦ by
          refine ⟨v / 2, ?_⟩
          rcases Nat.mod_two_eq_zero_or_one v with h | h
          · left; congr 1; omega
          · right; left; congr 1; omega }
    ∃ (f : TauCeti.SetLike.Face K → ℝ) (hf : K.IsDiscreteMorse f),
      ¬ TransitivelyConnected K ⟨f, hf⟩
          ⟨K.dimDiscreteMorse, K.isDiscreteMorse_dimDiscreteMorse⟩ ∧
      ¬ (∀ f₁ f₂ : MorseFunction K, TransitivelyConnected K f₁ f₂) := by
  intro K
  classical
  let f : TauCeti.SetLike.Face K → ℝ := fun s ↦
    if s.1.card = 2 then 1 else if ∃ n : ℕ, s.1 = {2 * n} then 2 else 0
  have hpair_mem (n : ℕ) : {2 * n, 2 * n + 1} ∈ K := ⟨n, Or.inr (Or.inr rfl)⟩
  have hsingle_even (n : ℕ) : {2 * n} ∈ K := ⟨n, Or.inl rfl⟩
  have hf_odd (m : ℕ) (hm : {2 * m + 1} ∈ K) : f ⟨{2 * m + 1}, hm⟩ = 0 := by
    dsimp only [f]
    simp only [Finset.card_singleton, OfNat.one_ne_ofNat, ↓reduceIte, Finset.singleton_inj,
      ite_eq_right_iff]
    rintro ⟨n, hn⟩; omega
  have hf_pair (m : ℕ) (hm : {2 * m, 2 * m + 1} ∈ K) : f ⟨{2 * m, 2 * m + 1}, hm⟩ = 1 := by
    dsimp only [f]
    simp [Finset.card_pair (by omega : 2 * m ≠ 2 * m + 1)]
  have hf_bad_coface {σ τ : TauCeti.SetLike.Face K} (hτ : τ ∈ K.cofaceBadSet f σ) :
      ∃ n : ℕ, σ.1 = {2 * n} ∧ τ.1 = {2 * n, 2 * n + 1} := by
    rw [K.mem_cofaceBadSet_iff] at hτ
    rcases τ.2 with ⟨m, hm | hm | hm⟩ <;> rcases σ.2 with ⟨n, hs | hs | hs⟩
    · have := hτ.2.1; simp [hm, hs] at this
    · have := hτ.2.1; simp [hm, hs] at this
    · have := hτ.2.1; simp [hm, hs, Finset.card_pair (by omega : 2 * n ≠ 2 * n + 1)] at this
    · have := hτ.2.1; simp [hm, hs] at this
    · have := hτ.2.1; simp [hm, hs] at this
    · have := hτ.2.1; simp [hm, hs, Finset.card_pair (by omega : 2 * n ≠ 2 * n + 1)] at this
    · have hsub := hτ.1.subset (by rw [hs]; exact Finset.mem_singleton_self _)
      rw [hm, Finset.mem_insert, Finset.mem_singleton] at hsub
      have hmn : m = n := by omega
      subst hmn; exact ⟨m, hs, hm⟩
    · have hsub := hτ.1.subset (by rw [hs]; exact Finset.mem_singleton_self _)
      rw [hm, Finset.mem_insert, Finset.mem_singleton] at hsub
      have hmn : m = n := by omega
      subst hmn
      have hfv := hτ.2.2
      have he1 : f τ = 1 := by
        have h' : {2 * m, 2 * m + 1} ∈ K := hm ▸ τ.2
        calc f τ = f ⟨{2 * m, 2 * m + 1}, h'⟩ := congrArg f (Subtype.ext hm)
          _ = 1 := hf_pair m h'
      have he0 : f σ = 0 := by
        have h' : {2 * m + 1} ∈ K := hs ▸ σ.2
        calc f σ = f ⟨{2 * m + 1}, h'⟩ := congrArg f (Subtype.ext hs)
          _ = 0 := hf_odd m h'
      linarith
    · have := hτ.2.1
      simp [hm, hs, Finset.card_pair (by omega : 2 * m ≠ 2 * m + 1),
        Finset.card_pair (by omega : 2 * n ≠ 2 * n + 1)] at this
  have hf : K.IsDiscreteMorse f := by
    rw [K.isDiscreteMorse_iff]
    intro σ
    refine ⟨fun τ₁ h₁ τ₂ h₂ ↦ ?_, fun ν₁ h₁ ν₂ h₂ ↦ ?_⟩
    · obtain ⟨n₁, hs₁, ht₁⟩ := hf_bad_coface h₁
      obtain ⟨n₂, hs₂, ht₂⟩ := hf_bad_coface h₂
      have heq := Finset.singleton_injective (hs₁.symm.trans hs₂)
      have hn : n₁ = n₂ := by omega
      exact Subtype.ext (ht₁.trans (by rw [hn]; exact ht₂.symm))
    · rw [K.mem_faceBadSet_iff] at h₁ h₂
      obtain ⟨n₁, hv₁, hs₁⟩ := hf_bad_coface (K.mem_cofaceBadSet_iff.mpr h₁)
      obtain ⟨n₂, hv₂, hs₂⟩ := hf_bad_coface (K.mem_cofaceBadSet_iff.mpr h₂)
      have hn : n₁ = n₂ := by
        have hmem : 2 * n₁ ∈ ({2 * n₂, 2 * n₂ + 1} : Finset ℕ) := by
          rw [← hs₂, hs₁, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl rfl
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        omega
      exact Subtype.ext (hv₁.trans (by rw [hn]; exact hv₂.symm))
  let pn : ℕ → K.PrimitiveVectorField := fun n ↦
    ⟨⟨{2 * n}, hsingle_even n⟩, ⟨{2 * n, 2 * n + 1}, hpair_mem n⟩,
      by simp, by simp [Finset.card_pair (by omega : 2 * n ≠ 2 * n + 1)]⟩
  have hpn_inj : Function.Injective pn := fun m n h ↦ by
    have heq : ({2 * m} : Finset ℕ) = {2 * n} := congrArg (fun p ↦ p.lower.1) h
    have := Finset.singleton_injective heq
    omega
  have hpn_mem (n : ℕ) : pn n ∈ (K.gradientFieldOfMorse hf).pairs := by
    rw [K.gradientFieldOfMorse_pairs hf, K.mem_gradientPairs_iff]
    dsimp only [f, pn]
    simp [Finset.card_pair (by omega : 2 * n ≠ 2 * n + 1)]
  have hinf : (K.gradientFieldOfMorse hf).pairs.Infinite :=
    (Set.infinite_range_of_injective hpn_inj).mono (by
      rintro _ ⟨n, rfl⟩
      exact hpn_mem n)
  let f₀ : MorseFunction K := ⟨K.dimDiscreteMorse, K.isDiscreteMorse_dimDiscreteMorse⟩
  have hnot : ¬ TransitivelyConnected K ⟨f, hf⟩ f₀ := fun hconn ↦ by
    have hfin := finite_sdiff_of_transitivelyConnected hconn
    have hbot : (K.gradientFieldOfMorse f₀.2).pairs = ∅ := by
      have hdim : K.gradientFieldOfMorse f₀.2 = ⊥ := K.gradientFieldOfMorse_dimDiscreteMorse
      rw [hdim, K.bot_pairs]
    rw [hbot, Set.sdiff_empty] at hfin
    exact hinf hfin
  exact ⟨f, hf, hnot, fun hall ↦ hnot (hall ⟨f, hf⟩ f₀)⟩

end Papers.arxiv_2508_15736
