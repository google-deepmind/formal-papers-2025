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

public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorseComplex

/-!
# Birth-Death Pairs and Single-Pair Morse Boundary Coefficient

Formalization of the single-pair birth-death data (`V₁ = insert p V₂`, `p ∉ V₂.pairs`), critical
simplex bijections, cardinalities, incidence sign `k = [σ̃ : α̃] ∈ {±1}`, and direct Morse
boundary coefficient `n^{V₂}(σ̃, α̃) = k` for Section 3 of Chong Zheng,
*Connecting Discrete Morse Functions via Birth-Death Transitions* (`arXiv:2508.15736v2`).

## Main declarations

- `Papers.arxiv_2508_15736.BirthDeathPair`,
  `Papers.arxiv_2508_15736.BirthDeathPair.ofErase`:
  single-pair birth-death data `V₁ = insert p V₂` with `p ∉ V₂.pairs`.
- `Papers.arxiv_2508_15736.BirthDeathPair.liftCrit`,
  `Papers.arxiv_2508_15736.BirthDeathPair.critEquivOfNe`,
  `Papers.arxiv_2508_15736.BirthDeathPair.card_criticalCell_eq_of_ne`,
  `Papers.arxiv_2508_15736.BirthDeathPair.card_criticalCell_lower`,
  `Papers.arxiv_2508_15736.BirthDeathPair.card_criticalCell_upper`:
  canonical identification and cardinalities of critical simplices across `V₁` and `V₂`.
- `Papers.arxiv_2508_15736.BirthDeathPair.sign`,
  `Papers.arxiv_2508_15736.BirthDeathPair.sign_mul_self`,
  `Papers.arxiv_2508_15736.BirthDeathPair.morseBoundaryCoeff_pair`:
  simplicial incidence sign `k = [σ̃ : α̃]` and uniqueness of the direct Morse boundary path
  `σ̃ ↘ α̃` in `V₂`.
-/

public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex

universe u v

namespace Papers.arxiv_2508_15736

section BirthDeathPair

variable {ι : Type u}

/-- Sharp single-pair birth-death transition data linking `V₁` and `V₂`:
`V₁.pairs = insert pair V₂.pairs` with `pair ∉ V₂.pairs`, where `pair` matches an `m`-cell
`lowerCell` (`α̃`) with an `(m + 1)`-cell `upperCell` (`σ̃`, so `i = m + 1`). -/
@[ext]
structure BirthDeathPair (K : AbstractSimplicialComplex ι)
    (V₁ V₂ : K.DiscreteGradientField) (m : ℕ) where
  /-- The primitive vector field cancelling `(α̃, σ̃)`. -/
  pair : K.PrimitiveVectorField
  /-- `pair` belongs to `V₁.pairs`. -/
  mem_fst : pair ∈ V₁.pairs
  /-- `pair` is absent from `V₂.pairs`. -/
  notMem_snd : pair ∉ V₂.pairs
  /-- `V₁` is obtained from `V₂` by inserting `pair`. -/
  pairs_eq : V₁.pairs = insert pair V₂.pairs
  /-- `pair.lower` is an `m`-dimensional cell (`card = m + 1`). -/
  lower_card : pair.lower.1.card = m + 1

namespace BirthDeathPair

variable {K : AbstractSimplicialComplex ι} {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}

/-- Erase one pair `p ∈ V.pairs` to form a `BirthDeathPair` relating `V` and `V.erase p`. -/
def ofErase (V : K.DiscreteGradientField) {p : K.PrimitiveVectorField} (hp : p ∈ V.pairs) :
    BirthDeathPair K V (V.erase p) (p.lower.1.card - 1) where
  pair := p
  mem_fst := hp
  notMem_snd := by
    rw [DiscreteGradientField.erase_pairs]
    exact fun h ↦ h.2 rfl
  pairs_eq := by
    rw [DiscreteGradientField.erase_pairs, Set.insert_sdiff_self_of_mem hp]
  lower_card := by
    have hpos : 0 < p.lower.1.card := Finset.card_pos.mpr (K.isRelLowerSet_faces p.lower.2).1
    omega

/-- Underlying `m`-cell `α̃ = bd.pair.lower`. -/
def lowerCell (bd : BirthDeathPair K V₁ V₂ m) : K.RealizationCell m :=
  ⟨bd.pair.lower, bd.lower_card⟩

/-- Underlying `(m + 1)`-cell `σ̃ = bd.pair.upper`. -/
def upperCell (bd : BirthDeathPair K V₁ V₂ m) : K.RealizationCell (m + 1) :=
  ⟨bd.pair.upper, by rw [bd.pair.card_eq, bd.lower_card]⟩

@[simp]
theorem lowerCell_val (bd : BirthDeathPair K V₁ V₂ m) : bd.lowerCell.1 = bd.pair.lower := by rfl

@[simp]
theorem upperCell_val (bd : BirthDeathPair K V₁ V₂ m) : bd.upperCell.1 = bd.pair.upper := by rfl

/-- Inclusion `bd.lowerCell ⊆ bd.upperCell`. -/
theorem lower_subset_upper (bd : BirthDeathPair K V₁ V₂ m) :
    bd.lowerCell.1.1 ⊆ bd.upperCell.1.1 :=
  bd.pair.subset

/-- `V₂ ≤ V₁` for any birth-death pair `(V₁, V₂)`. -/
theorem le (bd : BirthDeathPair K V₁ V₂ m) : V₂ ≤ V₁ :=
  discreteGradientField_le_iff.mpr (by rw [bd.pairs_eq]; exact Set.subset_insert _ _)

private theorem matching_disjoint_of_mem_snd (bd : BirthDeathPair K V₁ V₂ m)
    {q : K.PrimitiveVectorField} (hq : q ∈ V₂.pairs) :
    bd.pair.lower ≠ q.lower ∧ bd.pair.lower ≠ q.upper ∧
      bd.pair.upper ≠ q.lower ∧ bd.pair.upper ≠ q.upper := by
  have hne : bd.pair ≠ q := fun h ↦ bd.notMem_snd (h ▸ hq)
  exact (K.isMatching_iff.mp V₁.isMatching) bd.pair bd.mem_fst q (bd.le hq) hne

/-- `α̃` is `V₂`-critical. -/
theorem lower_isCritical_snd (bd : BirthDeathPair K V₁ V₂ m) :
    K.IsCriticalFace V₂ bd.pair.lower := by
  rw [K.isCriticalFace_iff]
  intro q hq
  obtain ⟨h1, h2, _, _⟩ := bd.matching_disjoint_of_mem_snd hq
  exact ⟨h1, h2⟩

/-- `σ̃` is `V₂`-critical. -/
theorem upper_isCritical_snd (bd : BirthDeathPair K V₁ V₂ m) :
    K.IsCriticalFace V₂ bd.pair.upper := by
  rw [K.isCriticalFace_iff]
  intro q hq
  obtain ⟨_, _, h3, h4⟩ := bd.matching_disjoint_of_mem_snd hq
  exact ⟨h3, h4⟩

/-- `α̃` as a `V₂`-critical `m`-cell. -/
def lowerCrit (bd : BirthDeathPair K V₁ V₂ m) : K.CriticalCell V₂ m :=
  ⟨bd.lowerCell, bd.lower_isCritical_snd⟩

/-- `σ̃` as a `V₂`-critical `(m + 1)`-cell. -/
def upperCrit (bd : BirthDeathPair K V₁ V₂ m) : K.CriticalCell V₂ (m + 1) :=
  ⟨bd.upperCell, bd.upper_isCritical_snd⟩

@[simp]
theorem lowerCrit_val (bd : BirthDeathPair K V₁ V₂ m) : bd.lowerCrit.1 = bd.lowerCell := by rfl

@[simp]
theorem upperCrit_val (bd : BirthDeathPair K V₁ V₂ m) : bd.upperCrit.1 = bd.upperCell := by rfl

/-- `α̃` is not `V₁`-critical. -/
theorem not_isCritical_fst_lower (bd : BirthDeathPair K V₁ V₂ m) :
    ¬ K.IsCriticalFace V₁ bd.pair.lower := fun h ↦
  ((K.isCriticalFace_iff.mp h) bd.pair bd.mem_fst).1 rfl

/-- `σ̃` is not `V₁`-critical. -/
theorem not_isCritical_fst_upper (bd : BirthDeathPair K V₁ V₂ m) :
    ¬ K.IsCriticalFace V₁ bd.pair.upper := fun h ↦
  ((K.isCriticalFace_iff.mp h) bd.pair bd.mem_fst).2 rfl

/-- Embed any `V₁`-critical `q`-cell into `K.CriticalCell V₂ q`. -/
def liftCrit (bd : BirthDeathPair K V₁ V₂ m) {q : ℕ} (σ : K.CriticalCell V₁ q) :
    K.CriticalCell V₂ q :=
  ⟨σ.1, K.isCriticalFace_anti bd.le σ.2⟩

@[simp]
theorem liftCrit_coe (bd : BirthDeathPair K V₁ V₂ m) {q : ℕ} (σ : K.CriticalCell V₁ q) :
    (bd.liftCrit σ).1 = σ.1 := by rfl

theorem liftCrit_injective (bd : BirthDeathPair K V₁ V₂ m) {q : ℕ} :
    Function.Injective (bd.liftCrit (q := q)) := fun σ₁ σ₂ h ↦
  CriticalCell.ext <| by
    have := congrArg (fun x : K.CriticalCell V₂ q ↦ x.1.1) h
    simpa only [bd.liftCrit_coe] using congrArg Subtype.val this

/-- Lifted `V₁`-critical `m`-cells never coincide with `bd.lowerCrit`. -/
theorem liftCrit_ne_lowerCrit (bd : BirthDeathPair K V₁ V₂ m) (α : K.CriticalCell V₁ m) :
    bd.liftCrit α ≠ bd.lowerCrit := by
  intro h
  have heq : α.1.1 = bd.pair.lower := congrArg (fun x : K.CriticalCell V₂ m ↦ x.1.1) h
  exact bd.not_isCritical_fst_lower (heq ▸ α.2)

/-- Lifted `V₁`-critical `(m + 1)`-cells never coincide with `bd.upperCrit`. -/
theorem liftCrit_ne_upperCrit (bd : BirthDeathPair K V₁ V₂ m) (σ : K.CriticalCell V₁ (m + 1)) :
    bd.liftCrit σ ≠ bd.upperCrit := by
  intro h
  have heq : σ.1.1 = bd.pair.upper := congrArg (fun x : K.CriticalCell V₂ (m + 1) ↦ x.1.1) h
  exact bd.not_isCritical_fst_upper (heq ▸ σ.2)

/-- A `V₂`-critical face distinct from `α̃` and `σ̃` remains `V₁`-critical. -/
theorem isCritical_fst_of_snd (bd : BirthDeathPair K V₁ V₂ m) {σ : TauCeti.SetLike.Face K}
    (hcrit : K.IsCriticalFace V₂ σ) (hl : σ ≠ bd.pair.lower) (hu : σ ≠ bd.pair.upper) :
    K.IsCriticalFace V₁ σ := by
  rw [K.isCriticalFace_iff]
  intro q hq
  rw [bd.pairs_eq, Set.mem_insert_iff] at hq
  rcases hq with rfl | hq
  · exact ⟨hl, hu⟩
  · exact (K.isCriticalFace_iff.mp hcrit) q hq

/-- Every `V₂`-critical `m`-cell distinct from `α̃` lifts to a `V₁`-critical `m`-cell. -/
theorem exists_liftCrit_of_ne_lower (bd : BirthDeathPair K V₁ V₂ m)
    {α : K.CriticalCell V₂ m} (h : α ≠ bd.lowerCrit) :
    ∃ α₁ : K.CriticalCell V₁ m, bd.liftCrit α₁ = α := by
  have h1 : α.1.1 ≠ bd.pair.lower := fun heq ↦
    h (CriticalCell.ext (congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1) heq))
  have h2 : α.1.1 ≠ bd.pair.upper := fun heq ↦ by
    have hcard : α.1.1.1.card = bd.pair.upper.1.card :=
      congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1.card) heq
    rw [α.1.2, bd.pair.card_eq, bd.lower_card] at hcard
    omega
  exact ⟨⟨α.1, bd.isCritical_fst_of_snd α.2 h1 h2⟩, rfl⟩

/-- Every `V₂`-critical `(m + 1)`-cell distinct from `σ̃` lifts to a `V₁`-critical cell. -/
theorem exists_liftCrit_of_ne_upper (bd : BirthDeathPair K V₁ V₂ m)
    {σ : K.CriticalCell V₂ (m + 1)} (h : σ ≠ bd.upperCrit) :
    ∃ σ₁ : K.CriticalCell V₁ (m + 1), bd.liftCrit σ₁ = σ := by
  have h1 : σ.1.1 ≠ bd.pair.lower := fun heq ↦ by
    have hcard : σ.1.1.1.card = bd.pair.lower.1.card :=
      congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1.card) heq
    rw [σ.1.2, bd.lower_card] at hcard
    omega
  have h2 : σ.1.1 ≠ bd.pair.upper := fun heq ↦
    h (CriticalCell.ext (congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1) heq))
  exact ⟨⟨σ.1, bd.isCritical_fst_of_snd σ.2 h1 h2⟩, rfl⟩

/-- Outside degrees `m` and `m + 1`, every `V₂`-critical `q`-cell is `V₁`-critical. -/
theorem isCritical_fst_of_ne (bd : BirthDeathPair K V₁ V₂ m) {q : ℕ} (hqm : q ≠ m)
    (hqn : q ≠ m + 1) (δ : K.CriticalCell V₂ q) : K.IsCriticalFace V₁ δ.1.1 := by
  refine bd.isCritical_fst_of_snd δ.2 (fun heq ↦ ?_) (fun heq ↦ ?_)
  · have hc : δ.1.1.1.card = bd.pair.lower.1.card :=
      congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1.card) heq
    rw [δ.1.2, bd.lower_card] at hc
    exact hqm (by omega)
  · have hc : δ.1.1.1.card = bd.pair.upper.1.card :=
      congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1.card) heq
    rw [δ.1.2, bd.pair.card_eq, bd.lower_card] at hc
    exact hqn (by omega)

/-- Outside degrees `m` and `m + 1`, `bd.liftCrit` is bijective on critical cells. -/
def critEquivOfNe (bd : BirthDeathPair K V₁ V₂ m) {q : ℕ} (hqm : q ≠ m) (hqn : q ≠ m + 1) :
    K.CriticalCell V₁ q ≃ K.CriticalCell V₂ q where
  toFun := bd.liftCrit
  invFun δ := ⟨δ.1, bd.isCritical_fst_of_ne hqm hqn δ⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cardinality of `Cr_q(V₂)` equals `Cr_q(V₁)` for `q ≠ m, m + 1`. -/
theorem card_criticalCell_eq_of_ne (bd : BirthDeathPair K V₁ V₂ m) {q : ℕ}
    (hqm : q ≠ m) (hqn : q ≠ m + 1) :
    Nat.card (K.CriticalCell V₂ q) = Nat.card (K.CriticalCell V₁ q) :=
  Nat.card_congr (bd.critEquivOfNe hqm hqn).symm

/-- `Cr_m(V₂)` has one more critical cell than `Cr_m(V₁)`. -/
theorem card_criticalCell_lower (bd : BirthDeathPair K V₁ V₂ m)
    [Finite (TauCeti.SetLike.Face K)] :
    Nat.card (K.CriticalCell V₂ m) = Nat.card (K.CriticalCell V₁ m) + 1 := by
  classical
  let _ := Fintype.ofFinite (K.CriticalCell V₁ m)
  let _ := Fintype.ofFinite (K.CriticalCell V₂ m)
  let e : K.CriticalCell V₂ m ≃ Option (K.CriticalCell V₁ m) :=
    { toFun := fun α ↦
        if h : α = bd.lowerCrit then none
        else some ⟨α.1, bd.isCritical_fst_of_snd α.2
          (fun heq ↦ h (CriticalCell.ext (congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1) heq)))
          (fun heq ↦ by
            have hc : α.1.1.1.card = bd.pair.upper.1.card :=
              congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1.card) heq
            rw [α.1.2, bd.pair.card_eq, bd.lower_card] at hc
            omega)⟩
      invFun := fun o ↦ o.elim bd.lowerCrit bd.liftCrit
      left_inv := fun α ↦ by
        by_cases h : α = bd.lowerCrit
        · subst h; simp
        · simp [h]; rfl
      right_inv := fun x ↦ by
        cases x with
        | none => simp
        | some α₁ => simp [bd.liftCrit_ne_lowerCrit α₁] }
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_congr e,
    Fintype.card_option]

/-- `Cr_{m + 1}(V₂)` has one more critical cell than `Cr_{m + 1}(V₁)`. -/
theorem card_criticalCell_upper (bd : BirthDeathPair K V₁ V₂ m)
    [Finite (TauCeti.SetLike.Face K)] :
    Nat.card (K.CriticalCell V₂ (m + 1)) = Nat.card (K.CriticalCell V₁ (m + 1)) + 1 := by
  classical
  let _ := Fintype.ofFinite (K.CriticalCell V₁ (m + 1))
  let _ := Fintype.ofFinite (K.CriticalCell V₂ (m + 1))
  let e : K.CriticalCell V₂ (m + 1) ≃ Option (K.CriticalCell V₁ (m + 1)) :=
    { toFun := fun σ ↦
        if h : σ = bd.upperCrit then none
        else some ⟨σ.1, bd.isCritical_fst_of_snd σ.2
          (fun heq ↦ by
            have hc : σ.1.1.1.card = bd.pair.lower.1.card :=
              congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1.card) heq
            rw [σ.1.2, bd.lower_card] at hc
            omega)
          (fun heq ↦ h (CriticalCell.ext (congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1) heq)))⟩
      invFun := fun o ↦ o.elim bd.upperCrit bd.liftCrit
      left_inv := fun σ ↦ by
        by_cases h : σ = bd.upperCrit
        · subst h; simp
        · simp [h]; rfl
      right_inv := fun x ↦ by
        cases x with
        | none => simp
        | some σ₁ => simp [bd.liftCrit_ne_upperCrit σ₁] }
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_congr e,
    Fintype.card_option]

end BirthDeathPair

end BirthDeathPair

section SignsAndBoundaryPair

variable {ι : Type u} [LinearOrder ι]

/-- Simplicial incidence sign `k = [σ̃ : α̃] ∈ {±1}` of the birth-death pair `(α̃, σ̃)`. -/
def BirthDeathPair.sign {K : AbstractSimplicialComplex ι} {V₁ V₂ : K.DiscreteGradientField}
    {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] : R :=
  K.incidenceSign R bd.upperCell bd.lowerCell

theorem BirthDeathPair.sign_def {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m)
    (R : Type v) [Ring R] :
    bd.sign R = K.incidenceSign R bd.upperCell bd.lowerCell := by rfl

/-- The simplicial incidence sign `bd.sign R` squares to `1` in `R`. -/
theorem BirthDeathPair.sign_mul_self {K : AbstractSimplicialComplex ι}
    {V₁ V₂ : K.DiscreteGradientField} {m : ℕ} (bd : BirthDeathPair K V₁ V₂ m)
    (R : Type v) [Ring R] :
    bd.sign R * bd.sign R = 1 :=
  K.incidenceSign_mul_self R bd.lower_subset_upper

private def downUpPathLiftOfLe {K : AbstractSimplicialComplex ι} {V₁ V₂ : K.DiscreteGradientField}
    (hle : V₂ ≤ V₁) {q : ℕ} {α β : K.RealizationCell q} :
    K.DownUpPath V₂ q α β → K.DownUpPath V₁ q α β
  | .nil => .nil
  | .cons p δ hpair hface hne =>
    .cons (downUpPathLiftOfLe hle p) δ (by obtain ⟨u, hu, h⟩ := hpair; exact ⟨u, hle hu, h⟩)
      hface hne

omit [LinearOrder ι] in
private lemma start_mem_toArrowWalk_vertices {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {q : ℕ} {α β : K.RealizationCell q}
    (p : K.DownUpPath V q α β) : α.1 ∈ p.toArrowWalk.vertices := by
  induction p with
  | nil => simp
  | @cons _ δ' p' β' hpair hface hne ih =>
    have hnot : ¬ ∃ u ∈ V.pairs, u.lower = δ'.1 ∧ u.upper = β'.1 := by
      rintro ⟨u, hu, hl, hu'⟩
      obtain ⟨u', hmem', hl', hu''⟩ := hpair
      have heq := V.isMatching.eq_of_upper_eq hu hmem' (hu'.trans hu''.symm)
      exact hne (RealizationCell.ext (by
        rw [← congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1) hl,
          ← congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1) hl', heq]))
    rw [DownUpPath.toArrowWalk_cons (hnot := hnot)]
    simp [List.concat_eq_append, ih]

omit [LinearOrder ι] in
private lemma downUpPath_length_eq_zero_of_end_eq {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {q : ℕ} {α : K.RealizationCell q}
    (p : K.DownUpPath V q α α) : p = .nil := by
  cases p with
  | nil => rfl
  | cons p' β hpair hface hne =>
    exfalso
    have hnodup : ((p'.cons β hpair hface hne).toArrowWalk).vertices.Nodup :=
      (TauCeti.ArrowWalk.isPath_def _).mp (p'.cons β hpair hface hne).isPath_toArrowWalk
    have hnot : ¬ ∃ u ∈ V.pairs, u.lower = α.1 ∧ u.upper = β.1 := by
      rintro ⟨u, hu, hl, hu'⟩
      obtain ⟨u', hmem', hl', hu''⟩ := hpair
      have heq := V.isMatching.eq_of_upper_eq hu hmem' (hu'.trans hu''.symm)
      exact hne (RealizationCell.ext (by
        rw [← congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1) hl,
          ← congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1) hl', heq]))
    have hw : ((p'.cons β hpair hface hne).toArrowWalk).vertices =
        p'.toArrowWalk.vertices ++ [β.1, α.1] := by
      rw [DownUpPath.toArrowWalk_cons (hnot := hnot)]
      simp [List.concat_eq_append, List.append_assoc]
    rw [hw] at hnodup
    exact (List.nodup_append.mp hnodup).2.2 α.1 (start_mem_toArrowWalk_vertices p')
      α.1 (by simp) rfl

/-- Every `V₂`-Morse boundary path from `σ̃` to `α̃` must be the direct codimension-one face drop
`σ̃ ↘ α̃`, because any detour gives a closed `V₁`-gradient cycle through `α̃ → σ̃`. Thus
`n^{V₂}(σ̃, α̃) = k`. -/
theorem BirthDeathPair.morseBoundaryCoeff_pair {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {V₁ V₂ : K.DiscreteGradientField} {m : ℕ}
    (bd : BirthDeathPair K V₁ V₂ m) (R : Type v) [Ring R] :
    K.morseBoundaryCoeff R V₂ m bd.upperCell bd.lowerCell = bd.sign R := by
  classical
  let _ := Fintype.ofFinite (K.MorseBoundaryPath V₂ m bd.upperCell bd.lowerCell)
  rw [K.morseBoundaryCoeff_eq_sum_morseBoundaryPath R V₂ bd.upperCell bd.lowerCell]
  let mp0 : K.MorseBoundaryPath V₂ m bd.upperCell bd.lowerCell :=
    ⟨bd.lowerCell, bd.lower_subset_upper, .nil⟩
  rw [Finset.sum_eq_single mp0]
  · rw [MorseBoundaryPath.weight_def]
    change K.incidenceSign R bd.upperCell bd.lowerCell * (DownUpPath.nil).weight R = bd.sign R
    rw [DownUpPath.weight_nil, mul_one]
    rfl
  · intro mp _ hne
    exfalso
    by_cases hs : mp.startFace = bd.lowerCell
    · cases mp with
      | mk sf hsub path =>
        dsimp only at hs
        subst hs
        cases downUpPath_length_eq_zero_of_end_eq path
        exact hne rfl
    · have hunpaired₁ :
          ¬ ∃ u ∈ V₁.pairs, u.lower = mp.startFace.1 ∧ u.upper = bd.upperCell.1 := by
        rintro ⟨u, hu, hl, hu'⟩
        have heq : u = bd.pair :=
          V₁.isMatching.eq_of_upper_eq hu bd.mem_fst (hu'.trans bd.upperCell_val)
        apply hs
        exact RealizationCell.ext (by
          rw [← congrArg (fun f : TauCeti.SetLike.Face K ↦ f.1) hl, heq, bd.lowerCell_val])
      have hadjUp : (K.hasseGradientDigraph V₁.pairs).Adj bd.lowerCell.1 bd.upperCell.1 :=
        K.hasseGradientDigraph_adj_of_mem bd.mem_fst
      have hadjDown : (K.hasseGradientDigraph V₁.pairs).Adj bd.upperCell.1 mp.startFace.1 :=
        K.hasseGradientDigraph_adj_down mp.subset (by rw [bd.upperCell.2, mp.startFace.2])
          hunpaired₁
      let w0 : TauCeti.ArrowWalk (K.hasseGradientDigraph V₁.pairs).AdjHom
          bd.lowerCell.1 mp.startFace.1 :=
        ((TauCeti.ArrowWalk.nil bd.lowerCell.1).cons ⟨hadjUp⟩).cons ⟨hadjDown⟩
      let w := w0.comp (downUpPathLiftOfLe bd.le mp.path).toArrowWalk
      have hpath : w.IsPath := V₁.isAcyclic.isPath_arrowWalk w
      have hnodup := (TauCeti.ArrowWalk.isPath_def w).mp hpath
      have hw : w.vertices = [bd.lowerCell.1, bd.upperCell.1] ++
          (downUpPathLiftOfLe bd.le mp.path).toArrowWalk.vertices := by
        simp [w, w0]
      have hlast : (downUpPathLiftOfLe bd.le mp.path).toArrowWalk.vertices.getLast? =
          some bd.lowerCell.1 :=
        TauCeti.ArrowWalk.vertices_getLast? _
      have hmem : bd.lowerCell.1 ∈
          (downUpPathLiftOfLe bd.le mp.path).toArrowWalk.vertices :=
        List.mem_of_getLast? hlast
      rw [hw, List.cons_append] at hnodup
      exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem _ hmem)
  · intro hm; exact (hm (Finset.mem_univ _)).elim

end SignsAndBoundaryPair

attribute [nolint defsWithUnderscore]
  BirthDeathPair.pair BirthDeathPair.ofErase BirthDeathPair.lowerCell BirthDeathPair.upperCell
  BirthDeathPair.lowerCrit BirthDeathPair.upperCrit BirthDeathPair.liftCrit
  BirthDeathPair.critEquivOfNe BirthDeathPair.sign

end Papers.arxiv_2508_15736
