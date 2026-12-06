module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yu Lin, "Graded Courrent PDL",
   arXiv:2501.09285, https://arxiv.org/abs/2501.09285. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09285.MVChain
public import Papers.arxiv_2501_09285.Syntax

/-!
# Reachable `𝐋_n`-Relations and Kripke World Semantics for Graded Concurrent PDL

This module formalizes Section 2 (`main.tex:142-194`) of *On Graded Concurrent PDL*
(`arXiv:2501.09285`):
* Reachable `𝐋_n`-relations `ReachableRel n S` and their operations (`relId`, `relUnion`,
  `relUnionLiteral`, `relComp`, `relIter`, `relStar`, `relPar`).
* Overdeterminacy of the literal parallel-composition equation in `main.tex:154`
  (`relPar_literal_overdetermined`).
* Lemma 1 (`main.tex:156-163`): Parts 1 and 3 (`relComp_mono_right`, `relIter_mono`,
  `relIterLiteral_mono`), a counterexample refuting literal Part 2 under the `main.tex:151`
  `⋁_{t ∈ T}` union (`lemma1_part2_literal_disproof`), and the repaired Part 2 under standard
  pointwise union (`relComp_relUnion_left`).
* `𝐋_n`-frames, `𝐋_n`-models, the mutual `M`-interpretation (`evalProg`, `evalFormula`),
  statewise `𝐋_n`-valuations (`valAt`, `main.tex:193`), and model validity (`ValidInModel`,
  `Valid`), together with soundness proofs for the genuinely valid axioms and monotonicity rules
  of `𝐃𝐋_n` (`(D1)`, `(D2)`, `(D3)`, `(D6)`, repaired `(D7)`, `(D8)`, `(D10)`, `(D12)`).
-/

namespace Papers.arxiv_2501_09285

universe u v w

public section

/-- A reachable `𝐋_n`-relation on a state set `S`: a function `S × 𝒫(S) → 𝐋_n`
(`main.tex:142-144`). -/
abbrev ReachableRel (n : ℕ) (S : Type w) : Type w :=
  S → Set S → LukChain n

section RelationOps

variable {n : ℕ} [NeZero n] {S : Type w}

/-- Identity reachable `𝐋_n`-relation `ι(s, T) = 1` if `T = {s}` else `0` (`main.tex:149-150`). -/
noncomputable def relId (s : S) (T : Set S) : LukChain n := by
  classical
  exact if T = {s} then ⊤ else ⊥

@[simp]
theorem relId_singleton (s : S) : (relId (n := n) s {s}) = ⊤ := by
  classical
  simp [relId]

theorem relId_of_ne {s : S} {T : Set S} (h : T ≠ {s}) : (relId (n := n) s T) = ⊥ := by
  classical
  simp [relId, h]

/-- Standard pointwise union `(R ∪ Q)(s, T) = R(s, T) ∨ Q(s, T)`, repairing the spurious
`⋁_{t ∈ T}` quantifier in `main.tex:151`. -/
noncomputable def relUnion (R Q : ReachableRel n S) : ReachableRel n S :=
  fun s T ↦ R s T ⊔ Q s T

@[simp]
theorem relUnion_apply (R Q : ReachableRel n S) (s : S) (T : Set S) :
    relUnion R Q s T = R s T ⊔ Q s T := by rfl

/-- Literal union formula `(R ∪ Q)(s, T) = ⋁_{t ∈ T} (R(s, T) ∨ Q(s, T))` from `main.tex:151`,
which collapses to `⊥` whenever `T = ∅`. -/
noncomputable def relUnionLiteral (R Q : ReachableRel n S) : ReachableRel n S :=
  fun s T ↦ ⨆ _ : T, R s T ⊔ Q s T

theorem relUnionLiteral_empty (R Q : ReachableRel n S) (s : S) :
    relUnionLiteral R Q s ∅ = ⊥ := by
  unfold relUnionLiteral
  have : IsEmpty (∅ : Set S) := Set.isEmpty_coe_sort.mpr rfl
  exact iSup_of_empty _

theorem relUnionLiteral_of_nonempty (R Q : ReachableRel n S) (s : S) {T : Set S}
    (hT : T.Nonempty) : relUnionLiteral R Q s T = R s T ⊔ Q s T := by
  unfold relUnionLiteral
  have : Nonempty T := hT.to_subtype
  exact ciSup_const

/-- Sequential composition `(R ∘ Q)(s, T)` (`main.tex:152`). -/
noncomputable def relComp (R Q : ReachableRel n S) : ReachableRel n S :=
  fun s T ↦
    ⨆ (U : Set S) (F : U → Set S) (_ : (⋃ u : U, F u) = T),
      (R s U).odot (LukChain.tProd fun u : U ↦ Q u.1 (F u))

theorem relComp_apply (R Q : ReachableRel n S) (s : S) (T : Set S) :
    relComp R Q s T =
      ⨆ (U : Set S) (F : U → Set S) (_ : (⋃ u : U, F u) = T),
        (R s U).odot (LukChain.tProd fun u : U ↦ Q u.1 (F u)) := by rfl

/-- Iterative composition `R^{(k)}` using standard pointwise union (`main.tex:153`). -/
noncomputable def relIter (R : ReachableRel n S) : ℕ → ReachableRel n S
  | 0 => relId
  | k + 1 => relUnion relId (relComp R (relIter R k))

@[simp]
theorem relIter_zero (R : ReachableRel n S) : relIter R 0 = relId := by rfl

@[simp]
theorem relIter_succ (R : ReachableRel n S) (k : ℕ) :
    relIter R (k + 1) = relUnion relId (relComp R (relIter R k)) := by rfl

/-- Iterative composition `R^{(k)}` using the literal `main.tex:151` union. -/
noncomputable def relIterLiteral (R : ReachableRel n S) : ℕ → ReachableRel n S
  | 0 => relId
  | k + 1 => relUnionLiteral relId (relComp R (relIterLiteral R k))

/-- Kleene star `R* = ⋁_{k ≥ 0} R^{(k)}` (`main.tex:153`). -/
noncomputable def relStar (R : ReachableRel n S) : ReachableRel n S :=
  fun s T ↦ ⨆ k : ℕ, relIter R k s T

theorem relStar_apply (R : ReachableRel n S) (s : S) (T : Set S) :
    relStar R s T = ⨆ k : ℕ, relIter R k s T := by rfl

/-- Canonical Goldblatt–Peleg graded parallel composition
`(R ⊗ Q)(s, X) = ⋁ { R(s, T) ⊙ Q(s, W) | T ∪ W = X }` resolving `main.tex:154`. -/
noncomputable def relPar (R Q : ReachableRel n S) : ReachableRel n S :=
  fun s X ↦ ⨆ (T : Set S) (W : Set S) (_ : T ∪ W = X), (R s T).odot (Q s W)

theorem relPar_apply (R Q : ReachableRel n S) (s : S) (X : Set S) :
    relPar R Q s X = ⨆ (T : Set S) (W : Set S) (_ : T ∪ W = X), (R s T).odot (Q s W) := by rfl

/-- The literal equation `(R ⊗ Q)(s, T ∪ W) = R(s, T) ⊙ Q(s, W)` (`main.tex:154`) is
overdetermined (non-functional) for every `n ≥ 2` and every nonempty state set `S`. -/
theorem relPar_literal_overdetermined (hn : 2 ≤ n) [Nonempty S] :
    ∃ R Q : ReachableRel n S, ¬ ∃ P : ReachableRel n S,
      ∀ s T W, P s (T ∪ W) = (R s T).odot (Q s W) := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let R : ReachableRel n S := fun _ T ↦ if T = ∅ then ⊤ else ⊥
  let Q : ReachableRel n S := fun _ W ↦ if W = {s₀} then ⊤ else ⊥
  refine ⟨R, Q, ?_⟩
  rintro ⟨P, hP⟩
  have h1 : P s₀ (∅ ∪ {s₀}) = (R s₀ ∅).odot (Q s₀ {s₀}) := hP s₀ ∅ {s₀}
  have h2 : P s₀ ({s₀} ∪ {s₀}) = (R s₀ {s₀}).odot (Q s₀ {s₀}) := hP s₀ {s₀} {s₀}
  have hne : ({s₀} : Set S) ≠ ∅ := Set.singleton_ne_empty s₀
  simp only [Set.empty_union, Set.union_self, R, Q, ↓reduceIte, hne,
    LukChain.odot_top] at h1 h2
  exact LukChain.bot_ne_top hn (h2.symm.trans h1)

/-- **Lemma 1, Part 1** (`main.tex:159`): `Q ≤ Q'` implies `R ∘ Q ≤ R ∘ Q'`. -/
theorem relComp_mono_right {R Q Q' : ReachableRel n S} (h : Q ≤ Q') :
    relComp R Q ≤ relComp R Q' := by
  intro s T
  refine iSup_le fun U ↦ iSup_le fun F ↦ iSup_le fun hU ↦ ?_
  refine le_trans ?_ (le_iSup_of_le U (le_iSup_of_le F (le_iSup_of_le hU le_rfl)))
  exact LukChain.odot_mono le_rfl (LukChain.tProd_mono fun u ↦ h u.1 (F u))

/-- **Disproof of literal Lemma 1, Part 2** (`main.tex:151, 160`): under the literal union
`(R ∪ Q)(s, T) = ⋁_{t ∈ T} (R(s, T) ∨ Q(s, T))`, the distributivity law
`(R ∪ R') ∘ Q = (R ∘ Q) ∪ (R' ∘ Q)` fails at `T = ∅` for every `n ≥ 2` and every nonempty `S`. -/
theorem lemma1_part2_literal_disproof (hn : 2 ≤ n) [Nonempty S] :
    ∃ R R' Q : ReachableRel n S,
      relComp (relUnionLiteral R R') Q ≠ relUnionLiteral (relComp R Q) (relComp R' Q) := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let R : ReachableRel n S := fun _ T ↦ if T = {s₀} then ⊤ else ⊥
  let R' : ReachableRel n S := fun _ _ ↦ ⊥
  let Q : ReachableRel n S := fun _ T ↦ if T = ∅ then ⊤ else ⊥
  refine ⟨R, R', Q, fun heq ↦ ?_⟩
  have hval := congrFun (congrFun heq s₀) ∅
  rw [relUnionLiteral_empty] at hval
  have hlhs : ⊤ ≤ relComp (relUnionLiteral R R') Q s₀ ∅ := by
    let F : ({s₀} : Set S) → Set S := fun _ ↦ ∅
    have hU : (⋃ u : ({s₀} : Set S), F u) = ∅ := by simp [F]
    refine le_trans ?_ (le_iSup_of_le ({s₀} : Set S) (le_iSup_of_le F (le_iSup_of_le hU le_rfl)))
    have hRR' : relUnionLiteral R R' s₀ {s₀} = ⊤ := by
      rw [relUnionLiteral_of_nonempty _ _ _ (Set.singleton_nonempty s₀)]
      simp [R, R']
    have hQ : (LukChain.tProd fun u : ({s₀} : Set S) ↦ Q u.1 (F u)) = ⊤ :=
      (LukChain.tProd_eq_top_iff _).mpr fun _ ↦ by simp [Q, F]
    rw [hRR', hQ, LukChain.odot_top]
  rw [hval] at hlhs
  exact LukChain.bot_ne_top hn (le_antisymm bot_le hlhs)

/-- **Lemma 1, Part 2 (repaired)** (`main.tex:160`): under standard pointwise union
`(R ∪ Q)(s, T) = R(s, T) ∨ Q(s, T)`, `(R ∪ R') ∘ Q = (R ∘ Q) ∪ (R' ∘ Q)`. -/
theorem relComp_relUnion_left (R R' Q : ReachableRel n S) :
    relComp (relUnion R R') Q = relUnion (relComp R Q) (relComp R' Q) := by
  funext s T
  apply le_antisymm
  · refine iSup_le fun U ↦ iSup_le fun F ↦ iSup_le fun hU ↦ ?_
    rw [relUnion_apply, LukChain.sup_odot, relUnion_apply]
    exact sup_le_sup
      (le_iSup_of_le U (le_iSup_of_le F (le_iSup_of_le hU le_rfl)))
      (le_iSup_of_le U (le_iSup_of_le F (le_iSup_of_le hU le_rfl)))
  · rw [relUnion_apply]
    refine sup_le ?_ ?_
    · refine iSup_le fun U ↦ iSup_le fun F ↦ iSup_le fun hU ↦ ?_
      refine le_trans ?_ (le_iSup_of_le U (le_iSup_of_le F (le_iSup_of_le hU le_rfl)))
      exact LukChain.odot_mono le_sup_left le_rfl
    · refine iSup_le fun U ↦ iSup_le fun F ↦ iSup_le fun hU ↦ ?_
      refine le_trans ?_ (le_iSup_of_le U (le_iSup_of_le F (le_iSup_of_le hU le_rfl)))
      exact LukChain.odot_mono le_sup_right le_rfl

/-- **Lemma 1, Part 3** (`main.tex:161`): `R^{(k)} ≤ R^{(k+1)}` for all `k : ℕ`. -/
theorem relIter_mono (R : ReachableRel n S) (k : ℕ) :
    relIter R k ≤ relIter R (k + 1) := by
  induction k with
  | zero =>
    intro s T
    exact le_sup_left
  | succ k ih =>
    intro s T
    exact sup_le_sup_left (relComp_mono_right ih s T) _

/-- Lemma 1, Part 3 (`main.tex:161`) also holds under the literal `main.tex:151` union. -/
theorem relIterLiteral_mono (R : ReachableRel n S) (k : ℕ) :
    relIterLiteral R k ≤ relIterLiteral R (k + 1) := by
  induction k with
  | zero =>
    intro s T
    change relId s T ≤ relUnionLiteral relId (relComp R relId) s T
    by_cases hT : T.Nonempty
    · rw [relUnionLiteral_of_nonempty _ _ _ hT]
      exact le_sup_left
    · have hTe : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
      subst hTe
      rw [relId_of_ne (Set.singleton_ne_empty s).symm]
      exact bot_le
  | succ k ih =>
    intro s T
    exact iSup_mono fun _ ↦ sup_le_sup_left (relComp_mono_right ih s T) _

theorem relId_le_relIter (R : ReachableRel n S) (k : ℕ) : relId ≤ relIter R k := by
  cases k with
  | zero => exact le_rfl
  | succ _ => intro s T; exact le_sup_left

theorem relId_le_relStar (R : ReachableRel n S) : relId ≤ relStar R :=
  fun s T ↦ le_iSup (fun k ↦ relIter R k s T) 0

theorem relIter_le_relStar (R : ReachableRel n S) (k : ℕ) : relIter R k ≤ relStar R :=
  fun s T ↦ le_iSup (fun m ↦ relIter R m s T) k

end RelationOps

/-- A `𝐋_n`-frame `ℱ = ⟨S, R⟩` with nonempty state set `S` (`main.tex:173-174`). -/
@[ext]
structure Frame (n : ℕ) (ProgVar : Type u) (S : Type w) where
  /-- Nonemptiness of the state space `S`. -/
  nonempty : Nonempty S
  /-- Interpretation of atomic programs as reachable `𝐋_n`-relations. -/
  rel : ProgVar → ReachableRel n S

/-- A `𝐋_n`-model `M = ⟨S, R, V⟩` extending a `𝐋_n`-frame with a propositional valuation
`V : P → S → 𝐋_n` (`main.tex:174`). -/
@[ext]
structure Model (n : ℕ) (ProgVar : Type u) (PropVar : Type v) (S : Type w)
    extends Frame n ProgVar S where
  /-- Valuation of propositional variables at states. -/
  val : PropVar → S → LukChain n

section Eval

variable {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v} {S : Type w}

mutual
  /-- Program component `ℐ_M(π, s, T)` of the `M`-interpretation (`main.tex:176, 182-190`). -/
  noncomputable def evalProg (M : Model n ProgVar PropVar S) :
      Prog n ProgVar PropVar → S → Set S → LukChain n
    | .atomic a, s, T => M.rel a s T
    | .union π₀ π₁, s, T => relUnion (evalProg M π₀) (evalProg M π₁) s T
    | .inter π₀ π₁, s, T => relPar (evalProg M π₀) (evalProg M π₁) s T
    | .seq π₀ π₁, s, T => relComp (evalProg M π₀) (evalProg M π₁) s T
    | .star π, s, T => relStar (evalProg M π) s T
    | .test φ, s, T => by
        classical
        exact if T = {s} then evalFormula M φ s else ⊥

  /-- Formula component `ℐ_M(φ, s)` of the `M`-interpretation (`main.tex:177-181`). -/
  noncomputable def evalFormula (M : Model n ProgVar PropVar S) :
      Formula n ProgVar PropVar → S → LukChain n
    | .var p, s => M.val p s
    | .const c, _ => c
    | .or φ ψ, s => evalFormula M φ s ⊔ evalFormula M ψ s
    | .and φ ψ, s => evalFormula M φ s ⊓ evalFormula M ψ s
    | .imp φ ψ, s => (evalFormula M φ s).imp (evalFormula M ψ s)
    | .box π φ, s =>
        ⨅ T : Set S, (evalProg M π s T).imp (⨅ t : T, evalFormula M φ t.1)
    | .dia π φ, s =>
        ⨆ T : Set S, (evalProg M π s T).odot (⨅ t : T, evalFormula M φ t.1)
end

@[simp]
theorem evalProg_atomic (M : Model n ProgVar PropVar S) (a : ProgVar) :
    evalProg M (.atomic a) = M.rel a := by
  funext s T; rfl

@[simp]
theorem evalProg_union (M : Model n ProgVar PropVar S) (π₀ π₁ : Prog n ProgVar PropVar) :
    evalProg M (.union π₀ π₁) = relUnion (evalProg M π₀) (evalProg M π₁) := by
  funext s T; rfl

@[simp]
theorem evalProg_inter (M : Model n ProgVar PropVar S) (π₀ π₁ : Prog n ProgVar PropVar) :
    evalProg M (.inter π₀ π₁) = relPar (evalProg M π₀) (evalProg M π₁) := by
  funext s T; rfl

@[simp]
theorem evalProg_seq (M : Model n ProgVar PropVar S) (π₀ π₁ : Prog n ProgVar PropVar) :
    evalProg M (.seq π₀ π₁) = relComp (evalProg M π₀) (evalProg M π₁) := by
  funext s T; rfl

@[simp]
theorem evalProg_star (M : Model n ProgVar PropVar S) (π : Prog n ProgVar PropVar) :
    evalProg M (.star π) = relStar (evalProg M π) := by
  funext s T; rfl

theorem evalProg_test_singleton (M : Model n ProgVar PropVar S)
    (φ : Formula n ProgVar PropVar) (s : S) :
    evalProg M (.test φ) s {s} = evalFormula M φ s := by
  classical
  simp [evalProg]

theorem evalProg_test_of_ne (M : Model n ProgVar PropVar S)
    (φ : Formula n ProgVar PropVar) {s : S} {T : Set S} (h : T ≠ {s}) :
    evalProg M (.test φ) s T = ⊥ := by
  classical
  simp [evalProg, h]

@[simp]
theorem evalFormula_var (M : Model n ProgVar PropVar S) (p : PropVar) (s : S) :
    evalFormula M (.var p) s = M.val p s := by rfl

@[simp]
theorem evalFormula_const (M : Model n ProgVar PropVar S) (c : LukChain n) (s : S) :
    evalFormula M (.const c) s = c := by rfl

@[simp]
theorem evalFormula_or (M : Model n ProgVar PropVar S)
    (φ ψ : Formula n ProgVar PropVar) (s : S) :
    evalFormula M (.or φ ψ) s = evalFormula M φ s ⊔ evalFormula M ψ s := by rfl

@[simp]
theorem evalFormula_and (M : Model n ProgVar PropVar S)
    (φ ψ : Formula n ProgVar PropVar) (s : S) :
    evalFormula M (.and φ ψ) s = evalFormula M φ s ⊓ evalFormula M ψ s := by rfl

@[simp]
theorem evalFormula_imp (M : Model n ProgVar PropVar S)
    (φ ψ : Formula n ProgVar PropVar) (s : S) :
    evalFormula M (.imp φ ψ) s = (evalFormula M φ s).imp (evalFormula M ψ s) := by rfl

theorem evalFormula_box (M : Model n ProgVar PropVar S)
    (π : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) (s : S) :
    evalFormula M (.box π φ) s =
      ⨅ T : Set S, (evalProg M π s T).imp (⨅ t : T, evalFormula M φ t.1) := by rfl

theorem evalFormula_dia (M : Model n ProgVar PropVar S)
    (π : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) (s : S) :
    evalFormula M (.dia π φ) s =
      ⨆ T : Set S, (evalProg M π s T).odot (⨅ t : T, evalFormula M φ t.1) := by rfl

theorem evalFormula_iff (M : Model n ProgVar PropVar S)
    (φ ψ : Formula n ProgVar PropVar) (s : S) :
    evalFormula M (φ.iff ψ) s = (evalFormula M φ s).bimp (evalFormula M ψ s) := by
  rw [LukChain.bimp_eq_inf]
  rfl

/-- Fixed a state `s ∈ S`, the `M`-interpretation `φ ↦ ℐ_M(φ, s)` is a propositional
`𝐋_n`-valuation (`main.tex:193`). -/
noncomputable def Model.valAt (M : Model n ProgVar PropVar S) (s : S) :
    Valuation n ProgVar PropVar where
  toFun φ := evalFormula M φ s
  map_const _ := rfl
  map_or _ _ := rfl
  map_and _ _ := rfl
  map_imp _ _ := rfl

@[simp]
theorem Model.valAt_apply (M : Model n ProgVar PropVar S) (s : S)
    (φ : Formula n ProgVar PropVar) :
    M.valAt s φ = evalFormula M φ s := by rfl

/-- Validity of a formula in a `𝐋_n`-model `M`: `ℐ_M(φ, s) = 1` for all `s ∈ S`
(`main.tex:193`). -/
def ValidInModel (M : Model n ProgVar PropVar S) (φ : Formula n ProgVar PropVar) : Prop :=
  ∀ s : S, evalFormula M φ s = ⊤

theorem validInModel_iff (M : Model n ProgVar PropVar S) (φ : Formula n ProgVar PropVar) :
    ValidInModel M φ ↔ ∀ s : S, evalFormula M φ s = ⊤ := Iff.rfl

end Eval

/-- Global validity in all `𝐋_n`-models over universe `w` (`main.tex:193, 320`). -/
def Valid.{w', u', v'} (n : ℕ) [NeZero n] {ProgVar : Type u'} {PropVar : Type v'}
    (φ : Formula n ProgVar PropVar) : Prop :=
  ∀ (S : Type w') (M : Model n ProgVar PropVar S), ValidInModel M φ

theorem valid_iff.{w', u', v'} {n : ℕ} [NeZero n] {ProgVar : Type u'} {PropVar : Type v'}
    {φ : Formula n ProgVar PropVar} :
    Valid.{w'} n φ ↔ ∀ (S : Type w') (M : Model n ProgVar PropVar S), ValidInModel M φ := Iff.rfl

section Eval

variable {n : ℕ} [NeZero n] {ProgVar : Type u} {PropVar : Type v} {S : Type w}

/-! ### Soundness of the genuinely valid axioms and monotonicity rules of `𝐃𝐋_n` -/

theorem valid_box_top (π : Prog n ProgVar PropVar) :
    Valid.{w} n (Formula.box π (.const ⊤)) := by
  intro S M s
  rw [evalFormula_box]
  refine eq_top_iff.mpr (le_iInf fun T ↦ ?_)
  have htop : (⨅ _ : T, (⊤ : LukChain n)) = ⊤ := eq_top_iff.mpr (le_iInf fun _ ↦ le_rfl)
  simp [htop]

theorem valid_box_and (π : Prog n ProgVar PropVar) (φ ψ : Formula n ProgVar PropVar) :
    Valid.{w} n (((Formula.box π φ).and (.box π ψ)).imp (.box π (φ.and ψ))) := by
  intro S M s
  rw [evalFormula_imp, LukChain.imp_eq_top_iff, evalFormula_and, evalFormula_box,
    evalFormula_box, evalFormula_box]
  refine le_iInf fun T ↦ ?_
  have hinf : (⨅ t : T, evalFormula M (φ.and ψ) t.1) =
      (⨅ t : T, evalFormula M φ t.1) ⊓ (⨅ t : T, evalFormula M ψ t.1) := by
    simp only [evalFormula_and]
    exact iInf_inf_eq
  rw [hinf, LukChain.imp_inf]
  exact inf_le_inf (iInf_le _ T) (iInf_le _ T)

theorem valid_box_const_imp (π : Prog n ProgVar PropVar) (c : LukChain n)
    (φ : Formula n ProgVar PropVar) :
    Valid.{w} n ((Formula.box π ((Formula.const c).imp φ)).iff
      ((Formula.const c).imp (.box π φ))) := by
  intro S M s
  rw [evalFormula_iff, LukChain.bimp_eq_top_iff, evalFormula_box, evalFormula_imp,
    evalFormula_const, evalFormula_box, LukChain.imp_iInf]
  refine iInf_congr fun T ↦ ?_
  have himp : (⨅ t : T, evalFormula M ((Formula.const c).imp φ) t.1) =
      c.imp (⨅ t : T, evalFormula M φ t.1) := by
    simp only [evalFormula_imp, evalFormula_const]
    exact (LukChain.imp_iInf c (fun t : T ↦ evalFormula M φ t.1)).symm
  rw [himp, LukChain.imp_imp_comm]

theorem valid_box_union (π₀ π₁ : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
    Valid.{w} n ((Formula.box (.union π₀ π₁) φ).iff ((Formula.box π₀ φ).and (.box π₁ φ))) := by
  intro S M s
  rw [evalFormula_iff, LukChain.bimp_eq_top_iff, evalFormula_box, evalFormula_and,
    evalFormula_box, evalFormula_box, ← iInf_inf_eq]
  refine iInf_congr fun T ↦ ?_
  rw [evalProg_union, relUnion_apply, LukChain.sup_imp]

theorem valid_box_inter_repaired (π₀ π₁ : Prog n ProgVar PropVar)
    (φ : Formula n ProgVar PropVar) :
    Valid.{w} n ((Formula.box (.inter π₀ π₁) φ).iff
      (((Formula.dia π₀ (.const ⊤)).imp (.box π₁ φ)).and
        ((Formula.dia π₁ (.const ⊤)).imp (.box π₀ φ)))) := by
  intro S M s
  rw [evalFormula_iff, LukChain.bimp_eq_top_iff, evalFormula_box, evalFormula_and,
    evalFormula_imp, evalFormula_imp, evalFormula_dia, evalFormula_dia,
    evalFormula_box, evalFormula_box]
  have htop : ∀ T : Set S, (⨅ t : T, evalFormula M (.const ⊤) t.1) = ⊤ := fun _ ↦
    eq_top_iff.mpr (le_iInf fun _ ↦ le_rfl)
  simp only [htop, LukChain.odot_top]
  rw [LukChain.iSup_imp, LukChain.iSup_imp]
  have hpair : ∀ T W : Set S,
      (⨅ t : (T ∪ W : Set S), evalFormula M φ t.1) =
        (⨅ t : T, evalFormula M φ t.1) ⊓ (⨅ w : W, evalFormula M φ w.1) := by
    intro T W
    apply le_antisymm
    · refine le_inf ?_ ?_
      · exact le_iInf fun t ↦ iInf_le (fun x : (T ∪ W : Set S) ↦ evalFormula M φ x.1)
          ⟨t.1, Or.inl t.2⟩
      · exact le_iInf fun w ↦ iInf_le (fun x : (T ∪ W : Set S) ↦ evalFormula M φ x.1)
          ⟨w.1, Or.inr w.2⟩
    · refine le_iInf fun x ↦ ?_
      rcases x.2 with hx | hx
      · exact le_trans inf_le_left (iInf_le (fun t : T ↦ evalFormula M φ t.1) ⟨x.1, hx⟩)
      · exact le_trans inf_le_right (iInf_le (fun w : W ↦ evalFormula M φ w.1) ⟨x.1, hx⟩)
  apply le_antisymm
  · refine le_inf ?_ ?_
    · refine le_iInf fun T ↦ ?_
      rw [LukChain.imp_iInf]
      refine le_iInf fun W ↦ ?_
      rw [← LukChain.imp_odot]
      refine le_trans (iInf_le _ (T ∪ W)) ?_
      rw [evalProg_inter, hpair T W]
      refine LukChain.imp_mono ?_ inf_le_right
      exact le_iSup_of_le T (le_iSup_of_le W (le_iSup_of_le rfl le_rfl))
    · refine le_iInf fun W ↦ ?_
      rw [LukChain.imp_iInf]
      refine le_iInf fun T ↦ ?_
      rw [← LukChain.imp_odot, LukChain.odot_comm]
      refine le_trans (iInf_le _ (T ∪ W)) ?_
      rw [evalProg_inter, hpair T W]
      refine LukChain.imp_mono ?_ inf_le_left
      exact le_iSup_of_le T (le_iSup_of_le W (le_iSup_of_le rfl le_rfl))
  · refine le_iInf fun X ↦ ?_
    rw [evalProg_inter, relPar, LukChain.iSup_imp]
    refine le_iInf fun T ↦ ?_
    rw [LukChain.iSup_imp]
    refine le_iInf fun W ↦ ?_
    rw [LukChain.iSup_imp]
    refine le_iInf fun hTW ↦ ?_
    subst hTW
    rw [hpair T W, LukChain.imp_inf]
    refine le_inf ?_ ?_
    · rw [LukChain.odot_comm, LukChain.imp_odot]
      refine le_trans inf_le_right (le_trans (iInf_le _ W) ?_)
      rw [LukChain.imp_iInf]
      exact iInf_le _ T
    · rw [LukChain.imp_odot]
      refine le_trans inf_le_left (le_trans (iInf_le _ T) ?_)
      rw [LukChain.imp_iInf]
      exact iInf_le _ W

theorem valid_box_star_unfold (π : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
    Valid.{w} n ((Formula.box (.star π) φ).imp (φ.and (.box π (.box (.star π) φ)))) := by
  intro S M s
  rw [evalFormula_imp, LukChain.imp_eq_top_iff, evalFormula_and]
  refine le_inf ?_ ?_
  · rw [evalFormula_box]
    refine le_trans (iInf_le _ ({s} : Set S)) ?_
    have h1 : evalProg M (.star π) s {s} = ⊤ :=
      eq_top_iff.mpr (le_trans (le_of_eq (relId_singleton s).symm)
        (relId_le_relStar (evalProg M π) s {s}))
    have h2 : (⨅ t : ({s} : Set S), evalFormula M φ t.1) = evalFormula M φ s := by
      apply le_antisymm
      · exact iInf_le (fun t : ({s} : Set S) ↦ evalFormula M φ t.1) ⟨s, rfl⟩
      · exact le_iInf fun t ↦ by rw [Set.mem_singleton_iff.mp t.2]
    rw [h1, h2, LukChain.top_imp]
  · rw [evalFormula_box M (.star π) φ s, evalFormula_box M π (.box (.star π) φ) s]
    refine le_iInf fun U ↦ ?_
    rw [LukChain.imp_iInf]
    refine le_iInf fun u ↦ ?_
    rw [evalFormula_box, LukChain.imp_iInf]
    refine le_iInf fun T₀ ↦ ?_
    rw [evalProg_star, relStar, LukChain.iSup_imp, LukChain.imp_iInf]
    refine le_iInf fun k ↦ ?_
    rw [← LukChain.imp_odot]
    classical
    let F : U → Set S := fun v ↦ if v = u then T₀ else {v.1}
    let T := ⋃ v : U, F v
    refine le_trans (iInf_le _ T) ?_
    have hrel : (evalProg M π s U).odot (relIter (evalProg M π) k u.1 T₀) ≤
        evalProg M (.star π) s T := by
      refine le_trans ?_ (relIter_le_relStar (evalProg M π) (k + 1) s T)
      rw [relIter, relUnion_apply]
      refine le_trans ?_ le_sup_right
      refine le_trans ?_ (le_iSup_of_le U (le_iSup_of_le F (le_iSup_of_le rfl le_rfl)))
      have htprod : LukChain.tProd (fun v : U ↦ relIter (evalProg M π) k v.1 (F v)) =
          relIter (evalProg M π) k u.1 T₀ := by
        rw [LukChain.tProd_eq_of_eq_top_of_ne _ u]
        · simp [F]
        · intro v hvu
          simp only [F, hvu, ↓reduceIte]
          exact eq_top_iff.mpr (le_trans (le_of_eq (relId_singleton v.1).symm)
            (relId_le_relIter (evalProg M π) k v.1 {v.1}))
      rw [htprod]
    have hval : (⨅ t : T, evalFormula M φ t.1) ≤ ⨅ t : T₀, evalFormula M φ t.1 := by
      refine le_iInf fun t ↦ ?_
      have htT : t.1 ∈ T := Set.mem_iUnion.mpr ⟨u, by simp [F, t.2]⟩
      exact iInf_le (fun x : T ↦ evalFormula M φ x.1) ⟨t.1, htT⟩
    exact LukChain.imp_mono hrel hval

theorem valid_box_test (φ ψ : Formula n ProgVar PropVar) :
    Valid.{w} n ((Formula.box (.test φ) ψ).iff (φ.imp ψ)) := by
  intro S M s
  rw [evalFormula_iff, LukChain.bimp_eq_top_iff, evalFormula_box, evalFormula_imp]
  apply le_antisymm
  · refine le_trans (iInf_le _ ({s} : Set S)) ?_
    have h2 : (⨅ t : ({s} : Set S), evalFormula M ψ t.1) = evalFormula M ψ s := by
      apply le_antisymm
      · exact iInf_le (fun t : ({s} : Set S) ↦ evalFormula M ψ t.1) ⟨s, rfl⟩
      · exact le_iInf fun t ↦ by rw [Set.mem_singleton_iff.mp t.2]
    rw [evalProg_test_singleton, h2]
  · refine le_iInf fun T ↦ ?_
    by_cases hT : T = {s}
    · subst hT
      have h2 : (⨅ t : ({s} : Set S), evalFormula M ψ t.1) = evalFormula M ψ s := by
        apply le_antisymm
        · exact iInf_le (fun t : ({s} : Set S) ↦ evalFormula M ψ t.1) ⟨s, rfl⟩
        · exact le_iInf fun t ↦ by rw [Set.mem_singleton_iff.mp t.2]
      rw [evalProg_test_singleton, h2]
    · rw [evalProg_test_of_ne M φ hT, LukChain.bot_imp]
      exact le_top

theorem valid_dia_union (π₀ π₁ : Prog n ProgVar PropVar) (φ : Formula n ProgVar PropVar) :
    Valid.{w} n ((Formula.dia (.union π₀ π₁) φ).iff ((Formula.dia π₀ φ).or (.dia π₁ φ))) := by
  intro S M s
  rw [evalFormula_iff, LukChain.bimp_eq_top_iff, evalFormula_dia, evalFormula_or,
    evalFormula_dia, evalFormula_dia, ← iSup_sup_eq]
  refine iSup_congr fun T ↦ ?_
  rw [evalProg_union, relUnion_apply, LukChain.sup_odot]

theorem valid_box_mono {π : Prog n ProgVar PropVar} {φ ψ : Formula n ProgVar PropVar}
    (h : Valid.{w} n (φ.imp ψ)) : Valid.{w} n ((Formula.box π φ).imp (.box π ψ)) := by
  intro S M s
  have hle : ∀ t : S, evalFormula M φ t ≤ evalFormula M ψ t := fun t ↦
    (LukChain.imp_eq_top_iff _ _).mp (h S M t)
  rw [evalFormula_imp, LukChain.imp_eq_top_iff, evalFormula_box, evalFormula_box]
  exact iInf_mono fun T ↦ LukChain.imp_mono le_rfl (iInf_mono fun t ↦ hle t.1)

theorem valid_dia_mono {π : Prog n ProgVar PropVar} {φ ψ : Formula n ProgVar PropVar}
    (h : Valid.{w} n (φ.imp ψ)) : Valid.{w} n ((Formula.dia π φ).imp (.dia π ψ)) := by
  intro S M s
  have hle : ∀ t : S, evalFormula M φ t ≤ evalFormula M ψ t := fun t ↦
    (LukChain.imp_eq_top_iff _ _).mp (h S M t)
  rw [evalFormula_imp, LukChain.imp_eq_top_iff, evalFormula_dia, evalFormula_dia]
  exact iSup_mono fun T ↦ LukChain.odot_mono le_rfl (iInf_mono fun t ↦ hle t.1)

end Eval

end

end Papers.arxiv_2501_09285
