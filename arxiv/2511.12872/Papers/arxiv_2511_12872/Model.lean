module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk between two arbitrary graphs with weakly connected bridge", arXiv:2511.12872
   (v2), https://arxiv.org/abs/2511.12872. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.WeightedGroverWalk

/-!
# Bridge-Joined Graph and Parameterized Grover Walk Model

Formalizes the quantum walk model on two connected finite simple graphs `H₁ = (V₁, A₁)` and
`H₂ = (V₂, A₂)` joined by a single bridge `e_* = {(ξ₁, ξ₂), (ξ₂, ξ₁)}` with connectivity
parameter `ε ≥ 0`:

1. **Graph & dart decomposition**: `bridgeGraph H₁ H₂ ξ₁ ξ₂` (`SimpleGraph.bridgeJoin H₁ H₂ ξ₁ ξ₂`)
   and the canonical dart equivalence `bridgeDartEquiv : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart ≃
   H₁.Dart ⊕ H₂.Dart ⊕ Bool`.
2. **Weights, measures, transition probabilities, and evolution operator**: `bridgeWeight`,
   `bridgeMeasure`, `bridgeTransProb`, `bridgeBoundary`, `bridgeShift`, and
   `bridgeEvolution`, together with unitarity (`bridgeEvolution_mem_unitaryGroup`) for all
   `ε ≥ 0` and the boundary-shift factorization
   `bridgeEvolution = bridgeShift * (2 • (star bridgeBoundary * bridgeBoundary) - 1)`.
3. **Decoupled and standard limits**: at `ε = 0`, `bridgeEvolution` decomposes into the
   decoupled Grover walks on `H₁`, `H₂`, and the negated swap on the bridge `e_*`; at `ε = 1`,
   `bridgeEvolution` equals `(bridgeGraph H₁ H₂ ξ₁ ξ₂).groverMatrix`.
4. **Initial state, finding probabilities, and conservation law**: `initialState` (uniform
   superposition over `H₁.Dart`), `findingProb` (`μ_t(H_j)` for `j : Fin 3`), nonnegativity, and
   probability conservation `μ_t(H_0) = 1 - μ_t(H_1) - μ_t(H_2)`.

## Main declarations

- `Papers.arxiv_2511_12872.bridgeGraph`, `Papers.arxiv_2511_12872.bridgeDartEquiv`,
  `Papers.arxiv_2511_12872.card_bridgeGraph_dart`.
- `Papers.arxiv_2511_12872.bridgeWeight`, `Papers.arxiv_2511_12872.bridgeMeasure`,
  `Papers.arxiv_2511_12872.bridgeTransProb`, `Papers.arxiv_2511_12872.bridgeBoundary`,
  `Papers.arxiv_2511_12872.bridgeShift`, `Papers.arxiv_2511_12872.bridgeEvolution`,
  `Papers.arxiv_2511_12872.bridgeEvolution_eq_shift_mul_coin`,
  `Papers.arxiv_2511_12872.bridgeEvolution_mem_unitaryGroup`.
- `Papers.arxiv_2511_12872.bridgeEvolution_zero_inl`,
  `Papers.arxiv_2511_12872.bridgeEvolution_zero_inr_inl`,
  `Papers.arxiv_2511_12872.bridgeEvolution_zero_inr_inr`,
  `Papers.arxiv_2511_12872.bridgeEvolution_one`.
- `Papers.arxiv_2511_12872.initialState`, `Papers.arxiv_2511_12872.normSq_initialState`,
  `Papers.arxiv_2511_12872.findingProb`, `Papers.arxiv_2511_12872.findingProb_nonneg`,
  `Papers.arxiv_2511_12872.findingProb_zero_eq_one_sub`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2511.12872v2`):
- Graph `G = (V₁ ∪ V₂, A₁ ∪ A₂ ∪ e_*)`: `bridgeGraph`, `bridgeDartEquiv`.
- Eq. `(\ref{eq: weight})`: `bridgeWeight`, `bridgeWeight_symm`.
- Vertex weight `m(x)` and transition probability `p_ε(a)`: `bridgeMeasure_inl`,
  `bridgeMeasure_inr`, `bridgeTransProb_inl_inl`, `bridgeTransProb_inl_inr`,
  `bridgeTransProb_inr_inr`, `bridgeTransProb_inr_inl`.
- Boundary matrix `d_ε`, shift `S`, and time evolution `U(ε)`: `bridgeBoundary`,
  `bridgeShift`, `bridgeEvolution`, `bridgeEvolution_eq_shift_mul_coin`.
- Remark 2.1 (`ε = 0` decoupled subgraphs & `ε = 1` standard Grover walk):
  `bridgeEvolution_zero_inl`, `bridgeEvolution_zero_inr_inl`,
  `bridgeEvolution_zero_inr_inr`, `bridgeEvolution_one`.
- Eq. `(\ref{eq: initial state})` & finding probabilities `μ_t(H_j)`:
  `initialState`, `findingProb`, `findingProb_zero_eq_one_sub`.
-/

@[expose] public section

open Finset Matrix Complex

namespace Papers.arxiv_2511_12872

/-! ### 1. Bridge-Joined Graph and Dart Decomposition -/

section GraphSetup

variable {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂)

/-- The bridge-joined graph `G = H₁ ⋈_{ξ₁, ξ₂} H₂` on vertex set `V₁ ⊕ V₂`, formed by adding the
single bridge edge between `.inl ξ₁` and `.inr ξ₂`. -/
abbrev bridgeGraph : SimpleGraph (V₁ ⊕ V₂) :=
  SimpleGraph.bridgeJoin H₁ H₂ ξ₁ ξ₂

/-- Explicit partition of `(bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart` into left darts `H₁.Dart`, right
darts `H₂.Dart`, and the two oriented bridge darts `Bool` (`true` for `(.inl ξ₁, .inr ξ₂)` and
`false` for `(.inr ξ₂, .inl ξ₁)`). -/
def bridgeDartEquiv : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart ≃ H₁.Dart ⊕ H₂.Dart ⊕ Bool where
  toFun d :=
    match h1 : d.fst, h2 : d.snd with
    | .inl u, .inl v =>
        Sum.inl ⟨(u, v), (SimpleGraph.bridgeJoin_adj_inl_inl H₁ H₂ ξ₁ ξ₂ u v).mp
          (by simpa [h1, h2] using d.adj)⟩
    | .inl _, .inr _ => Sum.inr (Sum.inr true)
    | .inr _, .inl _ => Sum.inr (Sum.inr false)
    | .inr w, .inr z =>
        Sum.inr (Sum.inl ⟨(w, z), (SimpleGraph.bridgeJoin_adj_inr_inr H₁ H₂ ξ₁ ξ₂ w z).mp
          (by simpa [h1, h2] using d.adj)⟩)
  invFun
    | Sum.inl d₁ =>
        ⟨(.inl d₁.fst, .inl d₁.snd),
          (SimpleGraph.bridgeJoin_adj_inl_inl H₁ H₂ ξ₁ ξ₂ d₁.fst d₁.snd).mpr d₁.adj⟩
    | Sum.inr (Sum.inl d₂) =>
        ⟨(.inr d₂.fst, .inr d₂.snd),
          (SimpleGraph.bridgeJoin_adj_inr_inr H₁ H₂ ξ₁ ξ₂ d₂.fst d₂.snd).mpr d₂.adj⟩
    | Sum.inr (Sum.inr true) =>
        ⟨(.inl ξ₁, .inr ξ₂),
          (SimpleGraph.bridgeJoin_adj_inl_inr H₁ H₂ ξ₁ ξ₂ ξ₁ ξ₂).mpr ⟨rfl, rfl⟩⟩
    | Sum.inr (Sum.inr false) =>
        ⟨(.inr ξ₂, .inl ξ₁),
          (SimpleGraph.bridgeJoin_adj_inr_inl H₁ H₂ ξ₁ ξ₂ ξ₂ ξ₁).mpr ⟨rfl, rfl⟩⟩
  left_inv d := by
    rcases d with ⟨⟨u | w, v | z⟩, hadj⟩
    · rfl
    · obtain ⟨rfl, rfl⟩ := (SimpleGraph.bridgeJoin_adj_inl_inr H₁ H₂ ξ₁ ξ₂ u z).mp hadj
      rfl
    · obtain ⟨rfl, rfl⟩ := (SimpleGraph.bridgeJoin_adj_inr_inl H₁ H₂ ξ₁ ξ₂ w v).mp hadj
      rfl
    · rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr true) => rfl
    | Sum.inr (Sum.inr false) => rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[grind =]
theorem bridgeDartEquiv_symm_inl (d₁ : H₁.Dart) :
    (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁) =
      ⟨(.inl d₁.fst, .inl d₁.snd),
        (SimpleGraph.bridgeJoin_adj_inl_inl H₁ H₂ ξ₁ ξ₂ d₁.fst d₁.snd).mpr d₁.adj⟩ := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem bridgeDartEquiv_symm_inl_fst (d₁ : H₁.Dart) :
    ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)).fst = .inl d₁.fst := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem bridgeDartEquiv_symm_inl_snd (d₁ : H₁.Dart) :
    ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)).snd = .inl d₁.snd := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[grind =]
theorem bridgeDartEquiv_symm_inr_inl (d₂ : H₂.Dart) :
    (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂)) =
      ⟨(.inr d₂.fst, .inr d₂.snd),
        (SimpleGraph.bridgeJoin_adj_inr_inr H₁ H₂ ξ₁ ξ₂ d₂.fst d₂.snd).mpr d₂.adj⟩ := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem bridgeDartEquiv_symm_inr_inl_fst (d₂ : H₂.Dart) :
    ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))).fst = .inr d₂.fst := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem bridgeDartEquiv_symm_inr_inl_snd (d₂ : H₂.Dart) :
    ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))).snd = .inr d₂.snd := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[grind =]
theorem bridgeDartEquiv_symm_inr_inr_true :
    (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr true)) =
      ⟨(.inl ξ₁, .inr ξ₂),
        (SimpleGraph.bridgeJoin_adj_inl_inr H₁ H₂ ξ₁ ξ₂ ξ₁ ξ₂).mpr ⟨rfl, rfl⟩⟩ := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[grind =]
theorem bridgeDartEquiv_symm_inr_inr_false :
    (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr false)) =
      ⟨(.inr ξ₂, .inl ξ₁),
        (SimpleGraph.bridgeJoin_adj_inr_inl H₁ H₂ ξ₁ ξ₂ ξ₂ ξ₁).mpr ⟨rfl, rfl⟩⟩ := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem bridgeDartEquiv_symm_inr_inr_fst (b : Bool) :
    ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b))).fst =
      if b then .inl ξ₁ else .inr ξ₂ := by
  cases b <;> rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
@[simp, grind =]
theorem bridgeDartEquiv_symm_inr_inr_snd (b : Bool) :
    ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b))).snd =
      if b then .inr ξ₂ else .inl ξ₁ := by
  cases b <;> rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
private lemma dart_symm_symm_inl (d₁ : H₁.Dart) :
    ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)).symm =
      (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁.symm) :=
  SimpleGraph.Dart.ext _ _ rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
private lemma dart_symm_symm_inr_inl (d₂ : H₂.Dart) :
    ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))).symm =
      (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂.symm)) :=
  SimpleGraph.Dart.ext _ _ rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
private lemma dart_symm_symm_inr_inr (b : Bool) :
    ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b))).symm =
      (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr (!b))) := by
  cases b <;> exact SimpleGraph.Dart.ext _ _ rfl

/-- Total number of darts in `bridgeGraph H₁ H₂ ξ₁ ξ₂`: `|A₁| + |A₂| + 2`. -/
theorem card_bridgeGraph_dart [Fintype V₁] [Fintype V₂]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] :
    Fintype.card (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart =
      Fintype.card H₁.Dart + Fintype.card H₂.Dart + 2 := by
  rw [Fintype.card_congr (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂)]
  simp [add_assoc]

end GraphSetup

/-! ### 2. Bridge Weight Function, Vertex Measure, Transition Probabilities, and Evolution -/

section WalkOperators

variable {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂)

/-- Parameterized edge weight `w_ε : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℝ` assigning `ε` to the
two bridge darts in `e_*` and `1` to all internal darts of `H₁` and `H₂`. -/
def bridgeWeight (ε : ℝ) (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) : ℝ :=
  match a.fst, a.snd with
  | .inl _, .inr _ => ε
  | .inr _, .inl _ => ε
  | _, _ => 1

/-- Definitional expansion of `bridgeWeight`. -/
theorem bridgeWeight_def (ε : ℝ) (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) :
    bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a =
      match a.fst, a.snd with
      | .inl _, .inr _ => ε
      | .inr _, .inl _ => ε
      | _, _ => 1 := rfl

@[simp, grind =]
theorem bridgeWeight_symm_inl (ε : ℝ) (d₁ : H₁.Dart) :
    bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)) = 1 := rfl

@[simp, grind =]
theorem bridgeWeight_symm_inr_inl (ε : ℝ) (d₂ : H₂.Dart) :
    bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))) = 1 := rfl

@[simp, grind =]
theorem bridgeWeight_symm_inr_inr (ε : ℝ) (b : Bool) :
    bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b))) = ε := by
  cases b <;> rfl

/-- `bridgeWeight` is symmetric under dart reversal: `w_ε(a⁻¹) = w_ε(a)`. -/
theorem bridgeWeight_symm (ε : ℝ) (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) :
    bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a.symm = bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a := by
  rcases a with ⟨⟨_ | _, _ | _⟩, _⟩ <;> rfl

/-- `bridgeWeight` is nonnegative whenever `0 ≤ ε`. -/
theorem bridgeWeight_nonneg {ε : ℝ} (hε : 0 ≤ ε) (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) :
    0 ≤ bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a := by
  rcases a with ⟨⟨_ | _, _ | _⟩, _⟩ <;> simp [bridgeWeight, hε]

/-- `bridgeWeight` is strictly positive whenever `0 < ε`. -/
theorem bridgeWeight_pos {ε : ℝ} (hε : 0 < ε) (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) :
    0 < bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a := by
  rcases a with ⟨⟨_ | _, _ | _⟩, _⟩ <;> simp [bridgeWeight, hε]

/-- Complex dart reversal shift matrix `S` on `(bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart`. -/
noncomputable def bridgeShift [DecidableEq V₁] [DecidableEq V₂] :
    Matrix (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart ℂ :=
  (bridgeGraph H₁ H₂ ξ₁ ξ₂).dartReversal.map Complex.ofRealHom

/-- Definitional expansion of `bridgeShift`. -/
theorem bridgeShift_def [DecidableEq V₁] [DecidableEq V₂] :
    bridgeShift H₁ H₂ ξ₁ ξ₂ =
      (bridgeGraph H₁ H₂ ξ₁ ξ₂).dartReversal.map Complex.ofRealHom := rfl

@[simp, grind =]
theorem bridgeShift_apply [DecidableEq V₁] [DecidableEq V₂]
    (b a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) :
    bridgeShift H₁ H₂ ξ₁ ξ₂ b a = if b = a.symm then 1 else 0 := by
  rw [bridgeShift_def, Matrix.map_apply, SimpleGraph.dartReversal_apply]
  split_ifs <;> simp

variable [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]

/-- Weighted vertex out-degree measure `m_ε(x) = ∑_{o(a) = x} w_ε(a)`. -/
noncomputable def bridgeMeasure (ε : ℝ) (x : V₁ ⊕ V₂) : ℝ :=
  (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedMeasure (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) x

/-- Definitional expansion of `bridgeMeasure`. -/
theorem bridgeMeasure_def (ε : ℝ) (x : V₁ ⊕ V₂) :
    bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x =
      (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedMeasure (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) x := rfl

private lemma sum_dart_ite_fst_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    (∑ d : H.Dart, if d.fst = u then (1 : ℝ) else 0) = (H.degree u : ℝ) := by
  simpa using H.weightedMeasure_one u

private lemma sum_degrees_eq_card_dart {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (∑ u : V, (H.degree u : ℝ)) = (Fintype.card H.Dart : ℝ) := by
  classical
  simp_rw [← sum_dart_ite_fst_one H]
  rw [Finset.sum_comm]
  simp

/-- On left vertices `.inl u`, `m_ε(.inl u) = deg_{H₁}(u) + ε` at `u = ξ₁` and `deg_{H₁}(u)`
otherwise. -/
@[simp, grind =]
theorem bridgeMeasure_inl (ε : ℝ) (u : V₁) :
    bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε (.inl u) =
      if u = ξ₁ then (H₁.degree u : ℝ) + ε else (H₁.degree u : ℝ) := by
  rw [bridgeMeasure_def, SimpleGraph.weightedMeasure_apply,
    Fintype.sum_equiv (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂) _
      (fun y ↦ if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm y).fst = .inl u then
        bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm y) else 0)
      (fun a ↦ by simp only [(bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm_apply_apply]),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  have h1 :
      (∑ d₁ : H₁.Dart,
          if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)).fst = .inl u then
            bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁))
          else 0) = (H₁.degree u : ℝ) := by
    rw [← sum_dart_ite_fst_one H₁ u]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    simp
  have h2 :
      (∑ d₂ : H₂.Dart,
          if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))).fst = .inl u then
            bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂)))
          else 0) = 0 := by
    refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
    simp
  have hb :
      (if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr true))).fst = .inl u then
          bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr true)))
        else 0) +
      (if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr false))).fst = .inl u then
          bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr false)))
        else 0) = if u = ξ₁ then ε else 0 := by
    simp [eq_comm]
  rw [h1, h2, hb, zero_add]
  by_cases hu : u = ξ₁
  · subst hu
    simp
  · simp [hu]

/-- On right vertices `.inr w`, `m_ε(.inr w) = deg_{H₂}(w) + ε` at `w = ξ₂` and `deg_{H₂}(w)`
otherwise. -/
@[simp, grind =]
theorem bridgeMeasure_inr (ε : ℝ) (w : V₂) :
    bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε (.inr w) =
      if w = ξ₂ then (H₂.degree w : ℝ) + ε else (H₂.degree w : ℝ) := by
  rw [bridgeMeasure_def, SimpleGraph.weightedMeasure_apply,
    Fintype.sum_equiv (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂) _
      (fun y ↦ if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm y).fst = .inr w then
        bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm y) else 0)
      (fun a ↦ by simp only [(bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm_apply_apply]),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  have h1 :
      (∑ d₁ : H₁.Dart,
          if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)).fst = .inr w then
            bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁))
          else 0) = 0 := by
    refine Finset.sum_eq_zero fun d₁ _ ↦ ?_
    simp
  have h2 :
      (∑ d₂ : H₂.Dart,
          if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))).fst = .inr w then
            bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂)))
          else 0) = (H₂.degree w : ℝ) := by
    rw [← sum_dart_ite_fst_one H₂ w]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    simp
  have hb :
      (if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr true))).fst = .inr w then
          bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr true)))
        else 0) +
      (if ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr false))).fst = .inr w then
          bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr false)))
        else 0) = if w = ξ₂ then ε else 0 := by
    simp [eq_comm]
  rw [h1, zero_add, h2, hb]
  by_cases hw : w = ξ₂
  · subst hw
    simp
  · simp [hw]

/-- Sum of `bridgeMeasure` over all vertices equals `|A₁| + |A₂| + 2 ε`. -/
theorem sum_bridgeMeasure (ε : ℝ) :
    ∑ x : V₁ ⊕ V₂, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x =
      (Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ) + 2 * ε := by
  rw [Fintype.sum_sum_type]
  have hsum_deg1 : (∑ u : V₁, (H₁.degree u : ℝ)) = (Fintype.card H₁.Dart : ℝ) :=
    sum_degrees_eq_card_dart H₁
  have hsum_deg2 : (∑ w : V₂, (H₂.degree w : ℝ)) = (Fintype.card H₂.Dart : ℝ) :=
    sum_degrees_eq_card_dart H₂
  have hs1 : (∑ u : V₁, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε (.inl u)) =
      (Fintype.card H₁.Dart : ℝ) + ε := by
    have hsplit : ∀ u : V₁,
        bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε (.inl u) =
          (H₁.degree u : ℝ) + if u = ξ₁ then ε else 0 := fun u ↦ by
      rw [bridgeMeasure_inl]
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [hsum_deg1]
  have hs2 : (∑ w : V₂, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε (.inr w)) =
      (Fintype.card H₂.Dart : ℝ) + ε := by
    have hsplit : ∀ w : V₂,
        bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε (.inr w) =
          (H₂.degree w : ℝ) + if w = ξ₂ then ε else 0 := fun w ↦ by
      rw [bridgeMeasure_inr]
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [hsum_deg2]
  rw [hs1, hs2]
  ring

/-- Transition probability `p_ε(a) = w_ε(a) / m_ε(o(a))`. -/
noncomputable def bridgeTransProb (ε : ℝ) (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) : ℝ :=
  (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) a

/-- Definitional expansion of `bridgeTransProb`. -/
theorem bridgeTransProb_def (ε : ℝ) (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) :
    bridgeTransProb H₁ H₂ ξ₁ ξ₂ ε a =
      (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) a := rfl

@[simp, grind =]
theorem bridgeTransProb_symm_inl (ε : ℝ) (d₁ : H₁.Dart) :
    bridgeTransProb H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)) =
      1 / (if d₁.fst = ξ₁ then (H₁.degree d₁.fst : ℝ) + ε else (H₁.degree d₁.fst : ℝ)) := by
  rw [bridgeTransProb_def, SimpleGraph.weightedTransProb_apply, bridgeWeight_symm_inl,
    bridgeDartEquiv_symm_inl_fst, ← bridgeMeasure_def, bridgeMeasure_inl]

@[simp, grind =]
theorem bridgeTransProb_symm_inr_inl (ε : ℝ) (d₂ : H₂.Dart) :
    bridgeTransProb H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))) =
      1 / (if d₂.fst = ξ₂ then (H₂.degree d₂.fst : ℝ) + ε else (H₂.degree d₂.fst : ℝ)) := by
  rw [bridgeTransProb_def, SimpleGraph.weightedTransProb_apply, bridgeWeight_symm_inr_inl,
    bridgeDartEquiv_symm_inr_inl_fst, ← bridgeMeasure_def, bridgeMeasure_inr]

@[simp, grind =]
theorem bridgeTransProb_symm_inr_inr_true (ε : ℝ) :
    bridgeTransProb H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr true))) =
      ε / ((H₁.degree ξ₁ : ℝ) + ε) := by
  rw [bridgeTransProb_def, SimpleGraph.weightedTransProb_apply, bridgeWeight_symm_inr_inr,
    bridgeDartEquiv_symm_inr_inr_fst]
  simp only [↓reduceIte, ← bridgeMeasure_def, bridgeMeasure_inl]

@[simp, grind =]
theorem bridgeTransProb_symm_inr_inr_false (ε : ℝ) :
    bridgeTransProb H₁ H₂ ξ₁ ξ₂ ε ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr false))) =
      ε / ((H₂.degree ξ₂ : ℝ) + ε) := by
  rw [bridgeTransProb_def, SimpleGraph.weightedTransProb_apply, bridgeWeight_symm_inr_inr,
    bridgeDartEquiv_symm_inr_inr_fst]
  simp only [Bool.false_eq_true, ↓reduceIte, ← bridgeMeasure_def, bridgeMeasure_inr]

/-- Boundary matrix `d_ε : Matrix (V₁ ⊕ V₂) (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart ℂ`. -/
noncomputable def bridgeBoundary (ε : ℝ) :
    Matrix (V₁ ⊕ V₂) (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart ℂ :=
  (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedBoundaryMatrix (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)

/-- Definitional expansion of `bridgeBoundary`. -/
theorem bridgeBoundary_def (ε : ℝ) :
    bridgeBoundary H₁ H₂ ξ₁ ξ₂ ε =
      (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedBoundaryMatrix (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) := rfl

@[simp, grind =]
theorem bridgeBoundary_apply (ε : ℝ) (x : V₁ ⊕ V₂) (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) :
    bridgeBoundary H₁ H₂ ξ₁ ξ₂ ε x a =
      if a.snd = x then (Real.sqrt (bridgeTransProb H₁ H₂ ξ₁ ξ₂ ε a.symm) : ℂ) else 0 := rfl

/-- Parameterized Grover time evolution matrix `U(ε) = S (2 d_ε* d_ε - I)` on
`(bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart`. -/
noncomputable def bridgeEvolution (ε : ℝ) :
    Matrix (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart ℂ :=
  (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedGroverMatrix (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)

/-- Definitional expansion of `bridgeEvolution`. -/
theorem bridgeEvolution_def (ε : ℝ) :
    bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε =
      (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedGroverMatrix (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) := rfl

/-- `bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε` coincides with `S * (2 • (d_εᴴ * d_ε) - 1)`. -/
theorem bridgeEvolution_eq_shift_mul_coin (ε : ℝ) :
    bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε =
      bridgeShift H₁ H₂ ξ₁ ξ₂ *
        ((2 : ℂ) • ((bridgeBoundary H₁ H₂ ξ₁ ξ₂ ε)ᴴ *
          bridgeBoundary H₁ H₂ ξ₁ ξ₂ ε) - 1) :=
  (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedGroverMatrix_eq_shift_mul_coin (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)

/-- `bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε` is unitary for every `0 ≤ ε` (including `ε = 0` and
`ε = 1`). -/
theorem bridgeEvolution_mem_unitaryGroup {ε : ℝ} (hε : 0 ≤ ε) :
    bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ∈
      Matrix.unitaryGroup (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart ℂ :=
  (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedGroverMatrix_mem_unitaryGroup
    (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) (bridgeWeight_nonneg H₁ H₂ ξ₁ ξ₂ hε)

end WalkOperators

/-! ### 3. Remark 2.1: Decoupled Limit `ε = 0` and Standard Grover Limit `ε = 1` -/

section BoundaryLimits

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
  (ξ₁ : V₁) (ξ₂ : V₂)

/-- At `ε = 1`, `bridgeEvolution` is literally the standard complex Grover matrix of
`bridgeGraph H₁ H₂ ξ₁ ξ₂`. -/
theorem bridgeEvolution_one :
    bridgeEvolution H₁ H₂ ξ₁ ξ₂ 1 = (bridgeGraph H₁ H₂ ξ₁ ξ₂).groverMatrix := by
  have hw1 : bridgeWeight H₁ H₂ ξ₁ ξ₂ 1 = fun _ ↦ 1 := by
    ext a
    obtain ⟨u, rfl⟩ := (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm.surjective a
    rcases u with d₁ | d₂ | b
    · simp
    · simp
    · cases b <;> simp
  rw [bridgeEvolution_def, hw1, SimpleGraph.weightedGroverMatrix_one]

/-- Remark 2.1 (`ε = 0`, `H₁` block): on `H₁.Dart × H₁.Dart`, `U(0)` equals `H₁.groverMatrix`. -/
theorem bridgeEvolution_zero_inl (a₁ b₁ : H₁.Dart) :
    bridgeEvolution H₁ H₂ ξ₁ ξ₂ 0
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl a₁))
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl b₁)) =
      H₁.groverMatrix a₁ b₁ := by
  rw [bridgeEvolution_def, SimpleGraph.weightedGroverMatrix_apply,
    SimpleGraph.weightedGroverRealMatrix_apply, H₁.groverMatrix_apply_eq_ite]
  have ha1 : ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl a₁)).fst = .inl a₁.fst := rfl
  have hb2 : ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl b₁)).snd = .inl b₁.snd := rfl
  have hsymm :
      (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl a₁) =
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl b₁)).symm ↔ a₁ = b₁.symm := by
    rw [dart_symm_symm_inl]
    constructor
    · intro h
      have h' := (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm.injective h
      exact Sum.inl.inj h'
    · intro h
      rw [h]
  have hp1 :
      Real.sqrt ((bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ 0)
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl a₁))) =
        (Real.sqrt (H₁.degree a₁.fst))⁻¹ := by
    rw [← bridgeTransProb_def, bridgeTransProb_symm_inl]
    by_cases h : a₁.fst = ξ₁ <;> simp [h, Real.sqrt_inv]
  have hp2 :
      Real.sqrt ((bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ 0)
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl b₁)).symm) =
        (Real.sqrt (H₁.degree b₁.snd))⁻¹ := by
    rw [dart_symm_symm_inl, ← bridgeTransProb_def, bridgeTransProb_symm_inl,
      SimpleGraph.Dart.fst_symm]
    by_cases h : b₁.snd = ξ₁ <;> simp [h, Real.sqrt_inv]
  rw [hp1, hp2, ha1, hb2]
  simp only [hsymm]
  by_cases h1 : a₁ = b₁.symm
  · have hdeg : (H₁.degree a₁.fst : ℝ) = (H₁.degree b₁.snd : ℝ) :=
      congrArg (fun v ↦ (H₁.degree v : ℝ)) (by rw [h1]; rfl)
    simp only [h1, ↓reduceIte, hdeg]
    have hmul : (Real.sqrt (H₁.degree b₁.snd))⁻¹ * (Real.sqrt (H₁.degree b₁.snd))⁻¹ =
        (H₁.degree b₁.snd : ℝ)⁻¹ := by
      rw [← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [mul_assoc, hmul, div_eq_mul_inv]
    push_cast
    rfl
  · by_cases h2 : b₁.snd = a₁.fst
    · have hdeg : (H₁.degree a₁.fst : ℝ) = (H₁.degree b₁.snd : ℝ) :=
        congrArg (fun v ↦ (H₁.degree v : ℝ)) h2.symm
      simp only [h1, ↓reduceIte, h2, hdeg]
      have hmul : (Real.sqrt (H₁.degree b₁.snd))⁻¹ * (Real.sqrt (H₁.degree b₁.snd))⁻¹ =
          (H₁.degree b₁.snd : ℝ)⁻¹ := by
        rw [← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [mul_assoc, hmul, div_eq_mul_inv]
      push_cast
      rfl
    · have hne : (Sum.inl b₁.snd : V₁ ⊕ V₂) ≠ Sum.inl a₁.fst := fun h ↦ h2 (Sum.inl.inj h)
      simp [h1, h2, hne]

/-- Remark 2.1 (`ε = 0`, `H₂` block): on `H₂.Dart × H₂.Dart`, `U(0)` equals `H₂.groverMatrix`. -/
theorem bridgeEvolution_zero_inr_inl (a₂ b₂ : H₂.Dart) :
    bridgeEvolution H₁ H₂ ξ₁ ξ₂ 0
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl a₂)))
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl b₂))) =
      H₂.groverMatrix a₂ b₂ := by
  rw [bridgeEvolution_def, SimpleGraph.weightedGroverMatrix_apply,
    SimpleGraph.weightedGroverRealMatrix_apply, H₂.groverMatrix_apply_eq_ite]
  have ha1 : ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl a₂))).fst = .inr a₂.fst := rfl
  have hb2 : ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl b₂))).snd = .inr b₂.snd := rfl
  have hsymm :
      (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl a₂)) =
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl b₂))).symm ↔ a₂ = b₂.symm := by
    rw [dart_symm_symm_inr_inl]
    constructor
    · intro h
      have h' := (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm.injective h
      exact Sum.inl.inj (Sum.inr.inj h')
    · intro h
      rw [h]
  have hp1 :
      Real.sqrt ((bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ 0)
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl a₂)))) =
        (Real.sqrt (H₂.degree a₂.fst))⁻¹ := by
    rw [← bridgeTransProb_def, bridgeTransProb_symm_inr_inl]
    by_cases h : a₂.fst = ξ₂ <;> simp [h, Real.sqrt_inv]
  have hp2 :
      Real.sqrt ((bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ 0)
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl b₂))).symm) =
        (Real.sqrt (H₂.degree b₂.snd))⁻¹ := by
    rw [dart_symm_symm_inr_inl, ← bridgeTransProb_def, bridgeTransProb_symm_inr_inl,
      SimpleGraph.Dart.fst_symm]
    by_cases h : b₂.snd = ξ₂ <;> simp [h, Real.sqrt_inv]
  rw [hp1, hp2, ha1, hb2]
  simp only [hsymm]
  by_cases h1 : a₂ = b₂.symm
  · have hdeg : (H₂.degree a₂.fst : ℝ) = (H₂.degree b₂.snd : ℝ) :=
      congrArg (fun v ↦ (H₂.degree v : ℝ)) (by rw [h1]; rfl)
    simp only [h1, ↓reduceIte, hdeg]
    have hmul : (Real.sqrt (H₂.degree b₂.snd))⁻¹ * (Real.sqrt (H₂.degree b₂.snd))⁻¹ =
        (H₂.degree b₂.snd : ℝ)⁻¹ := by
      rw [← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [mul_assoc, hmul, div_eq_mul_inv]
    push_cast
    rfl
  · by_cases h2 : b₂.snd = a₂.fst
    · have hdeg : (H₂.degree a₂.fst : ℝ) = (H₂.degree b₂.snd : ℝ) :=
        congrArg (fun v ↦ (H₂.degree v : ℝ)) h2.symm
      simp only [h1, ↓reduceIte, h2, hdeg]
      have hmul : (Real.sqrt (H₂.degree b₂.snd))⁻¹ * (Real.sqrt (H₂.degree b₂.snd))⁻¹ =
          (H₂.degree b₂.snd : ℝ)⁻¹ := by
        rw [← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [mul_assoc, hmul, div_eq_mul_inv]
      push_cast
      rfl
    · have hne : (Sum.inr b₂.snd : V₁ ⊕ V₂) ≠ Sum.inr a₂.fst := fun h ↦ h2 (Sum.inr.inj h)
      simp [h1, h2, hne]

/-- Remark 2.1 (`ε = 0`, bridge `e_*` block): on `e_* × e_*`, `U(0)` acts as the negated swap
`-δ_{b_1, !b_2}`. -/
theorem bridgeEvolution_zero_inr_inr (b₁ b₂ : Bool) :
    bridgeEvolution H₁ H₂ ξ₁ ξ₂ 0
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b₁)))
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b₂))) =
      if b₁ = !b₂ then -1 else 0 := by
  rw [bridgeEvolution_def, SimpleGraph.weightedGroverMatrix_apply,
    SimpleGraph.weightedGroverRealMatrix_apply]
  have hp1 :
      Real.sqrt ((bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ 0)
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b₁)))) = 0 := by
    cases b₁ <;> simp
  have hp2 :
      Real.sqrt ((bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedTransProb (bridgeWeight H₁ H₂ ξ₁ ξ₂ 0)
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b₂))).symm) = 0 := by
    rw [dart_symm_symm_inr_inr]
    cases b₂ <;> simp
  have hsymm :
      (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b₁)) =
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b₂))).symm ↔ b₁ = !b₂ := by
    rw [dart_symm_symm_inr_inr]
    constructor
    · intro h
      exact Sum.inr.inj (Sum.inr.inj ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm.injective h))
    · intro h
      rw [h]
  simp only [hp1, hp2, hsymm, mul_zero, zero_sub]
  by_cases hb : b₁ = !b₂ <;> simp [hb]

/-- Remark 2.1 (`ε = 0`, off-diagonal blocks): all matrix entries between `H₁.Dart`, `H₂.Dart`,
and `e_*` vanish identically at `ε = 0`. -/
theorem bridgeEvolution_zero_offdiag
    (u v : H₁.Dart ⊕ H₂.Dart ⊕ Bool)
    (h12 : ∀ a₁ b₁, ¬ (u = .inl a₁ ∧ v = .inl b₁))
    (h22 : ∀ a₂ b₂, ¬ (u = .inr (.inl a₂) ∧ v = .inr (.inl b₂)))
    (h33 : ∀ b₁ b₂, ¬ (u = .inr (.inr b₁) ∧ v = .inr (.inr b₂))) :
    bridgeEvolution H₁ H₂ ξ₁ ξ₂ 0
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm u)
        ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm v) = 0 := by
  rw [bridgeEvolution_def, SimpleGraph.weightedGroverMatrix_apply,
    SimpleGraph.weightedGroverRealMatrix_apply]
  rcases u with a₁ | a₂ | b₁ <;> rcases v with c₁ | c₂ | b₂
  · exact absurd ⟨rfl, rfl⟩ (h12 a₁ c₁)
  · simp [dart_symm_symm_inr_inl]
  · simp [dart_symm_symm_inr_inr]
  · simp [dart_symm_symm_inl]
  · exact absurd ⟨rfl, rfl⟩ (h22 a₂ c₂)
  · simp [dart_symm_symm_inr_inr]
  · simp [dart_symm_symm_inl]
  · simp [dart_symm_symm_inr_inl]
  · exact absurd ⟨rfl, rfl⟩ (h33 b₁ b₂)

end BoundaryLimits

/-! ### 4. Initial State, Finding Probabilities, and Conservation Law -/

section FindingProbabilities

/-- Initial quantum walk state `ψ₀` supported uniformly on `H₁.Dart`:
`ψ₀(a) = 1 / √|A₁|` for `a ∈ A₁` and `0` otherwise. -/
noncomputable def initialState {V₁ V₂ : Type*} [Fintype V₁]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] (ξ₁ : V₁) (ξ₂ : V₂) :
    EuclideanSpace ℂ (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart :=
  WithLp.toLp 2 fun a ↦
    match bridgeDartEquiv H₁ H₂ ξ₁ ξ₂ a with
    | .inl _ => ((Real.sqrt (Fintype.card H₁.Dart))⁻¹ : ℂ)
    | .inr _ => 0

/-- Definitional expansion of `initialState`. -/
theorem initialState_def {V₁ V₂ : Type*} [Fintype V₁]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] (ξ₁ : V₁) (ξ₂ : V₂) :
    initialState H₁ H₂ ξ₁ ξ₂ =
      WithLp.toLp 2 fun a ↦
        match bridgeDartEquiv H₁ H₂ ξ₁ ξ₂ a with
        | .inl _ => ((Real.sqrt (Fintype.card H₁.Dart))⁻¹ : ℂ)
        | .inr _ => 0 := rfl

@[simp, grind =]
theorem initialState_symm_inl {V₁ V₂ : Type*} [Fintype V₁]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] (ξ₁ : V₁) (ξ₂ : V₂)
    (d₁ : H₁.Dart) :
    initialState H₁ H₂ ξ₁ ξ₂ ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)) =
      ((Real.sqrt (Fintype.card H₁.Dart))⁻¹ : ℂ) := by
  rw [initialState_def, WithLp.ofLp_toLp, (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).apply_symm_apply]

@[simp, grind =]
theorem initialState_symm_inr_inl {V₁ V₂ : Type*} [Fintype V₁]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] (ξ₁ : V₁) (ξ₂ : V₂)
    (d₂ : H₂.Dart) :
    initialState H₁ H₂ ξ₁ ξ₂ ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))) = 0 := by
  rw [initialState_def, WithLp.ofLp_toLp, (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).apply_symm_apply]

@[simp, grind =]
theorem initialState_symm_inr_inr {V₁ V₂ : Type*} [Fintype V₁]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] (ξ₁ : V₁) (ξ₂ : V₂)
    (b : Bool) :
    initialState H₁ H₂ ξ₁ ξ₂ ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b))) = 0 := by
  rw [initialState_def, WithLp.ofLp_toLp, (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).apply_symm_apply]

private theorem sum_normSq_initialState {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (ξ₁ : V₁) (ξ₂ : V₂) (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁) :
    (∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart,
      Complex.normSq ((initialState H₁ H₂ ξ₁ ξ₂).ofLp a)) = 1 := by
  have hpos1 : 0 < Fintype.card H₁.Dart := by
    obtain ⟨v₀⟩ := hconn₁.nonempty
    have hdeg := hconn₁.degree_pos_of_two_le_card h2₁ v₀
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (H₁.card_neighborFinset_eq_degree v₀ ▸ hdeg)
    exact Fintype.card_pos_iff.mpr ⟨⟨(v₀, w₀), (H₁.mem_neighborFinset v₀ w₀).mp hw₀⟩⟩
  rw [Fintype.sum_equiv (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂) _
    (fun y ↦ Complex.normSq ((initialState H₁ H₂ ξ₁ ξ₂).ofLp
      ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm y)))
    (fun a ↦ by simp only [(bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm_apply_apply])]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [initialState_symm_inl, initialState_symm_inr_inl, initialState_symm_inr_inr,
    Complex.normSq_zero, Finset.sum_const_zero, add_zero]
  have hval :
      Complex.normSq ((Real.sqrt (Fintype.card H₁.Dart))⁻¹ : ℂ) =
        (Fintype.card H₁.Dart : ℝ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.normSq_ofReal, ← sq, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos1.ne')

/-- Squared Euclidean norm of `initialState` equals `1` whenever `H₁` is connected and
`2 ≤ Fintype.card V₁`. -/
theorem normSq_initialState {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (ξ₁ : V₁) (ξ₂ : V₂) (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁) :
    ‖initialState H₁ H₂ ξ₁ ξ₂‖ ^ 2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
  exact sum_normSq_initialState H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁

/-- Subgraph indicator predicate classifying darts into `H₀` (bridge `e_*`, index `0`), `H₁`
(index `1`), and `H₂` (index `2`). -/
def inSubgraph {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂)
    (j : Fin 3) (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) : Bool :=
  match j.val, bridgeDartEquiv H₁ H₂ ξ₁ ξ₂ a with
  | 0, .inr (.inr _) => true
  | 1, .inl _ => true
  | 2, .inr (.inl _) => true
  | _, _ => false

@[simp, grind =]
theorem inSubgraph_zero {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂)
    (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) :
    inSubgraph H₁ H₂ ξ₁ ξ₂ 0 a =
      match bridgeDartEquiv H₁ H₂ ξ₁ ξ₂ a with
      | .inr (.inr _) => true
      | _ => false := by
  dsimp only [inSubgraph]
  rcases bridgeDartEquiv H₁ H₂ ξ₁ ξ₂ a with _ | _ | _ <;> rfl

@[simp, grind =]
theorem inSubgraph_one {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂)
    (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) :
    inSubgraph H₁ H₂ ξ₁ ξ₂ 1 a =
      match bridgeDartEquiv H₁ H₂ ξ₁ ξ₂ a with
      | .inl _ => true
      | _ => false := by
  dsimp only [inSubgraph]
  rcases bridgeDartEquiv H₁ H₂ ξ₁ ξ₂ a with _ | _ | _ <;> rfl

@[simp, grind =]
theorem inSubgraph_two {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂)
    (a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart) :
    inSubgraph H₁ H₂ ξ₁ ξ₂ 2 a =
      match bridgeDartEquiv H₁ H₂ ξ₁ ξ₂ a with
      | .inr (.inl _) => true
      | _ => false := by
  dsimp only [inSubgraph]
  rcases bridgeDartEquiv H₁ H₂ ξ₁ ξ₂ a with _ | _ | _ <;> rfl

private lemma inSubgraph_symm_inl {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂) (d₁ : H₁.Dart) :
    inSubgraph H₁ H₂ ξ₁ ξ₂ 1 ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)) = true := by
  rw [inSubgraph_one, (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).apply_symm_apply]

private lemma inSubgraph_one_symm_inr_inl {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂) (d₂ : H₂.Dart) :
    inSubgraph H₁ H₂ ξ₁ ξ₂ 1 ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))) = false := by
  rw [inSubgraph_one, (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).apply_symm_apply]

private lemma inSubgraph_one_symm_inr_inr {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂) (b : Bool) :
    inSubgraph H₁ H₂ ξ₁ ξ₂ 1 ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b))) = false := by
  rw [inSubgraph_one, (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).apply_symm_apply]

private lemma inSubgraph_two_symm_inl {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂) (d₁ : H₁.Dart) :
    inSubgraph H₁ H₂ ξ₁ ξ₂ 2 ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)) = false := by
  rw [inSubgraph_two, (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).apply_symm_apply]

private lemma inSubgraph_two_symm_inr_inl {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂) (d₂ : H₂.Dart) :
    inSubgraph H₁ H₂ ξ₁ ξ₂ 2 ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))) = true := by
  rw [inSubgraph_two, (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).apply_symm_apply]

private lemma inSubgraph_two_symm_inr_inr {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂) (b : Bool) :
    inSubgraph H₁ H₂ ξ₁ ξ₂ 2 ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b))) = false := by
  rw [inSubgraph_two, (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).apply_symm_apply]

private lemma inSubgraph_zero_symm_inl {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂) (d₁ : H₁.Dart) :
    inSubgraph H₁ H₂ ξ₁ ξ₂ 0 ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁)) = false := by
  rw [inSubgraph_zero, (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).apply_symm_apply]

private lemma inSubgraph_zero_symm_inr_inl {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂) (d₂ : H₂.Dart) :
    inSubgraph H₁ H₂ ξ₁ ξ₂ 0 ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂))) = false := by
  rw [inSubgraph_zero, (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).apply_symm_apply]

private lemma inSubgraph_zero_symm_inr_inr {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂) (b : Bool) :
    inSubgraph H₁ H₂ ξ₁ ξ₂ 0 ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b))) = true := by
  rw [inSubgraph_zero, (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).apply_symm_apply]

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
  (ξ₁ : V₁) (ξ₂ : V₂)

/-- Finding probability `μ_t(H_j) = ∑_{a ∈ A_j} |⟨a | U(ε)^t | ψ₀⟩|²` of locating the quantum
walker on subgraph `H_j` (`j = 0` for the bridge `e_*`, `j = 1` for `H₁`, `j = 2` for `H₂`)
at discrete time `t : ℕ`. -/
noncomputable def findingProb (ε : ℝ) (j : Fin 3) (t : ℕ) : ℝ :=
  ∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart,
    if inSubgraph H₁ H₂ ξ₁ ξ₂ j a then
      Complex.normSq (((bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ^ t) *ᵥ
        (initialState H₁ H₂ ξ₁ ξ₂).ofLp) a)
    else 0

/-- Definitional expansion of `findingProb`. -/
theorem findingProb_def (ε : ℝ) (j : Fin 3) (t : ℕ) :
    findingProb H₁ H₂ ξ₁ ξ₂ ε j t =
      ∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart,
        if inSubgraph H₁ H₂ ξ₁ ξ₂ j a then
          Complex.normSq (((bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ^ t) *ᵥ
            (initialState H₁ H₂ ξ₁ ξ₂).ofLp) a)
        else 0 := rfl

/-- Explicit sum representation of `μ_t(H₁)` over `H₁.Dart`. -/
theorem findingProb_one_eq_sum (ε : ℝ) (t : ℕ) :
    findingProb H₁ H₂ ξ₁ ξ₂ ε 1 t =
      ∑ d₁ : H₁.Dart,
        Complex.normSq (((bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ^ t) *ᵥ
          (initialState H₁ H₂ ξ₁ ξ₂).ofLp)
          ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inl d₁))) := by
  rw [findingProb_def,
    Fintype.sum_equiv (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂) _
      (fun y ↦ if inSubgraph H₁ H₂ ξ₁ ξ₂ 1 ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm y) then
        Complex.normSq (((bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ^ t) *ᵥ
          (initialState H₁ H₂ ξ₁ ξ₂).ofLp)
          ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm y)) else 0)
      (fun a ↦ by simp only [(bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm_apply_apply]),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [inSubgraph_symm_inl, inSubgraph_one_symm_inr_inl, inSubgraph_one_symm_inr_inr,
    ↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero, add_zero]

/-- Explicit sum representation of `μ_t(H₂)` over `H₂.Dart`. -/
theorem findingProb_two_eq_sum (ε : ℝ) (t : ℕ) :
    findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t =
      ∑ d₂ : H₂.Dart,
        Complex.normSq (((bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ^ t) *ᵥ
          (initialState H₁ H₂ ξ₁ ξ₂).ofLp)
          ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inl d₂)))) := by
  rw [findingProb_def,
    Fintype.sum_equiv (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂) _
      (fun y ↦ if inSubgraph H₁ H₂ ξ₁ ξ₂ 2 ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm y) then
        Complex.normSq (((bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ^ t) *ᵥ
          (initialState H₁ H₂ ξ₁ ξ₂).ofLp)
          ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm y)) else 0)
      (fun a ↦ by simp only [(bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm_apply_apply]),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [inSubgraph_two_symm_inl, inSubgraph_two_symm_inr_inl, inSubgraph_two_symm_inr_inr,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero]

/-- Explicit sum representation of `μ_t(H₀)` over the two bridge darts in `e_*`. -/
theorem findingProb_zero_eq_sum (ε : ℝ) (t : ℕ) :
    findingProb H₁ H₂ ξ₁ ξ₂ ε 0 t =
      ∑ b : Bool,
        Complex.normSq (((bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ^ t) *ᵥ
          (initialState H₁ H₂ ξ₁ ξ₂).ofLp)
          ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm (.inr (.inr b)))) := by
  rw [findingProb_def,
    Fintype.sum_equiv (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂) _
      (fun y ↦ if inSubgraph H₁ H₂ ξ₁ ξ₂ 0 ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm y) then
        Complex.normSq (((bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ^ t) *ᵥ
          (initialState H₁ H₂ ξ₁ ξ₂).ofLp)
          ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm y)) else 0)
      (fun a ↦ by simp only [(bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm_apply_apply]),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [inSubgraph_zero_symm_inl, inSubgraph_zero_symm_inr_inl, inSubgraph_zero_symm_inr_inr,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add]

/-- Finding probabilities are always nonnegative. -/
theorem findingProb_nonneg (ε : ℝ) (j : Fin 3) (t : ℕ) :
    0 ≤ findingProb H₁ H₂ ξ₁ ξ₂ ε j t := by
  rw [findingProb_def]
  exact Finset.sum_nonneg fun a _ ↦ by
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

/-- Total probability conservation at every time step `t`:
`μ_t(H₀) + μ_t(H₁) + μ_t(H₂) = 1` for all `0 ≤ ε`. -/
theorem findingProb_sum_eq_one {ε : ℝ} (hε : 0 ≤ ε)
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁) (t : ℕ) :
    findingProb H₁ H₂ ξ₁ ξ₂ ε 0 t + findingProb H₁ H₂ ξ₁ ξ₂ ε 1 t +
      findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t = 1 := by
  have hU_mem : bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ∈
      Matrix.unitaryGroup (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart ℂ :=
    bridgeEvolution_mem_unitaryGroup H₁ H₂ ξ₁ ξ₂ hε
  have hUt_mem : bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ^ t ∈
      Matrix.unitaryGroup (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart ℂ :=
    pow_mem hU_mem t
  have hstar :
      (bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ^ t)ᴴ * (bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ^ t) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hUt_mem
  let U : Matrix (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart ℂ :=
    bridgeEvolution H₁ H₂ ξ₁ ξ₂ ε ^ t
  let x : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ := (initialState H₁ H₂ ξ₁ ξ₂).ofLp
  have hsum_c :
      (∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart, (Complex.normSq ((U *ᵥ x) a) : ℂ)) =
        ∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart, (Complex.normSq (x a) : ℂ) := by
    have h1 : ∀ v : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart → ℂ,
        (∑ a, (Complex.normSq (v a) : ℂ)) = star v ⬝ᵥ v := fun v ↦ by
      simp [dotProduct, Complex.normSq_eq_conj_mul_self, mul_comm]
    rw [h1 (U *ᵥ x), h1 x, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hstar, Matrix.vecMul_one]
  have hsum_r :
      (∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart, Complex.normSq ((U *ᵥ x) a)) = 1 := by
    have hsum_r' :
        (∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart, Complex.normSq ((U *ᵥ x) a)) =
          ∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart, Complex.normSq (x a) := by
      exact_mod_cast hsum_c
    exact hsum_r'.trans (sum_normSq_initialState H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁)
  rw [findingProb_zero_eq_sum, findingProb_one_eq_sum, findingProb_two_eq_sum]
  rw [Fintype.sum_equiv (bridgeDartEquiv H₁ H₂ ξ₁ ξ₂) _
      (fun y ↦ Complex.normSq ((U *ᵥ x) ((bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm y)))
      (fun a ↦ by simp only [(bridgeDartEquiv H₁ H₂ ξ₁ ξ₂).symm_apply_apply]),
    Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum_r
  linarith

/-- Conservation of probability: `μ_t(H₀) = 1 - μ_t(H₁) - μ_t(H₂)` (and each `μ_t(H_j) ≤ 1`). -/
theorem findingProb_zero_eq_one_sub {ε : ℝ} (hε : 0 ≤ ε)
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁) (t : ℕ) :
    findingProb H₁ H₂ ξ₁ ξ₂ ε 0 t =
      1 - findingProb H₁ H₂ ξ₁ ξ₂ ε 1 t - findingProb H₁ H₂ ξ₁ ξ₂ ε 2 t := by
  linarith [findingProb_sum_eq_one H₁ H₂ ξ₁ ξ₂ hε hconn₁ h2₁ t]

/-- Every finding probability `μ_t(H_j)` is bounded above by `1`. -/
theorem findingProb_le_one {ε : ℝ} (hε : 0 ≤ ε)
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁) (j : Fin 3) (t : ℕ) :
    findingProb H₁ H₂ ξ₁ ξ₂ ε j t ≤ 1 := by
  have hsum := findingProb_sum_eq_one H₁ H₂ ξ₁ ξ₂ hε hconn₁ h2₁ t
  have h0 := findingProb_nonneg H₁ H₂ ξ₁ ξ₂ ε 0 t
  have h1 := findingProb_nonneg H₁ H₂ ξ₁ ξ₂ ε 1 t
  have h2 := findingProb_nonneg H₁ H₂ ξ₁ ξ₂ ε 2 t
  fin_cases j <;> dsimp <;> linarith

end FindingProbabilities

end Papers.arxiv_2511_12872
