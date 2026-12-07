module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Zhou, Yicheng Wang, Pan Li,
   "Branching Strategies Based on Subgraph GNNs: A Study on Theoretical Promise versus Practical
   Reality", arXiv:2512.09355 (v1), https://arxiv.org/abs/2512.09355. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2512_09355.MILPDefs

/-!
# Bipartite MILP Graph Encoding and GNN Architectures

This module formalizes Definitions 5–8 and the `ModifiedSubgraphGNN` architecture from
Section 3 of Zhou, Wang, and Li (`arXiv:2512.09355v1`):

1. **Bipartite MILP encoding (`def:bipartite-rep`)**: `varFeatureEncode`, `varFeatureVec`,
   `consFeatureVec`, `StandardMILP.varNeighbors`, and `StandardMILP.consNeighbors`.
2. **ReLU-MLP realizability predicates**: `IsReluMLP`, `IsReluMLPTwo`, `IsReluMLPThree`.
3. **Bipartite GNN architectures**: `BipartiteSubgraphGNN` (Definition 6), `BipartiteMPNN`
   (Definition 7), `BipartiteTwoFGNN` (Definition 8), and `ModifiedSubgraphGNN` (Lemma 4),
   together with `layerStates`, `eval`, and `IsMLP` realizability APIs.

## Source correspondence

From `main.tex` (`arXiv:2512.09355v1`):
- Definition 5 (`main.tex:227-236`): `varFeatureEncode`,
  `varFeatureVec`, `consFeatureVec`, `StandardMILP.varNeighbors`, `StandardMILP.consNeighbors`.
- Definition 6 (`main.tex:247-267`): `BipartiteSubgraphGNN`,
  `BipartiteSubgraphGNN.layerStates`, `BipartiteSubgraphGNN.eval`, `BipartiteSubgraphGNN.IsMLP`.
- Definition 7 (`main.tex:271-290`): `BipartiteMPNN`,
  `BipartiteMPNN.layerStates`, `BipartiteMPNN.eval`, `BipartiteMPNN.IsMLP`.
- Definition 8 (`main.tex:292-311`): `BipartiteTwoFGNN`,
  `BipartiteTwoFGNN.layerStates`, `BipartiteTwoFGNN.eval`, `BipartiteTwoFGNN.IsMLP`.
- Lemma 4 architecture (`main.tex:331-333`): `ModifiedSubgraphGNN`,
  `ModifiedSubgraphGNN.layerStates`, `ModifiedSubgraphGNN.eval`, `ModifiedSubgraphGNN.IsMLP`.

## Formalization notes

None in the definitions; notes for Lemma 4, Theorem 3, and Theorem 1 are documented in
`README.md`.
-/

public section

namespace Papers.arxiv_2512_09355

open NeuralNetwork

/-! ### Bipartite MILP Representation (Definition 5) -/

/-- Injectively encode variable metadata `(c, l, u, isInt)` into `ℝ^6`. -/
noncomputable def varFeatureEncode (c : ℝ) (l : WithBot ℝ) (u : WithTop ℝ) (isInt : Bool) :
    Fin 6 → ℝ
  | 0 => c
  | 1 => l.recBotCoe 0 (fun _ ↦ 1)
  | 2 => l.recBotCoe 0 id
  | 3 => u.recTopCoe 0 (fun _ ↦ 1)
  | 4 => u.recTopCoe 0 id
  | 5 => if isInt then 1 else 0

lemma varFeatureEncode_apply_zero (c : ℝ) (l : WithBot ℝ) (u : WithTop ℝ) (b : Bool) :
    varFeatureEncode c l u b 0 = c := by
  unfold varFeatureEncode; rfl

lemma varFeatureEncode_apply_one (c : ℝ) (l : WithBot ℝ) (u : WithTop ℝ) (b : Bool) :
    varFeatureEncode c l u b 1 = l.recBotCoe 0 (fun _ ↦ 1) := by
  unfold varFeatureEncode; rfl

lemma varFeatureEncode_apply_two (c : ℝ) (l : WithBot ℝ) (u : WithTop ℝ) (b : Bool) :
    varFeatureEncode c l u b 2 = l.recBotCoe 0 id := by
  unfold varFeatureEncode; rfl

lemma varFeatureEncode_apply_three (c : ℝ) (l : WithBot ℝ) (u : WithTop ℝ) (b : Bool) :
    varFeatureEncode c l u b 3 = u.recTopCoe 0 (fun _ ↦ 1) := by
  unfold varFeatureEncode; rfl

lemma varFeatureEncode_apply_four (c : ℝ) (l : WithBot ℝ) (u : WithTop ℝ) (b : Bool) :
    varFeatureEncode c l u b 4 = u.recTopCoe 0 id := by
  unfold varFeatureEncode; rfl

lemma varFeatureEncode_apply_five (c : ℝ) (l : WithBot ℝ) (u : WithTop ℝ) (b : Bool) :
    varFeatureEncode c l u b 5 = if b then 1 else 0 := by
  unfold varFeatureEncode; rfl

theorem varFeatureEncode_injective :
    Function.Injective (fun q : ℝ × WithBot ℝ × WithTop ℝ × Bool ↦
      varFeatureEncode q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  rintro ⟨c₁, l₁, u₁, b₁⟩ ⟨c₂, l₂, u₂, b₂⟩ h
  have h0 := congrFun h 0
  simp only [varFeatureEncode_apply_zero] at h0
  have h1 := congrFun h 1
  simp only [varFeatureEncode_apply_one] at h1
  have h2 := congrFun h 2
  simp only [varFeatureEncode_apply_two] at h2
  have h3 := congrFun h 3
  simp only [varFeatureEncode_apply_three] at h3
  have h4 := congrFun h 4
  simp only [varFeatureEncode_apply_four] at h4
  have h5 := congrFun h 5
  simp only [varFeatureEncode_apply_five] at h5
  have hl : l₁ = l₂ := by
    cases l₁ with
    | bot =>
      cases l₂ with
      | bot => rfl
      | coe r₂ => simp at h1
    | coe r₁ =>
      cases l₂ with
      | bot => simp at h1
      | coe r₂ =>
        simp only [WithBot.recBotCoe_coe, id_eq] at h2
        rw [h2]
  have hu : u₁ = u₂ := by
    cases u₁ with
    | top =>
      cases u₂ with
      | top => rfl
      | coe r₂ => simp at h3
    | coe r₁ =>
      cases u₂ with
      | top => simp at h3
      | coe r₂ =>
        simp only [WithTop.recTopCoe_coe, id_eq] at h4
        rw [h4]
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> simp at h5 ⊢
  subst h0 hl hu hb
  rfl

/-- Encoded feature vector `F_j ∈ ℝ^6` of variable node `j` in MILP `P`. -/
noncomputable def varFeatureVec {m n : ℕ} (P : StandardMILP m n) (j : Fin n) : Fin 6 → ℝ :=
  varFeatureEncode (P.c j) (P.l j) (P.u j) (decide (j.val < P.r))

lemma varFeatureVec_def {m n : ℕ} (P : StandardMILP m n) (j : Fin n) :
    varFeatureVec P j = varFeatureEncode (P.c j) (P.l j) (P.u j) (decide (j.val < P.r)) := by
  unfold varFeatureVec; rfl

/-- Encoded feature vector `F_i = ![b_i] ∈ ℝ^1` of constraint node `i` in MILP `P`. -/
def consFeatureVec {m n : ℕ} (P : StandardMILP m n) (i : Fin m) : Fin 1 → ℝ :=
  fun _ ↦ P.b i

lemma consFeatureVec_def {m n : ℕ} (P : StandardMILP m n) (i : Fin m) :
    consFeatureVec P i = fun _ ↦ P.b i := by
  unfold consFeatureVec; rfl

@[simp, grind =]
lemma consFeatureVec_apply {m n : ℕ} (P : StandardMILP m n) (i : Fin m) (k : Fin 1) :
    consFeatureVec P i k = P.b i := by
  unfold consFeatureVec; rfl

lemma varFeatureVec_eq_iff {m₁ n₁ m₂ n₂ : ℕ} (P₁ : StandardMILP m₁ n₁) (P₂ : StandardMILP m₂ n₂)
    (j₁ : Fin n₁) (j₂ : Fin n₂) :
    varFeatureVec P₁ j₁ = varFeatureVec P₂ j₂ ↔
      P₁.c j₁ = P₂.c j₂ ∧ P₁.l j₁ = P₂.l j₂ ∧ P₁.u j₁ = P₂.u j₂ ∧
        decide (j₁.val < P₁.r) = decide (j₂.val < P₂.r) := by
  constructor
  · intro h
    rw [varFeatureVec_def, varFeatureVec_def] at h
    have hinv := @varFeatureEncode_injective
      (P₁.c j₁, P₁.l j₁, P₁.u j₁, decide (j₁.val < P₁.r))
      (P₂.c j₂, P₂.l j₂, P₂.u j₂, decide (j₂.val < P₂.r)) h
    simpa [Prod.mk.injEq] using hinv
  · rintro ⟨hc, hl, hu, hr⟩
    rw [varFeatureVec_def, varFeatureVec_def, hc, hl, hu, hr]

namespace StandardMILP

/-- Variable neighbors `𝒩_W(i) = {j ∈ W : A_{ij} ≠ 0}` of constraint node `i`. -/
noncomputable def varNeighbors {m n : ℕ} (P : StandardMILP m n) (i : Fin m) : Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter fun j ↦ P.A i j ≠ 0

/-- Constraint neighbors `𝒩_V(j) = {i ∈ V : A_{ij} ≠ 0}` of variable node `j`. -/
noncomputable def consNeighbors {m n : ℕ} (P : StandardMILP m n) (j : Fin n) : Finset (Fin m) :=
  by
    classical
    exact Finset.univ.filter fun i ↦ P.A i j ≠ 0

@[simp, grind =]
lemma mem_varNeighbors_iff {m n : ℕ} (P : StandardMILP m n) (i : Fin m) (j : Fin n) :
    j ∈ P.varNeighbors i ↔ P.A i j ≠ 0 := by
  unfold varNeighbors
  simp

@[simp, grind =]
lemma mem_consNeighbors_iff {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (i : Fin m) :
    i ∈ P.consNeighbors j ↔ P.A i j ≠ 0 := by
  unfold consNeighbors
  simp

end StandardMILP

/-! ### Vector Concatenation Slices and ReLU-MLP Realizability -/

/-- Left slice of `Fin.append`. -/
def finLeft {m n : ℕ} (z : Fin (m + n) → ℝ) : Fin m → ℝ :=
  fun i ↦ z (Fin.castAdd n i)

/-- Right slice of `Fin.append`. -/
def finRight {m n : ℕ} (z : Fin (m + n) → ℝ) : Fin n → ℝ :=
  fun j ↦ z (Fin.natAdd m j)

@[simp, grind =]
lemma finLeft_append {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    finLeft (Fin.append u v) = u := by
  ext i; simp [finLeft]

@[simp, grind =]
lemma finRight_append {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    finRight (Fin.append u v) = v := by
  ext j; simp [finRight]

lemma append_finLeft_finRight {m n : ℕ} (z : Fin (m + n) → ℝ) :
    Fin.append (finLeft z) (finRight z) = z := by
  ext idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · simp [finLeft]
  · simp [finRight]

/-- Predicate asserting that `fn : (Fin dIn → ℝ) → (Fin dOut → ℝ)` is realized everywhere by a
ReLU artificial neural network (`ANN`). -/
def IsReluMLP {dIn dOut : ℕ} (fn : (Fin dIn → ℝ) → (Fin dOut → ℝ)) : Prop :=
  ∃ (Φ : ANN) (hin : Φ.inDim = dIn) (hout : Φ.outDim = dOut),
    ∀ x : Fin dIn → ℝ, fn x = Φ.realizeAt relu hin hout x

lemma isReluMLP_def {dIn dOut : ℕ} (fn : (Fin dIn → ℝ) → (Fin dOut → ℝ)) :
    IsReluMLP fn =
      (∃ (Φ : ANN) (hin : Φ.inDim = dIn) (hout : Φ.outDim = dOut),
        ∀ x : Fin dIn → ℝ, fn x = Φ.realizeAt relu hin hout x) := by
  unfold IsReluMLP; rfl

/-- Binary ReLU-MLP realizability via concatenation `Fin.append a b`. -/
def IsReluMLPTwo {d₁ d₂ dOut : ℕ}
    (fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin dOut → ℝ)) : Prop :=
  IsReluMLP (fun z : Fin (d₁ + d₂) → ℝ ↦ fn (finLeft z) (finRight z))

/-- Ternary ReLU-MLP realizability via concatenation `Fin.append a (Fin.append b c)`. -/
def IsReluMLPThree {d₁ d₂ d₃ dOut : ℕ}
    (fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin d₃ → ℝ) → (Fin dOut → ℝ)) : Prop :=
  IsReluMLP (fun z : Fin (d₁ + (d₂ + d₃)) → ℝ ↦
    fn (finLeft z) (finLeft (finRight z)) (finRight (finRight z)))

lemma isReluMLPTwo_iff {d₁ d₂ dOut : ℕ}
    (fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin dOut → ℝ)) :
    IsReluMLPTwo fn ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = d₁ + d₂) (hout : Φ.outDim = dOut),
        ∀ a b, fn a b = Φ.realizeAt relu hin hout (Fin.append a b) := by
  unfold IsReluMLPTwo IsReluMLP
  constructor
  · rintro ⟨Φ, hin, hout, h⟩
    refine ⟨Φ, hin, hout, fun a b ↦ ?_⟩
    simpa [finLeft_append, finRight_append] using h (Fin.append a b)
  · rintro ⟨Φ, hin, hout, h⟩
    refine ⟨Φ, hin, hout, fun z ↦ ?_⟩
    simpa [append_finLeft_finRight] using h (finLeft z) (finRight z)

lemma isReluMLPThree_iff {d₁ d₂ d₃ dOut : ℕ}
    (fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin d₃ → ℝ) → (Fin dOut → ℝ)) :
    IsReluMLPThree fn ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = d₁ + (d₂ + d₃)) (hout : Φ.outDim = dOut),
        ∀ a b c, fn a b c = Φ.realizeAt relu hin hout (Fin.append a (Fin.append b c)) := by
  unfold IsReluMLPThree IsReluMLP
  constructor
  · rintro ⟨Φ, hin, hout, h⟩
    refine ⟨Φ, hin, hout, fun a b c ↦ ?_⟩
    simpa [finLeft_append, finRight_append] using h (Fin.append a (Fin.append b c))
  · rintro ⟨Φ, hin, hout, h⟩
    refine ⟨Φ, hin, hout, fun z ↦ ?_⟩
    have hrec : Fin.append (finLeft z)
        (Fin.append (finLeft (finRight z)) (finRight (finRight z))) = z := by
      rw [append_finLeft_finRight, append_finLeft_finRight]
    simpa [hrec] using h (finLeft z) (finLeft (finRight z)) (finRight (finRight z))

/-- Convert a Boolean indicator `b : Bool` to `![if b then 1 else 0] : Fin 1 → ℝ`. -/
def boolToVec (b : Bool) : Fin 1 → ℝ :=
  fun _ ↦ if b then 1 else 0

@[simp, grind =]
lemma boolToVec_apply (b : Bool) (i : Fin 1) :
    boolToVec b i = if b then 1 else 0 := by
  unfold boolToVec; rfl

lemma boolToVec_injective : Function.Injective boolToVec := by
  intro b₁ b₂ h
  have h0 := congrFun h 0
  cases b₁ <;> cases b₂ <;> simp at h0 ⊢

/-! ### Bipartite Graph Neural Network Architectures (Definitions 6–8 & Lemma 4) -/

/-- Node-anchored Subgraph GNN for bipartite MILP graphs (`def:subgraph-gnn`,
`main.tex:247-267`). -/
structure BipartiteSubgraphGNN (L : ℕ) (dV dW mV mW : ℕ → ℕ) (dOut : ℕ) where
  /-- Constraint initializer `p^0(F_i, F_{j'})`. -/
  p0 : (Fin 1 → ℝ) → (Fin 6 → ℝ) → (Fin (dV 0) → ℝ)
  /-- Variable initializer `q^0(F_j, F_{j'}, 1_{j=j'})`. -/
  q0 : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 1 → ℝ) → (Fin (dW 0) → ℝ)
  /-- Constraint update `p^l`. -/
  p : (l : ℕ) → (Fin (dV l) → ℝ) → (Fin (mV l) → ℝ) → (Fin (dV (l + 1)) → ℝ)
  /-- Variable update `q^l`. -/
  q : (l : ℕ) → (Fin (dW l) → ℝ) → (Fin (mW l) → ℝ) → (Fin (dW (l + 1)) → ℝ)
  /-- Variable-to-constraint edge message `f^l`. -/
  f : (l : ℕ) → (Fin (dW l) → ℝ) → ℝ → (Fin (mV l) → ℝ)
  /-- Constraint-to-variable edge message `g^l`. -/
  g : (l : ℕ) → (Fin (dV l) → ℝ) → ℝ → (Fin (mW l) → ℝ)
  /-- Final anchor-level readout `r(∑_i s^L_{ij'}, ∑_j t^L_{jj'})`. -/
  r : (Fin (dV L) → ℝ) → (Fin (dW L) → ℝ) → (Fin dOut → ℝ)

namespace BipartiteSubgraphGNN

/-- Recursive layer embeddings `(s^l_{·, j'}, t^l_{·, j'})` for anchor `jAnchor`. -/
noncomputable def layerStates {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteSubgraphGNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) :
    (l : ℕ) → (Fin m → (Fin (dV l) → ℝ)) × (Fin n → (Fin (dW l) → ℝ))
  | 0 =>
    (fun i ↦ net.p0 (consFeatureVec P i) (varFeatureVec P jAnchor),
     fun j ↦ net.q0 (varFeatureVec P j) (varFeatureVec P jAnchor)
       (boolToVec (decide (j = jAnchor))))
  | l + 1 =>
    let prev := net.layerStates P jAnchor l
    (fun i ↦ net.p l (prev.1 i) (∑ j ∈ P.varNeighbors i, net.f l (prev.2 j) (P.A i j)),
     fun j ↦ net.q l (prev.2 j) (∑ i ∈ P.consNeighbors j, net.g l (prev.1 i) (P.A i j)))

@[simp, grind =]
lemma layerStates_zero {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteSubgraphGNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) :
    net.layerStates P jAnchor 0 =
      (fun i ↦ net.p0 (consFeatureVec P i) (varFeatureVec P jAnchor),
       fun j ↦ net.q0 (varFeatureVec P j) (varFeatureVec P jAnchor)
         (boolToVec (decide (j = jAnchor)))) := by
  rw [layerStates.eq_1]

@[simp, grind =]
lemma layerStates_succ {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteSubgraphGNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) (l : ℕ) :
    net.layerStates P jAnchor (l + 1) =
      let prev := net.layerStates P jAnchor l
      (fun i ↦ net.p l (prev.1 i) (∑ j ∈ P.varNeighbors i, net.f l (prev.2 j) (P.A i j)),
       fun j ↦ net.q l (prev.2 j) (∑ i ∈ P.consNeighbors j, net.g l (prev.1 i) (P.A i j))) := by
  rw [layerStates.eq_2]

/-- Final output vector `y_{j'}` of a `BipartiteSubgraphGNN` on MILP `P` at variable `j'`. -/
noncomputable def eval {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteSubgraphGNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) : Fin dOut → ℝ :=
  let final := net.layerStates P jAnchor L
  net.r (∑ i : Fin m, final.1 i) (∑ j : Fin n, final.2 j)

lemma eval_def {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteSubgraphGNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) :
    net.eval P jAnchor =
      let final := net.layerStates P jAnchor L
      net.r (∑ i : Fin m, final.1 i) (∑ j : Fin n, final.2 j) := by
  unfold eval; rfl

/-- Predicate asserting that every component function of `net` is modeled by a ReLU MLP. -/
def IsMLP {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteSubgraphGNN L dV dW mV mW dOut) : Prop :=
  IsReluMLPTwo net.p0 ∧
    IsReluMLPThree net.q0 ∧
    (∀ l < L, IsReluMLPTwo (net.p l)) ∧
    (∀ l < L, IsReluMLPTwo (net.q l)) ∧
    (∀ l < L, IsReluMLPTwo (fun t (e : Fin 1 → ℝ) ↦ net.f l t (e 0))) ∧
    (∀ l < L, IsReluMLPTwo (fun s (e : Fin 1 → ℝ) ↦ net.g l s (e 0))) ∧
    IsReluMLPTwo net.r

lemma isMLP_def {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteSubgraphGNN L dV dW mV mW dOut) :
    net.IsMLP =
      (IsReluMLPTwo net.p0 ∧
        IsReluMLPThree net.q0 ∧
        (∀ l < L, IsReluMLPTwo (net.p l)) ∧
        (∀ l < L, IsReluMLPTwo (net.q l)) ∧
        (∀ l < L, IsReluMLPTwo (fun t (e : Fin 1 → ℝ) ↦ net.f l t (e 0))) ∧
        (∀ l < L, IsReluMLPTwo (fun s (e : Fin 1 → ℝ) ↦ net.g l s (e 0))) ∧
        IsReluMLPTwo net.r) := by
  unfold IsMLP; rfl

end BipartiteSubgraphGNN

/-- Message-passing GNN for bipartite MILP graphs (`def:mpnn`, `main.tex:271-290`). -/
structure BipartiteMPNN (L : ℕ) (dV dW mV mW : ℕ → ℕ) (dOut : ℕ) where
  /-- Constraint initializer `p^0(F_i)`. -/
  p0 : (Fin 1 → ℝ) → (Fin (dV 0) → ℝ)
  /-- Variable initializer `q^0(F_j)`. -/
  q0 : (Fin 6 → ℝ) → (Fin (dW 0) → ℝ)
  /-- Constraint update `p^l`. -/
  p : (l : ℕ) → (Fin (dV l) → ℝ) → (Fin (mV l) → ℝ) → (Fin (dV (l + 1)) → ℝ)
  /-- Variable update `q^l`. -/
  q : (l : ℕ) → (Fin (dW l) → ℝ) → (Fin (mW l) → ℝ) → (Fin (dW (l + 1)) → ℝ)
  /-- Variable-to-constraint edge message `f^l`. -/
  f : (l : ℕ) → (Fin (dW l) → ℝ) → ℝ → (Fin (mV l) → ℝ)
  /-- Constraint-to-variable edge message `g^l`. -/
  g : (l : ℕ) → (Fin (dV l) → ℝ) → ℝ → (Fin (mW l) → ℝ)
  /-- Final node-level readout `r(∑_i s^L_i, ∑_{j'} t^L_{j'}, t^L_j)`. -/
  r : (Fin (dV L) → ℝ) → (Fin (dW L) → ℝ) → (Fin (dW L) → ℝ) → (Fin dOut → ℝ)

namespace BipartiteMPNN

/-- Recursive layer embeddings `(s^l, t^l)` of a `BipartiteMPNN`. -/
noncomputable def layerStates {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteMPNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) :
    (l : ℕ) → (Fin m → (Fin (dV l) → ℝ)) × (Fin n → (Fin (dW l) → ℝ))
  | 0 => (fun i ↦ net.p0 (consFeatureVec P i), fun j ↦ net.q0 (varFeatureVec P j))
  | l + 1 =>
    let prev := net.layerStates P l
    (fun i ↦ net.p l (prev.1 i) (∑ j ∈ P.varNeighbors i, net.f l (prev.2 j) (P.A i j)),
     fun j ↦ net.q l (prev.2 j) (∑ i ∈ P.consNeighbors j, net.g l (prev.1 i) (P.A i j)))

@[simp, grind =]
lemma layerStates_zero {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteMPNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) :
    net.layerStates P 0 =
      (fun i ↦ net.p0 (consFeatureVec P i), fun j ↦ net.q0 (varFeatureVec P j)) := by
  rw [layerStates.eq_1]

@[simp, grind =]
lemma layerStates_succ {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteMPNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) (l : ℕ) :
    net.layerStates P (l + 1) =
      let prev := net.layerStates P l
      (fun i ↦ net.p l (prev.1 i) (∑ j ∈ P.varNeighbors i, net.f l (prev.2 j) (P.A i j)),
       fun j ↦ net.q l (prev.2 j) (∑ i ∈ P.consNeighbors j, net.g l (prev.1 i) (P.A i j))) := by
  rw [layerStates.eq_2]

/-- Final output vector `y_j` of a `BipartiteMPNN` on MILP `P` at variable `j`. -/
noncomputable def eval {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteMPNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) (j : Fin n) : Fin dOut → ℝ :=
  let final := net.layerStates P L
  net.r (∑ i : Fin m, final.1 i) (∑ j' : Fin n, final.2 j') (final.2 j)

lemma eval_def {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteMPNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) (j : Fin n) :
    net.eval P j =
      let final := net.layerStates P L
      net.r (∑ i : Fin m, final.1 i) (∑ j' : Fin n, final.2 j') (final.2 j) := by
  unfold eval; rfl

/-- Predicate asserting that every component function of `net` is modeled by a ReLU MLP. -/
def IsMLP {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteMPNN L dV dW mV mW dOut) : Prop :=
  IsReluMLP net.p0 ∧
    IsReluMLP net.q0 ∧
    (∀ l < L, IsReluMLPTwo (net.p l)) ∧
    (∀ l < L, IsReluMLPTwo (net.q l)) ∧
    (∀ l < L, IsReluMLPTwo (fun t (e : Fin 1 → ℝ) ↦ net.f l t (e 0))) ∧
    (∀ l < L, IsReluMLPTwo (fun s (e : Fin 1 → ℝ) ↦ net.g l s (e 0))) ∧
    IsReluMLPThree net.r

lemma isMLP_def {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteMPNN L dV dW mV mW dOut) :
    net.IsMLP =
      (IsReluMLP net.p0 ∧
        IsReluMLP net.q0 ∧
        (∀ l < L, IsReluMLPTwo (net.p l)) ∧
        (∀ l < L, IsReluMLPTwo (net.q l)) ∧
        (∀ l < L, IsReluMLPTwo (fun t (e : Fin 1 → ℝ) ↦ net.f l t (e 0))) ∧
        (∀ l < L, IsReluMLPTwo (fun s (e : Fin 1 → ℝ) ↦ net.g l s (e 0))) ∧
        IsReluMLPThree net.r) := by
  unfold IsMLP; rfl

end BipartiteMPNN

/-- Second-order folklore GNN for bipartite MILP graphs (`def:fwl2`, `main.tex:292-311`). -/
structure BipartiteTwoFGNN (L : ℕ) (dV dW mV mW : ℕ → ℕ) (dOut : ℕ) where
  /-- Pair initializer `p^0(F_i, F_{j'}, A_{ij'})`. -/
  p0 : (Fin 1 → ℝ) → (Fin 6 → ℝ) → ℝ → (Fin (dV 0) → ℝ)
  /-- Pair initializer `q^0(F_j, F_{j'}, 1_{j=j'})`. -/
  q0 : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 1 → ℝ) → (Fin (dW 0) → ℝ)
  /-- Constraint-variable pair update `p^l`. -/
  p : (l : ℕ) → (Fin (dV l) → ℝ) → (Fin (mV l) → ℝ) → (Fin (dV (l + 1)) → ℝ)
  /-- Variable-variable pair update `q^l`. -/
  q : (l : ℕ) → (Fin (dW l) → ℝ) → (Fin (mW l) → ℝ) → (Fin (dW (l + 1)) → ℝ)
  /-- Folklore aggregation message `f^l(t^{l-1}_{jj'}, s^{l-1}_{ij})`. -/
  f : (l : ℕ) → (Fin (dW l) → ℝ) → (Fin (dV l) → ℝ) → (Fin (mV l) → ℝ)
  /-- Folklore aggregation message `g^l(s^{l-1}_{ij'}, s^{l-1}_{ij})`. -/
  g : (l : ℕ) → (Fin (dV l) → ℝ) → (Fin (dV l) → ℝ) → (Fin (mW l) → ℝ)
  /-- Final variable readout `r(∑_i s^L_{ij'}, ∑_j t^L_{jj'})`. -/
  r : (Fin (dV L) → ℝ) → (Fin (dW L) → ℝ) → (Fin dOut → ℝ)

namespace BipartiteTwoFGNN

/-- Recursive pair embeddings `(s^l_{i, j'}, t^l_{j, j'})` of a `BipartiteTwoFGNN`. -/
noncomputable def layerStates {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteTwoFGNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) :
    (l : ℕ) → (Fin m → Fin n → (Fin (dV l) → ℝ)) × (Fin n → Fin n → (Fin (dW l) → ℝ))
  | 0 =>
    (fun i j' ↦ net.p0 (consFeatureVec P i) (varFeatureVec P j') (P.A i j'),
     fun j j' ↦ net.q0 (varFeatureVec P j) (varFeatureVec P j')
       (boolToVec (decide (j = j'))))
  | l + 1 =>
    let prev := net.layerStates P l
    (fun i j' ↦ net.p l (prev.1 i j') (∑ j : Fin n, net.f l (prev.2 j j') (prev.1 i j)),
     fun j j' ↦ net.q l (prev.2 j j') (∑ i : Fin m, net.g l (prev.1 i j') (prev.1 i j)))

@[simp, grind =]
lemma layerStates_zero {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteTwoFGNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) :
    net.layerStates P 0 =
      (fun i j' ↦ net.p0 (consFeatureVec P i) (varFeatureVec P j') (P.A i j'),
       fun j j' ↦ net.q0 (varFeatureVec P j) (varFeatureVec P j')
         (boolToVec (decide (j = j')))) := by
  rw [layerStates.eq_1]

@[simp, grind =]
lemma layerStates_succ {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteTwoFGNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) (l : ℕ) :
    net.layerStates P (l + 1) =
      let prev := net.layerStates P l
      (fun i j' ↦ net.p l (prev.1 i j') (∑ j : Fin n, net.f l (prev.2 j j') (prev.1 i j)),
       fun j j' ↦ net.q l (prev.2 j j') (∑ i : Fin m, net.g l (prev.1 i j') (prev.1 i j))) := by
  rw [layerStates.eq_2]

/-- Final output vector `y_{j'}` of a `BipartiteTwoFGNN` on MILP `P` at variable `j'`. -/
noncomputable def eval {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteTwoFGNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) : Fin dOut → ℝ :=
  let final := net.layerStates P L
  net.r (∑ i : Fin m, final.1 i jAnchor) (∑ j : Fin n, final.2 j jAnchor)

lemma eval_def {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteTwoFGNN L dV dW mV mW dOut)
    {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) :
    net.eval P jAnchor =
      let final := net.layerStates P L
      net.r (∑ i : Fin m, final.1 i jAnchor) (∑ j : Fin n, final.2 j jAnchor) := by
  unfold eval; rfl

/-- Predicate asserting that every component function of `net` is modeled by a ReLU MLP. -/
def IsMLP {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteTwoFGNN L dV dW mV mW dOut) : Prop :=
  IsReluMLPThree (fun a b (e : Fin 1 → ℝ) ↦ net.p0 a b (e 0)) ∧
    IsReluMLPThree net.q0 ∧
    (∀ l < L, IsReluMLPTwo (net.p l)) ∧
    (∀ l < L, IsReluMLPTwo (net.q l)) ∧
    (∀ l < L, IsReluMLPTwo (net.f l)) ∧
    (∀ l < L, IsReluMLPTwo (net.g l)) ∧
    IsReluMLPTwo net.r

lemma isMLP_def {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteTwoFGNN L dV dW mV mW dOut) :
    net.IsMLP =
      (IsReluMLPThree (fun a b (e : Fin 1 → ℝ) ↦ net.p0 a b (e 0)) ∧
        IsReluMLPThree net.q0 ∧
        (∀ l < L, IsReluMLPTwo (net.p l)) ∧
        (∀ l < L, IsReluMLPTwo (net.q l)) ∧
        (∀ l < L, IsReluMLPTwo (net.f l)) ∧
        (∀ l < L, IsReluMLPTwo (net.g l)) ∧
        IsReluMLPTwo net.r) := by
  unfold IsMLP; rfl

end BipartiteTwoFGNN

/-- Modified Subgraph GNN (`lemma:bridging`, `main.tex:331-333`) using an MPNN's output
`ỹ_{j'}` in place of `F_{j'}` inside `q^0`. -/
structure ModifiedSubgraphGNN (L₁ L₂ : ℕ)
    (dV₁ dW₁ mV₁ mW₁ : ℕ → ℕ) (dMid : ℕ)
    (dV₂ dW₂ mV₂ mW₂ : ℕ → ℕ) (dOut : ℕ) where
  /-- Preprocessing MPNN `F̃` with `L₁` update layers. -/
  mp : BipartiteMPNN L₁ dV₁ dW₁ mV₁ mW₁ dMid
  /-- Constraint initializer `p^0(F_i, F_{j'})`. -/
  p0 : (Fin 1 → ℝ) → (Fin 6 → ℝ) → (Fin (dV₂ 0) → ℝ)
  /-- Variable initializer `q^0(F_j, ỹ_{j'}, 1_{j=j'})`. -/
  q0 : (Fin 6 → ℝ) → (Fin dMid → ℝ) → (Fin 1 → ℝ) → (Fin (dW₂ 0) → ℝ)
  /-- Constraint update `p^l`. -/
  p : (l : ℕ) → (Fin (dV₂ l) → ℝ) → (Fin (mV₂ l) → ℝ) → (Fin (dV₂ (l + 1)) → ℝ)
  /-- Variable update `q^l`. -/
  q : (l : ℕ) → (Fin (dW₂ l) → ℝ) → (Fin (mW₂ l) → ℝ) → (Fin (dW₂ (l + 1)) → ℝ)
  /-- Variable-to-constraint edge message `f^l`. -/
  f : (l : ℕ) → (Fin (dW₂ l) → ℝ) → ℝ → (Fin (mV₂ l) → ℝ)
  /-- Constraint-to-variable edge message `g^l`. -/
  g : (l : ℕ) → (Fin (dV₂ l) → ℝ) → ℝ → (Fin (mW₂ l) → ℝ)
  /-- Final anchor-level readout `r(∑_i s^{L₂}_{ij'}, ∑_j t^{L₂}_{jj'})`. -/
  r : (Fin (dV₂ L₂) → ℝ) → (Fin (dW₂ L₂) → ℝ) → (Fin dOut → ℝ)

namespace ModifiedSubgraphGNN

/-- Recursive layer embeddings `(s^l_{·, j'}, t^l_{·, j'})` of a `ModifiedSubgraphGNN`. -/
noncomputable def layerStates {L₁ L₂ : ℕ} {dV₁ dW₁ mV₁ mW₁ : ℕ → ℕ} {dMid : ℕ}
    {dV₂ dW₂ mV₂ mW₂ : ℕ → ℕ} {dOut : ℕ}
    (net : ModifiedSubgraphGNN L₁ L₂ dV₁ dW₁ mV₁ mW₁ dMid dV₂ dW₂ mV₂ mW₂ dOut)
    {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) :
    (l : ℕ) → (Fin m → (Fin (dV₂ l) → ℝ)) × (Fin n → (Fin (dW₂ l) → ℝ))
  | 0 =>
    (fun i ↦ net.p0 (consFeatureVec P i) (varFeatureVec P jAnchor),
     fun j ↦ net.q0 (varFeatureVec P j) (net.mp.eval P jAnchor)
       (boolToVec (decide (j = jAnchor))))
  | l + 1 =>
    let prev := net.layerStates P jAnchor l
    (fun i ↦ net.p l (prev.1 i) (∑ j ∈ P.varNeighbors i, net.f l (prev.2 j) (P.A i j)),
     fun j ↦ net.q l (prev.2 j) (∑ i ∈ P.consNeighbors j, net.g l (prev.1 i) (P.A i j)))

@[simp, grind =]
lemma layerStates_zero {L₁ L₂ : ℕ} {dV₁ dW₁ mV₁ mW₁ : ℕ → ℕ} {dMid : ℕ}
    {dV₂ dW₂ mV₂ mW₂ : ℕ → ℕ} {dOut : ℕ}
    (net : ModifiedSubgraphGNN L₁ L₂ dV₁ dW₁ mV₁ mW₁ dMid dV₂ dW₂ mV₂ mW₂ dOut)
    {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) :
    net.layerStates P jAnchor 0 =
      (fun i ↦ net.p0 (consFeatureVec P i) (varFeatureVec P jAnchor),
       fun j ↦ net.q0 (varFeatureVec P j) (net.mp.eval P jAnchor)
         (boolToVec (decide (j = jAnchor)))) := by
  rw [layerStates.eq_1]

@[simp, grind =]
lemma layerStates_succ {L₁ L₂ : ℕ} {dV₁ dW₁ mV₁ mW₁ : ℕ → ℕ} {dMid : ℕ}
    {dV₂ dW₂ mV₂ mW₂ : ℕ → ℕ} {dOut : ℕ}
    (net : ModifiedSubgraphGNN L₁ L₂ dV₁ dW₁ mV₁ mW₁ dMid dV₂ dW₂ mV₂ mW₂ dOut)
    {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) (l : ℕ) :
    net.layerStates P jAnchor (l + 1) =
      let prev := net.layerStates P jAnchor l
      (fun i ↦ net.p l (prev.1 i) (∑ j ∈ P.varNeighbors i, net.f l (prev.2 j) (P.A i j)),
       fun j ↦ net.q l (prev.2 j) (∑ i ∈ P.consNeighbors j, net.g l (prev.1 i) (P.A i j))) := by
  rw [layerStates.eq_2]

/-- Final output vector `y'_{j'}` of a `ModifiedSubgraphGNN` on MILP `P` at variable `j'`. -/
noncomputable def eval {L₁ L₂ : ℕ} {dV₁ dW₁ mV₁ mW₁ : ℕ → ℕ} {dMid : ℕ}
    {dV₂ dW₂ mV₂ mW₂ : ℕ → ℕ} {dOut : ℕ}
    (net : ModifiedSubgraphGNN L₁ L₂ dV₁ dW₁ mV₁ mW₁ dMid dV₂ dW₂ mV₂ mW₂ dOut)
    {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) : Fin dOut → ℝ :=
  let final := net.layerStates P jAnchor L₂
  net.r (∑ i : Fin m, final.1 i) (∑ j : Fin n, final.2 j)

lemma eval_def {L₁ L₂ : ℕ} {dV₁ dW₁ mV₁ mW₁ : ℕ → ℕ} {dMid : ℕ}
    {dV₂ dW₂ mV₂ mW₂ : ℕ → ℕ} {dOut : ℕ}
    (net : ModifiedSubgraphGNN L₁ L₂ dV₁ dW₁ mV₁ mW₁ dMid dV₂ dW₂ mV₂ mW₂ dOut)
    {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) :
    net.eval P jAnchor =
      let final := net.layerStates P jAnchor L₂
      net.r (∑ i : Fin m, final.1 i) (∑ j : Fin n, final.2 j) := by
  unfold eval; rfl

/-- Predicate asserting that `net.mp` and every component of `net` are modeled by ReLU MLPs. -/
def IsMLP {L₁ L₂ : ℕ} {dV₁ dW₁ mV₁ mW₁ : ℕ → ℕ} {dMid : ℕ}
    {dV₂ dW₂ mV₂ mW₂ : ℕ → ℕ} {dOut : ℕ}
    (net : ModifiedSubgraphGNN L₁ L₂ dV₁ dW₁ mV₁ mW₁ dMid dV₂ dW₂ mV₂ mW₂ dOut) : Prop :=
  net.mp.IsMLP ∧
    IsReluMLPTwo net.p0 ∧
    IsReluMLPThree net.q0 ∧
    (∀ l < L₂, IsReluMLPTwo (net.p l)) ∧
    (∀ l < L₂, IsReluMLPTwo (net.q l)) ∧
    (∀ l < L₂, IsReluMLPTwo (fun t (e : Fin 1 → ℝ) ↦ net.f l t (e 0))) ∧
    (∀ l < L₂, IsReluMLPTwo (fun s (e : Fin 1 → ℝ) ↦ net.g l s (e 0))) ∧
    IsReluMLPTwo net.r

lemma isMLP_def {L₁ L₂ : ℕ} {dV₁ dW₁ mV₁ mW₁ : ℕ → ℕ} {dMid : ℕ}
    {dV₂ dW₂ mV₂ mW₂ : ℕ → ℕ} {dOut : ℕ}
    (net : ModifiedSubgraphGNN L₁ L₂ dV₁ dW₁ mV₁ mW₁ dMid dV₂ dW₂ mV₂ mW₂ dOut) :
    net.IsMLP =
      (net.mp.IsMLP ∧
        IsReluMLPTwo net.p0 ∧
        IsReluMLPThree net.q0 ∧
        (∀ l < L₂, IsReluMLPTwo (net.p l)) ∧
        (∀ l < L₂, IsReluMLPTwo (net.q l)) ∧
        (∀ l < L₂, IsReluMLPTwo (fun t (e : Fin 1 → ℝ) ↦ net.f l t (e 0))) ∧
        (∀ l < L₂, IsReluMLPTwo (fun s (e : Fin 1 → ℝ) ↦ net.g l s (e 0))) ∧
        IsReluMLPTwo net.r) := by
  unfold IsMLP; rfl

end ModifiedSubgraphGNN

end Papers.arxiv_2512_09355
