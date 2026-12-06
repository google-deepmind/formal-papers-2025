module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Nived Rajaraman, Xiuying
   Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan
   Makkuva, "From Markov to Laplace: How Mamba In-Context Learns Markov Chains",
   arXiv:2502.10178 (v2), https://arxiv.org/abs/2502.10178v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10178.MarkovDefs
public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases

/-!
# Mamba and MambaZero Architecture Definitions

Formalizes the binary full `Mamba` language model and the simplified `MambaZero` selective
state-space sequence model from *From Markov to Laplace: How Mamba In-Context Learns Markov
Chains* (`arXiv:2502.10178v2`), together with the `sec:warmup` confusable sequences of length `6`
and a concrete non-degenerate instantiation of `MambaParams`.

## Main declarations

- Causal convolution: `causalConv` (using canonical `NeuralNetwork.relu`,
  `Real.log (1 + Real.exp _)`, and `InformationTheory.softmax`).
- Full Mamba language model: `MambaParams`, `mambaTokenEmb`, `mambaDelta`, `mambaDecay`,
  `mambaXTilde`, `mambaB`, `mambaC`, `mambaState`, `mambaBlockOutput`, `mambaLogit`,
  `mambaLMProb`, `nondegenerateMambaParams`, `nondegenerateMambaParams_emb_ne`,
  `nondegenerateMambaParams_prob_sum`.
- `MambaZero` model and confusable sequences: `MambaZeroParams`, `mambaZeroDelta`,
  `mambaZeroDecay`, `mambaZeroXTilde`, `mambaZeroB`, `mambaZeroC`, `mambaZeroState`,
  `mambaZeroOutput`, `mambaZeroLogit`, `mambaZeroProb`, `mambaZeroState_eq_of_prefix_eq`,
  `mambaZeroLogit_eq_of_prefix_eq`, `confusableSeq0`, `confusableSeq0_apply`,
  `confusableSeq1`, `confusableSeq1_apply`.

## Source correspondence

From `arXiv:2502.10178`:
- `background.tex`: full Mamba language model.
- `appendix.tex` (`app:full-llm`, `eq:embedding`--`eq:prediction`):
  explicit full Mamba LM pipeline including Hadamard-gated MLP.
- `theory.tex` (`sec:mambazero`, `eq:embedding-simple`--
  `eq:mamba-eqs-simple`): `MambaZero` architecture.
- `appendix.tex`: confusable binary sequences of length `6`.

## Formalization notes

None in this module; see `Papers/arxiv_2502_10178/README.md` (`## Formalization Notes`) for
notes on `theory.tex` and `appendix.tex`.
-/

public section

namespace Papers.arxiv_2502_10178

open PaperLib

/-! ### Causal 1D depthwise convolution -/

/-- Causal 1D depthwise convolution of window `w`, indexed by lag `ℓ : Fin w` where `ℓ = 0` is
the current position `t` and `ℓ = 1` is `t - 1`, zero-padded for `t < ℓ`
(`background.tex:74-76, 84`, `appendix.tex:127-135, 179-216`). -/
def causalConv {m w : ℕ} (K : Fin m → Fin w → ℝ) (u : ℕ → Fin m → ℝ) (t : ℕ) (i : Fin m) : ℝ :=
  ∑ ℓ : Fin w, if ℓ.1 ≤ t then K i ℓ * u (t - ℓ.1) i else 0

lemma causalConv_def {m w : ℕ} (K : Fin m → Fin w → ℝ) (u : ℕ → Fin m → ℝ)
    (t : ℕ) (i : Fin m) :
    causalConv K u t i =
      ∑ ℓ : Fin w, if ℓ.1 ≤ t then K i ℓ * u (t - ℓ.1) i else 0 := by rfl

/-! ### Full Mamba architecture -/

/-- Parameters of a single-layer Mamba language model (`eq:mamba_block`, `eq:mamba-params`,
`eq:embedding`--`eq:prediction`, `background.tex:55-103`). -/
structure MambaParams (d e N w : ℕ) where
  /-- Embedding vector for token `0` (`false`). -/
  emb0 : Fin d → ℝ
  /-- Embedding vector for token `1` (`true`). -/
  emb1 : Fin d → ℝ
  /-- Output projection `W_o` inside the Mamba block. -/
  wO : Matrix (Fin d) (Fin (e * d)) ℝ
  /-- Gating projection `W_z` inside the Mamba block. -/
  wZ : Matrix (Fin (e * d)) (Fin d) ℝ
  /-- Decay scale parameter `a ≥ 0`. -/
  aParam : ℝ
  /-- Input-dependent step-size projection `w_Δ`. -/
  wDelta : Fin d → ℝ
  /-- Step-size bias `δ`. -/
  delta : ℝ
  /-- Input projection `W_X` preceding `conv_X`. -/
  wX : Matrix (Fin (e * d)) (Fin d) ℝ
  /-- Input projection `W_B` preceding `conv_B`. -/
  wB : Matrix (Fin N) (Fin d) ℝ
  /-- Input projection `W_C` preceding `conv_C`. -/
  wC : Matrix (Fin N) (Fin d) ℝ
  /-- Depthwise convolution kernel `conv_X`. -/
  convX : Fin (e * d) → Fin w → ℝ
  /-- Depthwise convolution kernel `conv_B`. -/
  convB : Fin N → Fin w → ℝ
  /-- Depthwise convolution kernel `conv_C`. -/
  convC : Fin N → Fin w → ℝ
  /-- First MLP layer `W_1`. -/
  w1 : Matrix (Fin (4 * d)) (Fin d) ℝ
  /-- Second MLP layer `W_2`. -/
  w2 : Matrix (Fin d) (Fin (4 * d)) ℝ
  /-- Residual MLP projection `W_3` (`eq:mlp`). -/
  w3 : Matrix (Fin (4 * d)) (Fin d) ℝ
  /-- Final linear classification head `W_ℓ`. -/
  wL : Matrix (Fin 2) (Fin d) ℝ

/-- Token embedding `x_t` at 0-indexed position `s` (`eq:embedding`, `background.tex:98`). -/
def mambaTokenEmb {d : ℕ} (emb0 emb1 : Fin d → ℝ) (x : ℕ → Bool) (s : ℕ) : Fin d → ℝ :=
  if x s then emb1 else emb0

@[simp]
lemma mambaTokenEmb_false {d : ℕ} (emb0 emb1 : Fin d → ℝ) {x : ℕ → Bool} {s : ℕ}
    (hx : x s = false) : mambaTokenEmb emb0 emb1 x s = emb0 := by
  simp [mambaTokenEmb, hx]

@[simp]
lemma mambaTokenEmb_true {d : ℕ} (emb0 emb1 : Fin d → ℝ) {x : ℕ → Bool} {s : ℕ}
    (hx : x s = true) : mambaTokenEmb emb0 emb1 x s = emb1 := by
  simp [mambaTokenEmb, hx]

/-- Input-dependent step size `Δ` for full Mamba (`eq:mamba-params`). -/
noncomputable def mambaDelta {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    ℝ :=
  Real.log (1 + Real.exp (dotProduct θ.wDelta (mambaTokenEmb θ.emb0 θ.emb1 x s) + θ.delta))

lemma mambaDelta_def {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    mambaDelta θ x s =
      Real.log (1 + Real.exp (dotProduct θ.wDelta (mambaTokenEmb θ.emb0 θ.emb1 x s) + θ.delta)) :=
  by rfl

/-- State decay factor `a_t = exp(-a · Δ_t)` for full Mamba (`eq:mamba-params`). -/
noncomputable def mambaDecay {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    ℝ :=
  Real.exp (-θ.aParam * mambaDelta θ x s)

lemma mambaDecay_def {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    mambaDecay θ x s = Real.exp (-θ.aParam * mambaDelta θ x s) := by rfl

/-- Selective input `x̃_t` in full Mamba (`eq:mamba-params`, with ReLU). -/
noncomputable def mambaXTilde {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    Fin (e * d) → ℝ :=
  fun i ↦ mambaDelta θ x s *
    NeuralNetwork.relu
      (causalConv θ.convX (fun τ ↦ θ.wX.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s i)

lemma mambaXTilde_def {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    mambaXTilde θ x s = fun i ↦ mambaDelta θ x s *
      NeuralNetwork.relu
        (causalConv θ.convX (fun τ ↦ θ.wX.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s i) :=
  by rfl

/-- Selective vector `b_t` in full Mamba (`eq:mamba-params`, with ReLU). -/
def mambaB {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (s : ℕ) : Fin N → ℝ :=
  fun i ↦
    NeuralNetwork.relu
      (causalConv θ.convB (fun τ ↦ θ.wB.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s i)

lemma mambaB_def {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    mambaB θ x s = fun i ↦
      NeuralNetwork.relu
        (causalConv θ.convB (fun τ ↦ θ.wB.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s i) :=
  by rfl

/-- Selective vector `c_t` in full Mamba (`eq:mamba-params`, with ReLU). -/
def mambaC {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (s : ℕ) : Fin N → ℝ :=
  fun i ↦
    NeuralNetwork.relu
      (causalConv θ.convC (fun τ ↦ θ.wC.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s i)

lemma mambaC_def {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    mambaC θ x s = fun i ↦
      NeuralNetwork.relu
        (causalConv θ.convC (fun τ ↦ θ.wC.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s i) :=
  by rfl

/-- Recurrent hidden state `H_t` in full Mamba (`eq:mamba_block`, `H_0 = 0`). -/
noncomputable def mambaState {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) :
    ℕ → Matrix (Fin (e * d)) (Fin N) ℝ
  | 0 => 0
  | s + 1 =>
    mambaDecay θ x s • mambaState θ x s + Matrix.vecMulVec (mambaXTilde θ x s) (mambaB θ x s)

@[simp]
lemma mambaState_zero {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) :
    mambaState θ x 0 = 0 := by rfl

@[simp]
lemma mambaState_succ {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    mambaState θ x (s + 1) =
      mambaDecay θ x s • mambaState θ x s + Matrix.vecMulVec (mambaXTilde θ x s) (mambaB θ x s) :=
  by rfl

/-- Output `o_t` of the full Mamba block after `t` tokens (`1 ≤ t`, `eq:mamba_block`). -/
noncomputable def mambaBlockOutput {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool)
    (t : ℕ) : Fin d → ℝ :=
  match t with
  | 0 => 0
  | s + 1 =>
    let y := (mambaState θ x (s + 1)).mulVec (mambaC θ x s)
    let gate := fun i ↦ NeuralNetwork.relu ((θ.wZ.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x s)) i)
    let z := fun i ↦ y i * gate i
    θ.wO.mulVec z

@[simp]
lemma mambaBlockOutput_zero {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) :
    mambaBlockOutput θ x 0 = 0 := by rfl

lemma mambaBlockOutput_succ {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    mambaBlockOutput θ x (s + 1) =
      θ.wO.mulVec (fun i ↦
        (mambaState θ x (s + 1)).mulVec (mambaC θ x s) i *
          NeuralNetwork.relu ((θ.wZ.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x s)) i)) := by rfl

/-- Logits `W_ℓ v_t` of the full Mamba LM after `t` tokens (`eq:embedding`--`eq:logit`,
`appendix.tex:67-74`). -/
noncomputable def mambaLogit {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (t : ℕ) :
    Fin 2 → ℝ :=
  match t with
  | 0 => 0
  | s + 1 =>
    let u := mambaTokenEmb θ.emb0 θ.emb1 x s + mambaBlockOutput θ x (s + 1)
    let mlp := fun i ↦ NeuralNetwork.relu ((θ.w1.mulVec u) i) * (θ.w3.mulVec u) i
    let v := u + θ.w2.mulVec mlp
    θ.wL.mulVec v

@[simp]
lemma mambaLogit_zero {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) :
    mambaLogit θ x 0 = 0 := by rfl

lemma mambaLogit_succ {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    mambaLogit θ x (s + 1) =
      let u := mambaTokenEmb θ.emb0 θ.emb1 x s + mambaBlockOutput θ x (s + 1)
      θ.wL.mulVec
        (u + θ.w2.mulVec (fun i ↦ NeuralNetwork.relu ((θ.w1.mulVec u) i) * (θ.w3.mulVec u) i)) :=
  by rfl

/-- Softmax next-token prediction of full Mamba (`eq:prediction`, `background.tex:103`). -/
noncomputable def mambaLMProb {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (t : ℕ)
    (b : Bool) : ℝ :=
  InformationTheory.softmax (mambaLogit θ x t) (if b then 1 else 0)

lemma mambaLMProb_def {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (t : ℕ)
    (b : Bool) :
    mambaLMProb θ x t b = InformationTheory.softmax (mambaLogit θ x t) (if b then 1 else 0) :=
  by rfl

/-- Positivity of full-Mamba predicted probabilities. -/
lemma mambaLMProb_pos {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (t : ℕ)
    (b : Bool) : 0 < mambaLMProb θ x t b :=
  InformationTheory.softmax_pos _ _

/-- Normalization of full-Mamba predicted probabilities over `Bool`. -/
lemma mambaLMProb_sum {d e N w : ℕ} (θ : MambaParams d e N w) (x : ℕ → Bool) (t : ℕ) :
    mambaLMProb θ x t false + mambaLMProb θ x t true = 1 := by
  have h := InformationTheory.sum_softmax (mambaLogit θ x t)
  rw [Fin.sum_univ_two] at h
  simpa [mambaLMProb_def] using h

/-- Concrete non-degenerate `MambaParams 2 1 2 2` instance witnessing nontrivial embeddings,
projections, and convolutions. -/
noncomputable def nondegenerateMambaParams : MambaParams 2 1 2 2 where
  emb0 := ![1, 0]
  emb1 := ![0, 1]
  wO := 1
  wZ := 1
  aParam := 1
  wDelta := ![1, 1]
  delta := 0
  wX := 1
  wB := 1
  wC := 1
  convX := fun _ ℓ ↦ if ℓ = 0 then 1 else 1 / 2
  convB := fun _ _ ↦ 1
  convC := fun _ _ ↦ 1
  w1 := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  w2 := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  w3 := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  wL := 1

/-- The concrete `MambaParams` instantiation has distinct token embeddings. -/
lemma nondegenerateMambaParams_emb_ne :
    nondegenerateMambaParams.emb0 ≠ nondegenerateMambaParams.emb1 := by
  intro h
  have h0 := congrFun h 0
  dsimp [nondegenerateMambaParams] at h0
  norm_num at h0

/-- The concrete `MambaParams` instantiation produces valid normalized probabilities. -/
lemma nondegenerateMambaParams_prob_sum (x : ℕ → Bool) (t : ℕ) :
    mambaLMProb nondegenerateMambaParams x t false +
      mambaLMProb nondegenerateMambaParams x t true = 1 :=
  mambaLMProb_sum _ _ _

/-! ### `MambaZero` simplified architecture and confusable sequences -/

/-- Simplified `MambaZero` parameters (`theory.tex:13-33`), retaining embeddings, selective SSM
with linear convolutions (no ReLU), and linear readout head. -/
structure MambaZeroParams (d e N w : ℕ) where
  /-- Embedding vector for token `0` (`false`). -/
  emb0 : Fin d → ℝ
  /-- Embedding vector for token `1` (`true`). -/
  emb1 : Fin d → ℝ
  /-- Output projection `W_o`. -/
  wO : Matrix (Fin d) (Fin (e * d)) ℝ
  /-- Decay scale parameter `a ≥ 0`. -/
  aParam : ℝ
  /-- Input-dependent step-size projection `w_Δ`. -/
  wDelta : Fin d → ℝ
  /-- Step-size bias `δ`. -/
  delta : ℝ
  /-- Input projection `W_X` preceding `conv_X`. -/
  wX : Matrix (Fin (e * d)) (Fin d) ℝ
  /-- Input projection `W_B` preceding `conv_B`. -/
  wB : Matrix (Fin N) (Fin d) ℝ
  /-- Input projection `W_C` preceding `conv_C`. -/
  wC : Matrix (Fin N) (Fin d) ℝ
  /-- Depthwise convolution kernel `conv_X`. -/
  convX : Fin (e * d) → Fin w → ℝ
  /-- Depthwise convolution kernel `conv_B`. -/
  convB : Fin N → Fin w → ℝ
  /-- Depthwise convolution kernel `conv_C`. -/
  convC : Fin N → Fin w → ℝ
  /-- Final linear classification head `W_ℓ`. -/
  wL : Matrix (Fin 2) (Fin d) ℝ

/-- Input-dependent step size `Δ` in `MambaZero`. -/
noncomputable def mambaZeroDelta {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool)
    (s : ℕ) : ℝ :=
  Real.log (1 + Real.exp (dotProduct θ.wDelta (mambaTokenEmb θ.emb0 θ.emb1 x s) + θ.delta))

lemma mambaZeroDelta_def {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    mambaZeroDelta θ x s =
      Real.log (1 + Real.exp (dotProduct θ.wDelta (mambaTokenEmb θ.emb0 θ.emb1 x s) + θ.delta)) :=
  by rfl

/-- State decay factor `a_t = exp(-a · Δ_t)` in `MambaZero`. -/
noncomputable def mambaZeroDecay {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool)
    (s : ℕ) : ℝ :=
  Real.exp (-θ.aParam * mambaZeroDelta θ x s)

lemma mambaZeroDecay_def {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    mambaZeroDecay θ x s = Real.exp (-θ.aParam * mambaZeroDelta θ x s) := by rfl

/-- Selective input `x̃_t` in `MambaZero` (`conv_X` without ReLU, scaled by `Δ_t`). -/
noncomputable def mambaZeroXTilde {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool)
    (s : ℕ) : Fin (e * d) → ℝ :=
  fun i ↦ mambaZeroDelta θ x s *
    causalConv θ.convX (fun τ ↦ θ.wX.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s i

lemma mambaZeroXTilde_def {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool)
    (s : ℕ) :
    mambaZeroXTilde θ x s = fun i ↦ mambaZeroDelta θ x s *
      causalConv θ.convX (fun τ ↦ θ.wX.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s i := by rfl

/-- Selective vector `b_t` in `MambaZero` (`conv_B` without ReLU). -/
def mambaZeroB {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    Fin N → ℝ :=
  causalConv θ.convB (fun τ ↦ θ.wB.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s

lemma mambaZeroB_def {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    mambaZeroB θ x s =
      causalConv θ.convB (fun τ ↦ θ.wB.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s := by rfl

/-- Selective vector `c_t` in `MambaZero` (`conv_C` without ReLU). -/
def mambaZeroC {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    Fin N → ℝ :=
  causalConv θ.convC (fun τ ↦ θ.wC.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s

lemma mambaZeroC_def {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool) (s : ℕ) :
    mambaZeroC θ x s =
      causalConv θ.convC (fun τ ↦ θ.wC.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s := by rfl

/-- Hidden state `H_t` of `MambaZero` after `t` tokens (`H_0 = 0`, `eq:mamba-eqs-simple`). -/
noncomputable def mambaZeroState {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool) :
    ℕ → Matrix (Fin (e * d)) (Fin N) ℝ
  | 0 => 0
  | s + 1 =>
    mambaZeroDecay θ x s • mambaZeroState θ x s +
      Matrix.vecMulVec (mambaZeroXTilde θ x s) (mambaZeroB θ x s)

@[simp]
lemma mambaZeroState_zero {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool) :
    mambaZeroState θ x 0 = 0 := by rfl

@[simp]
lemma mambaZeroState_succ {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool)
    (s : ℕ) :
    mambaZeroState θ x (s + 1) =
      mambaZeroDecay θ x s • mambaZeroState θ x s +
        Matrix.vecMulVec (mambaZeroXTilde θ x s) (mambaZeroB θ x s) := by rfl

/-- Block output `o_t` of `MambaZero` after `t` tokens (`eq:mamba-eqs-simple`). -/
noncomputable def mambaZeroOutput {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool)
    (t : ℕ) : Fin d → ℝ :=
  match t with
  | 0 => 0
  | s + 1 => θ.wO.mulVec ((mambaZeroState θ x (s + 1)).mulVec (mambaZeroC θ x s))

@[simp]
lemma mambaZeroOutput_zero {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool) :
    mambaZeroOutput θ x 0 = 0 := by rfl

lemma mambaZeroOutput_succ {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool)
    (s : ℕ) :
    mambaZeroOutput θ x (s + 1) =
      θ.wO.mulVec ((mambaZeroState θ x (s + 1)).mulVec (mambaZeroC θ x s)) := by rfl

/-- Logits `W_ℓ (x_t + o_t)` of `MambaZero` after `t` tokens
(`eq:mamba-simple`--`eq:logit-simple`). -/
noncomputable def mambaZeroLogit {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool)
    (t : ℕ) : Fin 2 → ℝ :=
  match t with
  | 0 => 0
  | s + 1 => θ.wL.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x s + mambaZeroOutput θ x (s + 1))

@[simp]
lemma mambaZeroLogit_zero {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool) :
    mambaZeroLogit θ x 0 = 0 := by rfl

lemma mambaZeroLogit_succ {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool)
    (s : ℕ) :
    mambaZeroLogit θ x (s + 1) =
      θ.wL.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x s + mambaZeroOutput θ x (s + 1)) := by rfl

/-- `L_1`-normalized next-token prediction of `MambaZero` (`eq:prediction-simple`). -/
noncomputable def mambaZeroProb {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool)
    (t : ℕ) (b : Bool) : ℝ :=
  let v := mambaZeroLogit θ x t
  let idx : Fin 2 := if b then 1 else 0
  v idx / (|v 0| + |v 1|)

lemma mambaZeroProb_def {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool)
    (t : ℕ) (b : Bool) :
    mambaZeroProb θ x t b =
      mambaZeroLogit θ x t (if b then 1 else 0) /
        (|mambaZeroLogit θ x t 0| + |mambaZeroLogit θ x t 1|) := by rfl

/-- Positivity of `mambaZeroProb` when both logits are positive. -/
lemma mambaZeroProb_pos {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool) {t : ℕ}
    (hpos : ∀ i : Fin 2, 0 < mambaZeroLogit θ x t i) (b : Bool) :
    0 < mambaZeroProb θ x t b := by
  rw [mambaZeroProb_def]
  have h0 := hpos 0
  have h1 := hpos 1
  have hnum : 0 < mambaZeroLogit θ x t (if b then 1 else 0) := by cases b <;> assumption
  have hden : 0 < |mambaZeroLogit θ x t 0| + |mambaZeroLogit θ x t 1| := by positivity
  exact div_pos hnum hden

/-- Normalization of `mambaZeroProb` when both logits are positive. -/
lemma mambaZeroProb_sum {d e N w : ℕ} (θ : MambaZeroParams d e N w) (x : ℕ → Bool) {t : ℕ}
    (hpos : ∀ i : Fin 2, 0 < mambaZeroLogit θ x t i) :
    mambaZeroProb θ x t false + mambaZeroProb θ x t true = 1 := by
  rw [mambaZeroProb_def, mambaZeroProb_def]
  simp only [Bool.false_eq_true, ↓reduceIte, ← add_div, abs_of_pos (hpos 0), abs_of_pos (hpos 1)]
  exact div_self (ne_of_gt (add_pos (hpos 0) (hpos 1)))

/-- Causality of `MambaZero`: outputs at time `t` depend only on `x 0, ..., x (t - 1)`. -/
lemma mambaZeroState_eq_of_prefix_eq {d e N w : ℕ} (θ : MambaZeroParams d e N w)
    {x x' : ℕ → Bool} (t : ℕ) (h : ∀ i < t, x i = x' i) :
    mambaZeroState θ x t = mambaZeroState θ x' t := by
  induction t with
  | zero => rfl
  | succ s ih =>
    have hpre : ∀ i < s, x i = x' i := fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have hxs : x s = x' s := h s (Nat.lt_succ_self s)
    have hdec : mambaZeroDecay θ x s = mambaZeroDecay θ x' s := by
      simp [mambaZeroDecay_def, mambaZeroDelta_def, mambaTokenEmb, hxs]
    have hxtilde : mambaZeroXTilde θ x s = mambaZeroXTilde θ x' s := by
      ext i
      have hdel : mambaZeroDelta θ x s = mambaZeroDelta θ x' s := by
        simp [mambaZeroDelta_def, mambaTokenEmb, hxs]
      rw [mambaZeroXTilde_def, mambaZeroXTilde_def, hdel]
      dsimp only
      rw [causalConv_def, causalConv_def]
      congr 1
      refine Finset.sum_congr rfl fun (ℓ : Fin w) _ ↦ ?_
      split_ifs with hℓ
      · have hτ : x (s - ℓ.1) = x' (s - ℓ.1) := h (s - ℓ.1) (by omega)
        simp [mambaTokenEmb, hτ]
      · rfl
    have hB : mambaZeroB θ x s = mambaZeroB θ x' s := by
      ext i
      rw [mambaZeroB_def, mambaZeroB_def, causalConv_def, causalConv_def]
      refine Finset.sum_congr rfl fun (ℓ : Fin w) _ ↦ ?_
      split_ifs with hℓ
      · have hτ : x (s - ℓ.1) = x' (s - ℓ.1) := h (s - ℓ.1) (by omega)
        simp [mambaTokenEmb, hτ]
      · rfl
    rw [mambaZeroState_succ, mambaZeroState_succ, ih hpre, hdec, hxtilde, hB]

lemma mambaZeroLogit_eq_of_prefix_eq {d e N w : ℕ} (θ : MambaZeroParams d e N w)
    {x x' : ℕ → Bool} {t : ℕ} (h : ∀ i < t, x i = x' i) :
    mambaZeroLogit θ x t = mambaZeroLogit θ x' t := by
  cases t with
  | zero => rfl
  | succ s =>
    rw [mambaZeroLogit_succ, mambaZeroLogit_succ, mambaZeroOutput_succ, mambaZeroOutput_succ]
    have hxs : x s = x' s := h s (Nat.lt_succ_self s)
    have hC : mambaZeroC θ x s = mambaZeroC θ x' s := by
      ext i
      rw [mambaZeroC_def, mambaZeroC_def, causalConv_def, causalConv_def]
      refine Finset.sum_congr rfl fun (ℓ : Fin w) _ ↦ ?_
      split_ifs with hℓ
      · have hτ : x (s - ℓ.1) = x' (s - ℓ.1) := h (s - ℓ.1) (by omega)
        simp [mambaTokenEmb, hτ]
      · rfl
    have hemb : mambaTokenEmb θ.emb0 θ.emb1 x s = mambaTokenEmb θ.emb0 θ.emb1 x' s := by
      simp [mambaTokenEmb, hxs]
    rw [mambaZeroState_eq_of_prefix_eq θ (s + 1) h, hC, hemb]

/-- First confusable binary sequence `(0, 1, 0, 1, 0, 1)` from `sec:warmup` (`appendix.tex:97`). -/
def confusableSeq0 : Fin 6 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => true
  | ⟨4, _⟩ => false
  | ⟨5, _⟩ => true

@[simp]
lemma confusableSeq0_apply (i : Fin 6) :
    confusableSeq0 i = (i.1 == 1 || i.1 == 3 || i.1 == 5) := by
  fin_cases i <;> rfl

/-- Second confusable binary sequence `(0, 0, 0, 1, 1, 1)` from `sec:warmup` (`appendix.tex:97`). -/
def confusableSeq1 : Fin 6 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => true
  | ⟨4, _⟩ => true
  | ⟨5, _⟩ => true

@[simp]
lemma confusableSeq1_apply (i : Fin 6) : confusableSeq1 i = decide (3 ≤ i.1) := by
  fin_cases i <;> rfl

end Papers.arxiv_2502_10178
