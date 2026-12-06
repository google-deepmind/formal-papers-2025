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

public import Papers.arxiv_2502_10178.LaplacianOptimality
public import Papers.arxiv_2502_10178.MambaOrderOne
public import Papers.arxiv_2502_10178.MambaOrderOneGeneral
public import Papers.arxiv_2502_10178.VocabLaplacianOptimality

/-!
# Full Mamba Causality, Markov Transition Bridge, and Cross-Entropy Loss Bounds

Bridges the full Mamba and `MambaZero` sequence models with the Bayesian cross-entropy loss
and KL excess-risk framework under standard Lean axioms (`arXiv:2502.10178v2`).

## Main declarations

- Full Mamba causality: `mambaState_eq_of_prefix_eq`, `mambaBlockOutput_eq_of_prefix_eq`,
  `mambaLogit_eq_of_prefix_eq`, `mambaLMProb_eq_of_prefix_eq`.
- Full Mamba `w = 1` confusable-sequence impossibility: `mamba_w1_confusable_eq`,
  `mamba_w1_confusable_prob_ne_laplacian`.
- Order-`k` Markov next-token transition factorization: `markovSeqWeight_snoc`,
  `markovSeqPMF_snoc_eq`.
- Direct `laplacianProb` minimizer uniqueness for arbitrary kernel-independent initial
  distributions: `add_beta_minimizes_cross_entropy_laplacian`.
- Finite-prefix sequence extension and model cross-entropy losses: `extendPrefix`,
  `extendPrefix_lt`, `extendPrefix_eq_self`, `mambaCrossEntropyLoss`,
  `mambaCrossEntropyLoss_eq_integral_orderKChainLaw`, `mambaZeroCrossEntropyLoss`,
  `mambaZeroCrossEntropyLoss_eq_integral_orderKChainLaw`,
  `mambaZeroCrossEntropyLoss_eq_integral_orderKChainLaw_of_logit_pos`,
  `mambaCrossEntropyLoss_ge_optimal`, `mambaZero_order1_excess_cross_entropy_le`,
  `mambaZero_order1_excess_cross_entropy_uniform_le`, `mambaZeroVocab_order1_exact_cross_entropy`,
  `mambaZero_order1_exact_cross_entropy`, `mambaZero_order1_exact_cross_entropy_uniform`.

## Source correspondence

From `arXiv:2502.10178v2`:
- `background.tex` (Section 2.1 at `10-13`, Section 2.2 at `44-86`, Eq. (3) at `109`):
  order-`k` Markov transition probability, full Mamba causal architecture, and Bayesian next-token
  cross-entropy loss (including its path-law integral form).
- `theory.tex` (Theorem 1 at `40-46`, Section 4.2 Remark at `47`, Section 4.2.1 at `49-78`):
  exact order-`1` add-`β` Laplacian representation, zero excess cross-entropy loss as expected KL
  divergence, `w = 1` confusable-sequence impossibility, and binary dimension reduction
  (`d = S = 2`).
- `appendix.tex` (Appendix A at `16-61`, Appendix C.1 at `80-116`, Theorem 4 at `158-164`):
  minimizer uniqueness in terms of add-`β` Laplacian smoothing for general kernel-independent
  initial distributions, `w = 1` confusable-sequence impossibility for full Mamba, and binary
  `d = N = 2` approximate order-`1` cross-entropy bounds.

## Formalization notes

None in this module; see `Papers/arxiv_2502_10178/README.md` (`## Formalization Notes`) for
notes on `theory.tex` and `appendix.tex`.
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory

/-! ### Full Mamba causality -/

private lemma causalConv_eq_of_prefix_eq {m w : ℕ} (K : Fin m → Fin w → ℝ)
    (u u' : ℕ → Fin m → ℝ) (s : ℕ) (h : ∀ τ ≤ s, u τ = u' τ) :
    causalConv K u s = causalConv K u' s := by
  ext i
  rw [causalConv_def, causalConv_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs with hℓ
  · rw [h (s - ℓ.1) (Nat.sub_le s ℓ.1)]
  · rfl

private lemma mambaTokenEmb_eq_of_eq {d : ℕ} (emb0 emb1 : Fin d → ℝ)
    {x x' : ℕ → Bool} {s s' : ℕ} (h : x s = x' s') :
    mambaTokenEmb emb0 emb1 x s = mambaTokenEmb emb0 emb1 x' s' := by
  cases hx : x s <;> cases hx' : x' s'
  · rw [mambaTokenEmb_false _ _ hx, mambaTokenEmb_false _ _ hx']
  · simp [hx, hx'] at h
  · simp [hx, hx'] at h
  · rw [mambaTokenEmb_true _ _ hx, mambaTokenEmb_true _ _ hx']

private lemma mambaDelta_eq_of_eq {d e N w : ℕ} (θ : MambaParams d e N w)
    {x x' : ℕ → Bool} {s s' : ℕ} (h : x s = x' s') :
    mambaDelta θ x s = mambaDelta θ x' s' := by
  rw [mambaDelta_def, mambaDelta_def, mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 h]

private lemma mambaDecay_eq_of_eq {d e N w : ℕ} (θ : MambaParams d e N w)
    {x x' : ℕ → Bool} {s : ℕ} (h : x s = x' s) :
    mambaDecay θ x s = mambaDecay θ x' s := by
  rw [mambaDecay_def, mambaDecay_def, mambaDelta_eq_of_eq θ h]

private lemma mambaXTilde_eq_of_prefix_eq {d e N w : ℕ} (θ : MambaParams d e N w)
    {x x' : ℕ → Bool} (s : ℕ) (h : ∀ τ ≤ s, x τ = x' τ) :
    mambaXTilde θ x s = mambaXTilde θ x' s := by
  ext i
  rw [mambaXTilde_def, mambaXTilde_def, mambaDelta_eq_of_eq θ (h s le_rfl)]
  dsimp only
  have hconv :
      causalConv θ.convX (fun τ ↦ θ.wX.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s =
        causalConv θ.convX (fun τ ↦ θ.wX.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x' τ)) s :=
    causalConv_eq_of_prefix_eq θ.convX _ _ s fun τ hτ ↦ by
      rw [mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 (h τ hτ)]
  rw [hconv]

private lemma mambaB_eq_of_prefix_eq {d e N w : ℕ} (θ : MambaParams d e N w)
    {x x' : ℕ → Bool} (s : ℕ) (h : ∀ τ ≤ s, x τ = x' τ) :
    mambaB θ x s = mambaB θ x' s := by
  ext i
  rw [mambaB_def, mambaB_def]
  dsimp only
  have hconv :
      causalConv θ.convB (fun τ ↦ θ.wB.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s =
        causalConv θ.convB (fun τ ↦ θ.wB.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x' τ)) s :=
    causalConv_eq_of_prefix_eq θ.convB _ _ s fun τ hτ ↦ by
      rw [mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 (h τ hτ)]
  rw [hconv]

private lemma mambaC_eq_of_prefix_eq {d e N w : ℕ} (θ : MambaParams d e N w)
    {x x' : ℕ → Bool} (s : ℕ) (h : ∀ τ ≤ s, x τ = x' τ) :
    mambaC θ x s = mambaC θ x' s := by
  ext i
  rw [mambaC_def, mambaC_def]
  dsimp only
  have hconv :
      causalConv θ.convC (fun τ ↦ θ.wC.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x τ)) s =
        causalConv θ.convC (fun τ ↦ θ.wC.mulVec (mambaTokenEmb θ.emb0 θ.emb1 x' τ)) s :=
    causalConv_eq_of_prefix_eq θ.convC _ _ s fun τ hτ ↦ by
      rw [mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 (h τ hτ)]
  rw [hconv]

/-- Causality of the full Mamba hidden state: `mambaState θ x t` depends only on `x 0, ...,
x (t - 1)`. -/
theorem mambaState_eq_of_prefix_eq {d e N w : ℕ} (θ : MambaParams d e N w)
    {x x' : ℕ → Bool} (t : ℕ) (h : ∀ i < t, x i = x' i) :
    mambaState θ x t = mambaState θ x' t := by
  induction t with
  | zero => rw [mambaState_zero, mambaState_zero]
  | succ s ih =>
    have hpre : ∀ i < s, x i = x' i := fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have hle : ∀ τ ≤ s, x τ = x' τ := fun τ hτ ↦ h τ (Nat.lt_succ_of_le hτ)
    rw [mambaState_succ, mambaState_succ, ih hpre, mambaDecay_eq_of_eq θ (hle s le_rfl),
      mambaXTilde_eq_of_prefix_eq θ s hle, mambaB_eq_of_prefix_eq θ s hle]

/-- Causality of the full Mamba block output: `mambaBlockOutput θ x t` depends only on
`x 0, ..., x (t - 1)`. -/
theorem mambaBlockOutput_eq_of_prefix_eq {d e N w : ℕ} (θ : MambaParams d e N w)
    {x x' : ℕ → Bool} {t : ℕ} (h : ∀ i < t, x i = x' i) :
    mambaBlockOutput θ x t = mambaBlockOutput θ x' t := by
  cases t with
  | zero => rw [mambaBlockOutput_zero, mambaBlockOutput_zero]
  | succ s =>
    have hle : ∀ τ ≤ s, x τ = x' τ := fun τ hτ ↦ h τ (Nat.lt_succ_of_le hτ)
    rw [mambaBlockOutput_succ, mambaBlockOutput_succ, mambaState_eq_of_prefix_eq θ (s + 1) h,
      mambaC_eq_of_prefix_eq θ s hle, mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 (hle s le_rfl)]

/-- Causality of the full Mamba logits: `mambaLogit θ x t` depends only on `x 0, ...,
x (t - 1)`. -/
theorem mambaLogit_eq_of_prefix_eq {d e N w : ℕ} (θ : MambaParams d e N w)
    {x x' : ℕ → Bool} {t : ℕ} (h : ∀ i < t, x i = x' i) :
    mambaLogit θ x t = mambaLogit θ x' t := by
  cases t with
  | zero => rw [mambaLogit_zero, mambaLogit_zero]
  | succ s =>
    have hxs : x s = x' s := h s (Nat.lt_succ_self s)
    rw [mambaLogit_succ, mambaLogit_succ, mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 hxs,
      mambaBlockOutput_eq_of_prefix_eq θ h]

/-- Causality of the full Mamba next-token distribution: `mambaLMProb θ x t` depends only on
`x 0, ..., x (t - 1)`. -/
theorem mambaLMProb_eq_of_prefix_eq {d e N w : ℕ} (θ : MambaParams d e N w)
    {x x' : ℕ → Bool} {t : ℕ} (h : ∀ i < t, x i = x' i) :
    mambaLMProb θ x t = mambaLMProb θ x' t := by
  funext b
  rw [mambaLMProb_def, mambaLMProb_def, mambaLogit_eq_of_prefix_eq θ h]

/-! ### Order-`k` Markov next-token transition identity -/

private lemma snoc_val_lt {t : ℕ} (x : Fin t → Bool) (b : Bool) {i : ℕ} (hi : i < t) :
    Fin.snoc (α := fun _ ↦ Bool) x b ⟨i, Nat.lt_succ_of_lt hi⟩ = x ⟨i, hi⟩ :=
  Fin.snoc_castSucc (α := fun _ ↦ Bool) (p := x) (x := b) (i := ⟨i, hi⟩)

private lemma snoc_val_last {t : ℕ} (x : Fin t → Bool) (b : Bool) (h : t < t + 1) :
    Fin.snoc (α := fun _ ↦ Bool) x b ⟨t, h⟩ = b :=
  Fin.snoc_last (α := fun _ ↦ Bool) b x

/-- Single-step conditional factorization of `markovSeqWeight` under `Fin.snoc` when `k ≤ t`. -/
theorem markovSeqWeight_snoc {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (y : Fin t → Bool) (b : Bool) :
    markovSeqWeight k ν P (t + 1) (Fin.snoc y b) =
      markovSeqWeight k ν P t y * boolWeight (P (lastContext k t hkt y) 1) b := by
  have hkt1 : k ≤ t + 1 := Nat.le_succ_of_le hkt
  rw [markovSeqWeight_ge hkt1, markovSeqWeight_ge hkt, firstContext_snoc hkt y b]
  let e : Fin (t + 1 - k) ≃ Fin ((t - k) + 1) := finCongr (by omega)
  rw [← Equiv.prod_comp e.symm, Fin.prod_univ_castSucc]
  have hhead :
      (∏ i : Fin (t - k),
        boolWeight (P (contextAt k (t + 1) (Fin.snoc y b)
          (k + (e.symm i.castSucc).1) (by omega) (by omega)) 1)
          (Fin.snoc (α := fun _ ↦ Bool) y b ⟨k + (e.symm i.castSucc).1, by omega⟩)) =
      ∏ i : Fin (t - k),
        boolWeight (P (contextAt k t y (k + i.1) (by omega) (by omega)) 1)
          (y ⟨k + i.1, by omega⟩) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : (e.symm i.castSucc).1 = i.1 := by simp [e]
    have hlt : k + (e.symm i.castSucc).1 < t := by rw [hi]; omega
    have hctx : contextAt k (t + 1) (Fin.snoc y b)
        (k + (e.symm i.castSucc).1) (by omega) (by omega) =
        contextAt k t y (k + i.1) (by omega) (by omega) := by
      ext j
      rw [contextAt_apply, contextAt_apply, snoc_val_lt y b (by omega)]
      exact congrArg y (Fin.ext (by dsimp; omega))
    have hbit : Fin.snoc (α := fun _ ↦ Bool) y b ⟨k + (e.symm i.castSucc).1, by omega⟩ =
        y ⟨k + i.1, by omega⟩ := by
      rw [snoc_val_lt y b hlt]
      exact congrArg y (Fin.ext (by dsimp; omega))
    rw [hctx, hbit]
  have hlast :
      boolWeight (P (contextAt k (t + 1) (Fin.snoc y b)
        (k + (e.symm (Fin.last (t - k))).1) (by omega) (by omega)) 1)
        (Fin.snoc (α := fun _ ↦ Bool) y b
          ⟨k + (e.symm (Fin.last (t - k))).1, by omega⟩) =
      boolWeight (P (lastContext k t hkt y) 1) b := by
    have hil : (e.symm (Fin.last (t - k))).1 = t - k := by simp [e]
    have hctx : contextAt k (t + 1) (Fin.snoc y b)
        (k + (e.symm (Fin.last (t - k))).1) (by omega) (by omega) =
        lastContext k t hkt y := by
      ext j
      rw [contextAt_apply, lastContext_apply, snoc_val_lt y b (by omega)]
      exact congrArg y (Fin.ext (by dsimp; omega))
    have hbit : Fin.snoc (α := fun _ ↦ Bool) y b
        ⟨k + (e.symm (Fin.last (t - k))).1, by omega⟩ = b := by
      have hidx : (⟨k + (e.symm (Fin.last (t - k))).1, by omega⟩ : Fin (t + 1)) =
          ⟨t, Nat.lt_succ_self t⟩ := Fin.ext (by dsimp; rw [hil]; omega)
      rw [hidx]
      exact snoc_val_last y b (Nat.lt_succ_self t)
    rw [hctx, hbit]
  rw [hhead, hlast]
  ring

/-- Single-step conditional factorization of `markovSeqPMF` under `Fin.snoc` when `k ≤ t`. -/
theorem markovSeqPMF_snoc_eq {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (y : Fin t → Bool) (b : Bool) :
    markovSeqPMF k ν P (t + 1) (Fin.snoc y b) =
      markovSeqPMF k ν P t y * InformationTheory.bernoulliPMF (P (lastContext k t hkt y) 1) b := by
  rw [markovSeqPMF_apply, markovSeqPMF_apply, bernoulliPMF_apply_eq,
    markovSeqWeight_snoc hkt ν P y b, ENNReal.ofReal_mul (markovSeqWeight_nonneg k ν P t y)]

/-! ### Minimizer uniqueness directly in terms of `laplacianProb` -/

/-- Any interior `(0, 1)` predictor minimizing `bayesianCrossEntropyLoss` for a positive horizon
`T` agrees with `laplacianProb` on all steps `t + 1 ≥ k` whose initial `k`-context has positive
mass under `ν`. -/
theorem add_beta_minimizes_cross_entropy_laplacian (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ}
    (hβ : 0 < β) {T : ℕ} (hT : 0 < T) {f : ∀ t : ℕ, (Fin (t + 1) → Bool) → ℝ}
    (hf : ∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool, f t x ∈ Set.Ioo (0 : ℝ) 1)
    (hmin : bayesianCrossEntropyLoss k ν β T f =
      bayesianCrossEntropyLoss k ν β T (fun t x ↦ posteriorNextOneProb k ν β (t + 1) x)) :
    ∀ t ∈ Finset.range T, ∀ (ht : k ≤ t + 1) (x : Fin (t + 1) → Bool),
      0 < (ν (firstContext k (t + 1) ht x)).toReal →
        f t x = laplacianProb k (t + 1) ht β x true := by
  intro t htT ht x hν
  have hpost := ((add_beta_minimizes_cross_entropy k ν hβ T hf).2 hT).mp hmin t htT x
    (seqMarginalWeight_pos_of_le ht ν hβ x hν)
  exact hpost.trans (posteriorNextOneProb_eq_laplacianProb ht ν hβ x hν)

/-! ### Prefix extension, model cross-entropy losses, and order-1 excess risk -/

/-- Extend a finite binary prefix `x : Fin n → Bool` to an infinite binary sequence by padding with
`false`. -/
def extendPrefix {n : ℕ} (x : Fin n → Bool) : ℕ → Bool :=
  fun i ↦ if h : i < n then x ⟨i, h⟩ else false

lemma extendPrefix_def {n : ℕ} (x : Fin n → Bool) :
    extendPrefix x = fun i ↦ if h : i < n then x ⟨i, h⟩ else false := by rfl

/-- Evaluation of `extendPrefix x` on indices strictly below `n`. -/
@[simp]
lemma extendPrefix_lt {n : ℕ} (x : Fin n → Bool) {i : ℕ} (hi : i < n) :
    extendPrefix x i = x ⟨i, hi⟩ := by
  simp only [extendPrefix_def, hi, ↓reduceDIte]

/-- Restricting `extendPrefix x` back to `Fin n` recovers `x`. -/
lemma extendPrefix_eq_self (n : ℕ) (x : Fin n → Bool) :
    (fun i : Fin n ↦ extendPrefix x i.1) = x :=
  funext fun i ↦ extendPrefix_lt x i.2

/-- Horizon-`T` Bayesian next-token cross-entropy loss of a full Mamba model. -/
noncomputable def mambaCrossEntropyLoss {d e N w : ℕ} (θ : MambaParams d e N w) (k : ℕ)
    (ν : PMF (Fin k → Bool)) (β : ℝ) (T : ℕ) : ℝ :=
  bayesianCrossEntropyLoss k ν β T (fun t x ↦ mambaLMProb θ (extendPrefix x) (t + 1) true)

lemma mambaCrossEntropyLoss_def {d e N w : ℕ} (θ : MambaParams d e N w) (k : ℕ)
    (ν : PMF (Fin k → Bool)) (β : ℝ) (T : ℕ) :
    mambaCrossEntropyLoss θ k ν β T =
      bayesianCrossEntropyLoss k ν β T (fun t x ↦ mambaLMProb θ (extendPrefix x) (t + 1) true) :=
  by rfl

/-- Horizon-`T` Bayesian next-token cross-entropy loss of a `MambaZero` model. -/
noncomputable def mambaZeroCrossEntropyLoss {d e N w : ℕ} (θ : MambaZeroParams d e N w)
    (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (T : ℕ) : ℝ :=
  bayesianCrossEntropyLoss k ν β T (fun t x ↦ mambaZeroProb θ (extendPrefix x) (t + 1) true)

lemma mambaZeroCrossEntropyLoss_def {d e N w : ℕ} (θ : MambaZeroParams d e N w) (k : ℕ)
    (ν : PMF (Fin k → Bool)) (β : ℝ) (T : ℕ) :
    mambaZeroCrossEntropyLoss θ k ν β T =
      bayesianCrossEntropyLoss k ν β T (fun t x ↦ mambaZeroProb θ (extendPrefix x) (t + 1) true) :=
  by rfl

/-- Any full Mamba model has Bayesian cross-entropy loss at least that of the Bayes-optimal
posterior predictor. -/
theorem mambaCrossEntropyLoss_ge_optimal {d e N w : ℕ} (θ : MambaParams d e N w) (k : ℕ)
    (ν : PMF (Fin k → Bool)) {β : ℝ} (hβ : 0 < β) (T : ℕ) :
    bayesianCrossEntropyLoss k ν β T (fun t x ↦ posteriorNextOneProb k ν β (t + 1) x) ≤
      mambaCrossEntropyLoss θ k ν β T := by
  refine (add_beta_minimizes_cross_entropy k ν hβ T fun t _ x ↦ ?_).1
  refine ⟨mambaLMProb_pos θ (extendPrefix x) (t + 1) true, ?_⟩
  have hsum := mambaLMProb_sum θ (extendPrefix x) (t + 1)
  have hfalse := mambaLMProb_pos θ (extendPrefix x) (t + 1) false
  linarith

/-- For any `β > 0`, `ε > 0`, arbitrary order-`1` initial distribution `ν`, and horizon `T`,
there exists a `MambaZeroParams 2 1 2 2` model (Theorem 4 at `appendix.tex:158-164`)
with `0 ≤ θ.aParam` and `w_C = 1` whose excess Bayesian cross-entropy loss over the
Bayes-optimal predictor is in `[0, ε]`. -/
theorem mambaZero_order1_excess_cross_entropy_le (β : ℝ) (hβ : 0 < β) (ε : ℝ) (hε0 : 0 < ε)
    (ν : PMF (Fin 1 → Bool)) (T : ℕ) :
    ∃ θ : MambaZeroParams 2 1 2 2,
      0 ≤ θ.aParam ∧
      (∀ i ℓ : Fin 2, ℓ.1 = 1 → θ.convC i ℓ = 0) ∧
      0 ≤ mambaZeroCrossEntropyLoss θ 1 ν β T -
        bayesianCrossEntropyLoss 1 ν β T (fun t x ↦ posteriorNextOneProb 1 ν β (t + 1) x) ∧
      mambaZeroCrossEntropyLoss θ 1 ν β T -
        bayesianCrossEntropyLoss 1 ν β T (fun t x ↦ posteriorNextOneProb 1 ν β (t + 1) x) ≤ ε := by
  obtain ⟨θ, ha, hconvC, hkl⟩ := mambaZero_represents_order1_laplacian β hβ ε hε0
  refine ⟨θ, ha, hconvC, ?_⟩
  let f : ∀ t : ℕ, (Fin (t + 1) → Bool) → ℝ :=
    fun t x ↦ mambaZeroProb θ (extendPrefix x) (t + 1) true
  have hf : ∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool, f t x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro t _ x
    have hpos := (hkl (extendPrefix x) (t + 1) (Nat.succ_pos t)).1
    have hsum := mambaZeroProb_sum θ (extendPrefix x) hpos
    have hfalse := mambaZeroProb_pos θ (extendPrefix x) hpos false
    exact ⟨mambaZeroProb_pos θ (extendPrefix x) hpos true, by linarith⟩
  have hexcess := excess_cross_entropy_eq_expected_kl 1 ν hβ T hf
  rw [mambaZeroCrossEntropyLoss_def]
  change bayesianCrossEntropyLoss 1 ν β T f -
      bayesianCrossEntropyLoss 1 ν β T (fun t x ↦ posteriorNextOneProb 1 ν β (t + 1) x) =
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ x : Fin (t + 1) → Bool,
      seqMarginalWeight 1 ν β (t + 1) x *
        InformationTheory.binaryKLDiv (posteriorNextOneProb 1 ν β (t + 1) x) (f t x) at hexcess
  rw [hexcess]
  refine ⟨?_, ?_⟩
  · refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
      (Finset.sum_nonneg fun t ht ↦ Finset.sum_nonneg fun x _ ↦ ?_)
    exact mul_nonneg (seqMarginalWeight_nonneg 1 ν β (t + 1) x)
      (InformationTheory.binaryKLDiv_nonneg
        (posteriorNextOneProb_mem_Icc 1 ν hβ (t + 1) x) (hf t ht x))
  · have hterm : ∀ (t : ℕ) (x : Fin (t + 1) → Bool),
        seqMarginalWeight 1 ν β (t + 1) x *
          InformationTheory.binaryKLDiv (posteriorNextOneProb 1 ν β (t + 1) x) (f t x) ≤
        seqMarginalWeight 1 ν β (t + 1) x * ε := by
      intro t x
      have ht1 : 1 ≤ t + 1 := Nat.succ_pos t
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (ν (firstContext 1 (t + 1) ht1 x)).toReal)
        with hν0 | hνpos
      · have hw0 : seqMarginalWeight 1 ν β (t + 1) x = 0 := by
          rw [seqMarginalWeight_eq_prod_beta ht1 ν hβ x, ← hν0, zero_mul]
        rw [hw0, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (seqMarginalWeight_nonneg 1 ν β (t + 1) x)
        rw [posteriorNextOneProb_eq_laplacianProb ht1 ν hβ x hνpos]
        have hpos := (hkl (extendPrefix x) (t + 1) ht1).1
        have hq_false : mambaZeroProb θ (extendPrefix x) (t + 1) false =
            1 - mambaZeroProb θ (extendPrefix x) (t + 1) true := by
          linarith [mambaZeroProb_sum θ (extendPrefix x) hpos]
        rw [binaryKLDiv_eq_discreteKLDiv (laplacianProb_false_eq ht1 hβ x) hq_false]
        have hkl_x := (hkl (extendPrefix x) (t + 1) ht1).2
        rwa [extendPrefix_eq_self (t + 1) x] at hkl_x
    have hstep : ∀ t : ℕ,
        (∑ x : Fin (t + 1) → Bool,
          seqMarginalWeight 1 ν β (t + 1) x *
            InformationTheory.binaryKLDiv (posteriorNextOneProb 1 ν β (t + 1) x) (f t x)) ≤ ε := by
      intro t
      calc
        (∑ x : Fin (t + 1) → Bool,
          seqMarginalWeight 1 ν β (t + 1) x *
            InformationTheory.binaryKLDiv (posteriorNextOneProb 1 ν β (t + 1) x) (f t x))
          ≤ ∑ x : Fin (t + 1) → Bool, seqMarginalWeight 1 ν β (t + 1) x * ε :=
            Finset.sum_le_sum fun x _ ↦ hterm t x
        _ = (∑ x : Fin (t + 1) → Bool, seqMarginalWeight 1 ν β (t + 1) x) * ε :=
            (Finset.sum_mul _ _ _).symm
        _ = 1 * ε := by rw [sum_seqMarginalWeight 1 ν hβ (t + 1)]
        _ = ε := one_mul ε
    calc
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ x : Fin (t + 1) → Bool,
          seqMarginalWeight 1 ν β (t + 1) x *
            InformationTheory.binaryKLDiv (posteriorNextOneProb 1 ν β (t + 1) x) (f t x)
        ≤ (T : ℝ)⁻¹ * ∑ _t ∈ Finset.range T, ε :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hstep t)
            (inv_nonneg.mpr (Nat.cast_nonneg T))
      _ = (T : ℝ)⁻¹ * ((T : ℝ) * ε) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ε := by
          rcases Nat.eq_zero_or_pos T with rfl | hT
          · simp [hε0.le]
          · rw [inv_mul_cancel_left₀ (Nat.cast_pos.mpr hT).ne']

/-- Uniform initial distribution specialization of `mambaZero_order1_excess_cross_entropy_le`
comparing `mambaZeroCrossEntropyLoss` directly against `laplacianProb`. -/
theorem mambaZero_order1_excess_cross_entropy_uniform_le (β : ℝ) (hβ : 0 < β) (ε : ℝ)
    (hε0 : 0 < ε) (T : ℕ) :
    ∃ θ : MambaZeroParams 2 1 2 2,
      0 ≤ θ.aParam ∧
      (∀ i ℓ : Fin 2, ℓ.1 = 1 → θ.convC i ℓ = 0) ∧
      0 ≤ mambaZeroCrossEntropyLoss θ 1 (PMF.uniformFintype (Fin 1 → Bool)) β T -
        bayesianCrossEntropyLoss 1 (PMF.uniformFintype (Fin 1 → Bool)) β T
          (fun t x ↦ laplacianProb 1 (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) β x true) ∧
      mambaZeroCrossEntropyLoss θ 1 (PMF.uniformFintype (Fin 1 → Bool)) β T -
        bayesianCrossEntropyLoss 1 (PMF.uniformFintype (Fin 1 → Bool)) β T
          (fun t x ↦ laplacianProb 1 (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) β x true) ≤ ε := by
  have hmain := mambaZero_order1_excess_cross_entropy_le β hβ ε hε0
    (PMF.uniformFintype (Fin 1 → Bool)) T
  have hpost : ∀ t (x : Fin (t + 1) → Bool),
      posteriorNextOneProb 1 (PMF.uniformFintype (Fin 1 → Bool)) β (t + 1) x =
        laplacianProb 1 (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) β x true := fun t x ↦
    posteriorNextOneProb_uniform_eq_laplacianProb (Nat.succ_le_succ (Nat.zero_le t)) hβ x
  simpa only [hpost] using hmain

/-! ### Exact order-1 zero-excess cross-entropy loss (`thm:order1`, `theory.tex:47`) -/

/-- Exact zero-excess-loss realization of Theorem `thm:order1` (`theory.tex:40-46`, Remark at
`theory.tex:47`, `eq:loss` at `background.tex:109`) over arbitrary finite alphabet `Fin S`
(`0 < S`): `MambaZeroVocabParams S (2 * S) 1 S 2` with `0 ≤ θ.aParam` and `w_C = 1` achieves the
exact optimal `vocabBayesianCrossEntropyLoss` of add-`β` Laplacian smoothing. -/
theorem mambaZeroVocab_order1_exact_cross_entropy {S : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β)
    (T : ℕ) :
    ∃ θ : MambaZeroVocabParams S (2 * S) 1 S 2,
      0 ≤ θ.aParam ∧
      (∀ (i : Fin S) (ℓ : Fin 2), ℓ.1 = 1 → θ.convC i ℓ = 0) ∧
      mambaZeroVocabCrossEntropyLoss θ T β =
        vocabBayesianCrossEntropyLoss S T β
          (fun t x j ↦ vocabLaplacianProb S 1 (t + 1) (Nat.succ_pos t) β x j) := by
  obtain ⟨θ, ha, hconvC, hmain⟩ := mambaZeroVocab_represents_order1_laplacian hS hβ
  refine ⟨θ, ha, hconvC, ?_⟩
  have hpos : ∀ t < T, ∀ (x : Fin (t + 1) → Fin S) (j : Fin S),
      0 < mambaZeroVocabLogit θ (seqExtend x) (t + 1) j :=
    fun t _ x j ↦ (hmain (seqExtend x) (t + 1) (Nat.succ_pos t)).1 j
  have hex := mambaZeroVocabExcessCrossEntropy_eq_expected_kl hS θ T hβ hpos
  have hzero :
      (1 / (T : ℝ)) * ∑ t : Fin T, ∑ x : Fin (t.1 + 1) → Fin S,
        vocabSeqMarginalWeight S (t.1 + 1) β x *
          InformationTheory.discreteKLDiv
            (vocabLaplacianProb S 1 (t.1 + 1) (Nat.succ_pos t.1) β x)
            (mambaZeroVocabProb θ (seqExtend x) (t.1 + 1)) = 0 := by
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_)
    have hkl := (hmain (seqExtend x) (t.1 + 1) (Nat.succ_pos t.1)).2.2
    rw [seqExtend_eq_self] at hkl
    rw [hkl, mul_zero]
  rw [hzero] at hex
  exact sub_eq_zero.mp hex

/-- Exact zero-excess-loss realization in the binary (`S = 2`) setting (`thm:order1`,
`theory.tex:40-47`, `background.tex:109`) for arbitrary order-`1` initial distribution `ν`:
`MambaZeroParams 4 1 2 2` with `0 ≤ θ.aParam` and `w_C = 1` achieves the exact Bayes-optimal
`bayesianCrossEntropyLoss`. -/
theorem mambaZero_order1_exact_cross_entropy (β : ℝ) (hβ : 0 < β) (ν : PMF (Fin 1 → Bool))
    (T : ℕ) :
    ∃ θ : MambaZeroParams 4 1 2 2,
      0 ≤ θ.aParam ∧
      (∀ i ℓ : Fin 2, ℓ.1 = 1 → θ.convC i ℓ = 0) ∧
      mambaZeroCrossEntropyLoss θ 1 ν β T =
        bayesianCrossEntropyLoss 1 ν β T (fun t x ↦ posteriorNextOneProb 1 ν β (t + 1) x) := by
  obtain ⟨θ, ha, hconvC, hmain⟩ := mambaZero_represents_order1_laplacian_exact hβ
  refine ⟨θ, ha, hconvC, ?_⟩
  let f : ∀ t : ℕ, (Fin (t + 1) → Bool) → ℝ :=
    fun t x ↦ mambaZeroProb θ (extendPrefix x) (t + 1) true
  have hf : ∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool, f t x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro t _ x
    have hpos := (hmain (extendPrefix x) (t + 1) (Nat.succ_pos t)).1
    have hsum := mambaZeroProb_sum θ (extendPrefix x) hpos
    have hfalse := mambaZeroProb_pos θ (extendPrefix x) hpos false
    exact ⟨mambaZeroProb_pos θ (extendPrefix x) hpos true, by linarith⟩
  have hexcess := excess_cross_entropy_eq_expected_kl 1 ν hβ T hf
  rw [mambaZeroCrossEntropyLoss_def]
  change bayesianCrossEntropyLoss 1 ν β T f -
      bayesianCrossEntropyLoss 1 ν β T (fun t x ↦ posteriorNextOneProb 1 ν β (t + 1) x) =
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ x : Fin (t + 1) → Bool,
      seqMarginalWeight 1 ν β (t + 1) x *
        InformationTheory.binaryKLDiv (posteriorNextOneProb 1 ν β (t + 1) x) (f t x) at hexcess
  have hzero :
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ x : Fin (t + 1) → Bool,
        seqMarginalWeight 1 ν β (t + 1) x *
          InformationTheory.binaryKLDiv (posteriorNextOneProb 1 ν β (t + 1) x) (f t x) = 0 := by
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_)
    have ht1 : 1 ≤ t + 1 := Nat.succ_pos t
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (ν (firstContext 1 (t + 1) ht1 x)).toReal)
      with hν0 | hνpos
    · have hw0 : seqMarginalWeight 1 ν β (t + 1) x = 0 := by
        rw [seqMarginalWeight_eq_prod_beta ht1 ν hβ x, ← hν0, zero_mul]
      rw [hw0, zero_mul]
    · rw [posteriorNextOneProb_eq_laplacianProb ht1 ν hβ x hνpos]
      have hprob : f t x = laplacianProb 1 (t + 1) ht1 β x true := by
        have hp := (hmain (extendPrefix x) (t + 1) ht1).2.1 true
        rwa [extendPrefix_eq_self (t + 1) x] at hp
      rw [hprob, InformationTheory.binaryKLDiv_self, mul_zero]
  rw [hzero] at hexcess
  exact sub_eq_zero.mp hexcess

/-- Uniform initial distribution specialization of `mambaZero_order1_exact_cross_entropy`
comparing `mambaZeroCrossEntropyLoss` directly against `laplacianProb`. -/
theorem mambaZero_order1_exact_cross_entropy_uniform (β : ℝ) (hβ : 0 < β) (T : ℕ) :
    ∃ θ : MambaZeroParams 4 1 2 2,
      0 ≤ θ.aParam ∧
      (∀ i ℓ : Fin 2, ℓ.1 = 1 → θ.convC i ℓ = 0) ∧
      mambaZeroCrossEntropyLoss θ 1 (PMF.uniformFintype (Fin 1 → Bool)) β T =
        bayesianCrossEntropyLoss 1 (PMF.uniformFintype (Fin 1 → Bool)) β T
          (fun t x ↦ laplacianProb 1 (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) β x true) := by
  have hmain := mambaZero_order1_exact_cross_entropy β hβ (PMF.uniformFintype (Fin 1 → Bool)) T
  have hpost : ∀ t (x : Fin (t + 1) → Bool),
      posteriorNextOneProb 1 (PMF.uniformFintype (Fin 1 → Bool)) β (t + 1) x =
        laplacianProb 1 (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) β x true := fun t x ↦
    posteriorNextOneProb_uniform_eq_laplacianProb (Nat.succ_le_succ (Nat.zero_le t)) hβ x
  simpa only [hpost] using hmain

/-! ### Full Mamba `w = 1` confusable-sequence impossibility -/

private lemma causalConv_w1 {m : ℕ} (K : Fin m → Fin 1 → ℝ) (u : ℕ → Fin m → ℝ)
    (s : ℕ) (i : Fin m) :
    causalConv K u s i = K i 0 * u s i := by
  rw [causalConv_def, Fin.sum_univ_one]
  simp

private lemma mambaDecay_eq_one_of_aParam_zero {d e N w : ℕ} (θ : MambaParams d e N w)
    (ha : θ.aParam = 0) (x : ℕ → Bool) (s : ℕ) :
    mambaDecay θ x s = 1 := by
  rw [mambaDecay_def, ha]
  simp

private lemma mambaXTilde_w1_eq {d e N : ℕ} (θ : MambaParams d e N 1)
    {x x' : ℕ → Bool} {s s' : ℕ} (h : x s = x' s') :
    mambaXTilde θ x s = mambaXTilde θ x' s' := by
  ext i
  rw [mambaXTilde_def, mambaXTilde_def]
  dsimp only
  rw [mambaDelta_eq_of_eq θ h, causalConv_w1, causalConv_w1,
    mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 h]

private lemma mambaB_w1_eq {d e N : ℕ} (θ : MambaParams d e N 1)
    {x x' : ℕ → Bool} {s s' : ℕ} (h : x s = x' s') :
    mambaB θ x s = mambaB θ x' s' := by
  ext i
  rw [mambaB_def, mambaB_def]
  dsimp only
  rw [causalConv_w1, causalConv_w1, mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 h]

private lemma mambaC_w1_eq {d e N : ℕ} (θ : MambaParams d e N 1)
    {x x' : ℕ → Bool} {s s' : ℕ} (h : x s = x' s') :
    mambaC θ x s = mambaC θ x' s' := by
  ext i
  rw [mambaC_def, mambaC_def]
  dsimp only
  rw [causalConv_w1, causalConv_w1, mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 h]

private noncomputable def mambaStepRankOneW1 {d e N : ℕ} (θ : MambaParams d e N 1) (b : Bool) :
    Matrix (Fin (e * d)) (Fin N) ℝ :=
  Matrix.vecMulVec (mambaXTilde θ (fun _ ↦ b) 0) (mambaB θ (fun _ ↦ b) 0)

private lemma mambaState_w1_eq_sum {d e N : ℕ} (θ : MambaParams d e N 1)
    (ha : θ.aParam = 0) (x : ℕ → Bool) (t : ℕ) :
    mambaState θ x t = ∑ s ∈ Finset.range t, mambaStepRankOneW1 θ (x s) := by
  induction t with
  | zero => simp [mambaState_zero]
  | succ s ih =>
    have hstep :
        Matrix.vecMulVec (mambaXTilde θ x s) (mambaB θ x s) =
          mambaStepRankOneW1 θ (x s) := by
      rw [mambaStepRankOneW1, mambaXTilde_w1_eq θ (x' := fun _ ↦ x s) (s' := 0) rfl,
        mambaB_w1_eq θ (x' := fun _ ↦ x s) (s' := 0) rfl]
    rw [mambaState_succ, mambaDecay_eq_one_of_aParam_zero θ ha, one_smul, ih,
      Finset.sum_range_succ, hstep]

/-- For `w = 1` and `θ.aParam = 0`, any extensions of `confusableSeq0` and `confusableSeq1`
produce identical hidden states, block outputs, logits, and predicted next-token distributions
at time `6` in the full Mamba language model. -/
theorem mamba_w1_confusable_eq {d e N : ℕ} (θ : MambaParams d e N 1) (ha : θ.aParam = 0)
    {x0 x1 : ℕ → Bool} (hx0 : ∀ i : Fin 6, x0 i.1 = confusableSeq0 i)
    (hx1 : ∀ i : Fin 6, x1 i.1 = confusableSeq1 i) :
    mambaState θ x0 6 = mambaState θ x1 6 ∧
    mambaBlockOutput θ x0 6 = mambaBlockOutput θ x1 6 ∧
    mambaLogit θ x0 6 = mambaLogit θ x1 6 ∧
    mambaLMProb θ x0 6 = mambaLMProb θ x1 6 := by
  have h00 : x0 0 = false := by simpa using hx0 0
  have h01 : x0 1 = true := by simpa using hx0 1
  have h02 : x0 2 = false := by simpa using hx0 2
  have h03 : x0 3 = true := by simpa using hx0 3
  have h04 : x0 4 = false := by simpa using hx0 4
  have h05 : x0 5 = true := by simpa using hx0 5
  have h10 : x1 0 = false := by simpa using hx1 0
  have h11 : x1 1 = false := by simpa using hx1 1
  have h12 : x1 2 = false := by simpa using hx1 2
  have h13 : x1 3 = true := by simpa using hx1 3
  have h14 : x1 4 = true := by simpa using hx1 4
  have h15 : x1 5 = true := by simpa using hx1 5
  have hstate : mambaState θ x0 6 = mambaState θ x1 6 := by
    rw [mambaState_w1_eq_sum θ ha, mambaState_w1_eq_sum θ ha]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [h00, h01, h02, h03, h04, h05, h10, h11, h12, h13, h14, h15]
    abel
  have hx5 : x0 5 = x1 5 := by rw [h05, h15]
  have hout : mambaBlockOutput θ x0 6 = mambaBlockOutput θ x1 6 := by
    rw [mambaBlockOutput_succ, mambaBlockOutput_succ, hstate, mambaC_w1_eq θ hx5,
      mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 hx5]
  have hlogit : mambaLogit θ x0 6 = mambaLogit θ x1 6 := by
    rw [mambaLogit_succ, mambaLogit_succ, hout, mambaTokenEmb_eq_of_eq θ.emb0 θ.emb1 hx5]
  have hprob : mambaLMProb θ x0 6 = mambaLMProb θ x1 6 := by
    funext b
    rw [mambaLMProb_def, mambaLMProb_def, hlogit]
  exact ⟨hstate, hout, hlogit, hprob⟩

/-- Any full Mamba model with `w = 1` and `θ.aParam = 0` must fail to match the exact add-`1`
Laplacian smoothing probability on at least one of the two confusable sequences `confusableSeq0`
and `confusableSeq1`. -/
theorem mamba_w1_confusable_prob_ne_laplacian {d e N : ℕ} (θ : MambaParams d e N 1)
    (ha : θ.aParam = 0) {x0 x1 : ℕ → Bool}
    (hx0 : ∀ i : Fin 6, x0 i.1 = confusableSeq0 i)
    (hx1 : ∀ i : Fin 6, x1 i.1 = confusableSeq1 i) :
    mambaLMProb θ x0 6 true ≠ laplacianProb 1 6 (by omega) 1 confusableSeq0 true ∨
      mambaLMProb θ x1 6 true ≠ laplacianProb 1 6 (by omega) 1 confusableSeq1 true := by
  by_contra h
  push Not at h
  have hprob := (mamba_w1_confusable_eq θ ha hx0 hx1).2.2.2
  have heq : mambaLMProb θ x0 6 true = mambaLMProb θ x1 6 true := congrFun hprob true
  rw [h.1, h.2, laplacianProb_confusableSeq0_eq, laplacianProb_confusableSeq1_eq] at heq
  norm_num at heq

/-! ### Path-law integral representation of `mambaCrossEntropyLoss` -/

/-- Path-law integral representation of `mambaCrossEntropyLoss` as the horizon-`T` average of
double expectations over `dirichletKernelPrior` and `orderKChainLaw`. -/
theorem mambaCrossEntropyLoss_eq_integral_orderKChainLaw {d e N w k : ℕ} (hk : 0 < k)
    (θ : MambaParams d e N w) (ν : PMF (Fin k → Bool)) (β : ℝ) (T : ℕ) :
    mambaCrossEntropyLoss θ k ν β T =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ P, ∫ z, (let y := extractPrefix k hk (t + 2) z
          if y (Fin.last (t + 1)) then
            -Real.log (mambaLMProb θ (extendPrefix (Fin.init y)) (t + 1) true)
          else
            -Real.log (1 - mambaLMProb θ (extendPrefix (Fin.init y)) (t + 1) true))
          ∂orderKChainLaw k ν.toMeasure P ∂dirichletKernelPrior k β := by
  rw [mambaCrossEntropyLoss_def, bayesianCrossEntropyLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact bayesianStepCrossEntropy_eq_integral_orderKChainLaw hk ν β t
    (fun x ↦ mambaLMProb θ (extendPrefix x) (t + 1) true)

/-! ### Path-law integral representation of `mambaZeroCrossEntropyLoss` -/

/-- Path-law integral representation of `mambaZeroCrossEntropyLoss` as the horizon-`T` average of
double expectations over `dirichletKernelPrior` and `orderKChainLaw`. -/
theorem mambaZeroCrossEntropyLoss_eq_integral_orderKChainLaw {d e N w k : ℕ} (hk : 0 < k)
    (θ : MambaZeroParams d e N w) (ν : PMF (Fin k → Bool)) (β : ℝ) (T : ℕ) :
    mambaZeroCrossEntropyLoss θ k ν β T =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ P, ∫ z, (let y := extractPrefix k hk (t + 2) z
          if y (Fin.last (t + 1)) then
            -Real.log (mambaZeroProb θ (extendPrefix (Fin.init y)) (t + 1) true)
          else
            -Real.log (1 - mambaZeroProb θ (extendPrefix (Fin.init y)) (t + 1) true))
          ∂orderKChainLaw k ν.toMeasure P ∂dirichletKernelPrior k β := by
  rw [mambaZeroCrossEntropyLoss_def, bayesianCrossEntropyLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact bayesianStepCrossEntropy_eq_integral_orderKChainLaw hk ν β t
    (fun x ↦ mambaZeroProb θ (extendPrefix x) (t + 1) true)

/-- Path-law integral representation of `mambaZeroCrossEntropyLoss` in direct
`-Real.log (mambaZeroProb ... (y (Fin.last (t + 1))))` form when both `MambaZero` logits are
strictly positive across all prefixes of length `t + 1` for `t < T`. -/
theorem mambaZeroCrossEntropyLoss_eq_integral_orderKChainLaw_of_logit_pos
    {d e N w k : ℕ} (hk : 0 < k) (θ : MambaZeroParams d e N w) (ν : PMF (Fin k → Bool))
    (β : ℝ) (T : ℕ)
    (hpos : ∀ t ∈ Finset.range T, ∀ (x : Fin (t + 1) → Bool) (i : Fin 2),
      0 < mambaZeroLogit θ (extendPrefix x) (t + 1) i) :
    mambaZeroCrossEntropyLoss θ k ν β T =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ P, ∫ z, (let y := extractPrefix k hk (t + 2) z;
          -Real.log (mambaZeroProb θ (extendPrefix (Fin.init y)) (t + 1)
            (y (Fin.last (t + 1)))))
          ∂orderKChainLaw k ν.toMeasure P ∂dirichletKernelPrior k β := by
  rw [mambaZeroCrossEntropyLoss_eq_integral_orderKChainLaw hk θ ν β T]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun P ↦
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_))
  dsimp only
  set y := extractPrefix k hk (t + 2) z
  split_ifs with hy
  · rw [hy]
  · have hyf : y (Fin.last (t + 1)) = false := Bool.eq_false_iff.mpr hy
    have hsum := mambaZeroProb_sum θ (extendPrefix (Fin.init y)) (hpos t ht (Fin.init y))
    have hfalse : 1 - mambaZeroProb θ (extendPrefix (Fin.init y)) (t + 1) true =
        mambaZeroProb θ (extendPrefix (Fin.init y)) (t + 1) false := by linarith
    rw [hyf, hfalse]

end Papers.arxiv_2502_10178
