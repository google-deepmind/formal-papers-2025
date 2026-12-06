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

public import Papers.arxiv_2502_10178.VocabLaplacianOptimality

/-!
# General-Vocabulary Order-`k` Markov Chains and Recurrent Sequence Evolution

Formalizes the `Fin S` order-`k` Markov chain prior, transition kernel, infinite-path law
(`TauCeti.Probability.markovChainLaw`), finite-horizon sequence weights and `PMF`s, path-law
bridge, context shifting, and general recurrent evolution for `arXiv:2502.10178v2`
(`background.tex` `sec:markov_background`, `theory.tex` `thm:lower-bound`,
`appendix.tex` `app:lower-bound`). All declarations live in
`namespace Papers.arxiv_2502_10178` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory ProbabilityTheory

/-! ### Order-`k` product Dirichlet prior over `Fin S` -/

/-- Product `Dir(β · 1)` prior over the `S ^ k` rows of an order-`k` Markov kernel on `Fin S`. -/
noncomputable def vocabDirichletKernelPriorK (S k : ℕ) (β : ℝ) :
    Measure ((Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) :=
  Measure.pi fun _ ↦ TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)
lemma vocabDirichletKernelPriorK_def (S k : ℕ) (β : ℝ) : vocabDirichletKernelPriorK S k β =
    Measure.pi fun _ : Fin k → Fin S ↦ TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β) :=
  by rfl
private lemma isProb_dirichletRow {S : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)) := by
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  exact TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ hβ
lemma isProbabilityMeasure_vocabDirichletKernelPriorK {S k : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (vocabDirichletKernelPriorK S k β) := by
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  have := fun _ : Fin k → Fin S ↦ isProb_dirichletRow hS hβ
  rw [vocabDirichletKernelPriorK_def]; infer_instance
lemma ae_pos_vocabDirichletKernelPriorK {S k : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ P ∂vocabDirichletKernelPriorK S k β, ∀ (u : Fin k → Fin S) (j : Fin S), 0 < P u j := by
  let μrow := TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)
  have : IsProbabilityMeasure μrow := isProb_dirichletRow hS hβ
  rw [vocabDirichletKernelPriorK_def, ae_all_iff]
  exact fun u ↦ (measurePreserving_eval (fun _ : Fin k → Fin S ↦ μrow) u).quasiMeasurePreserving.ae
    TauCeti.Probability.ae_pos_dirichletMeasure
lemma ae_sum_eq_one_vocabDirichletKernelPriorK {S k : ℕ} (hS : 0 < S) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ P ∂vocabDirichletKernelPriorK S k β, ∀ u : Fin k → Fin S, ∑ j : Fin S, P u j = 1 := by
  let μrow := TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)
  have : IsProbabilityMeasure μrow := isProb_dirichletRow hS hβ
  rw [vocabDirichletKernelPriorK_def, ae_all_iff]
  exact fun u ↦ (measurePreserving_eval (fun _ : Fin k → Fin S ↦ μrow) u).quasiMeasurePreserving.ae
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure

/-! ### Simplex clamping weights, context shifts, and sequence operations -/

section SimplexWeight
/-- Simplex-clamped transition weight of `j : Fin S` under row `p`, falling back to uniform. -/
noncomputable def vocabSimplexWeight (S : ℕ) (p : EuclideanSpace ℝ (Fin S)) (j : Fin S) : ℝ := by
  classical
  exact if (∀ i : Fin S, 0 ≤ p i) ∧ ∑ i : Fin S, p i = 1 then p j
    else if 0 < S then (S : ℝ)⁻¹ else 0
lemma vocabSimplexWeight_eq_of_mem_simplex {S : ℕ} {p : EuclideanSpace ℝ (Fin S)}
    (hpos : ∀ i : Fin S, 0 ≤ p i) (hsum : ∑ i : Fin S, p i = 1) (j : Fin S) :
    vocabSimplexWeight S p j = p j := by
  classical
  dsimp only [vocabSimplexWeight]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpos, hsum⟩ h
lemma vocabSimplexWeight_eq_of_not_mem_simplex {S : ℕ} {p : EuclideanSpace ℝ (Fin S)}
    (hne : ¬((∀ i : Fin S, 0 ≤ p i) ∧ ∑ i : Fin S, p i = 1)) (j : Fin S) :
    vocabSimplexWeight S p j = if 0 < S then (S : ℝ)⁻¹ else 0 := by
  classical
  dsimp only [vocabSimplexWeight]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
lemma vocabSimplexWeight_nonneg (S : ℕ) (p : EuclideanSpace ℝ (Fin S)) (j : Fin S) :
    0 ≤ vocabSimplexWeight S p j := by
  classical
  dsimp only [vocabSimplexWeight]; split_ifs with h1 _
  · exact h1.1 j
  · positivity
  · exact le_rfl
lemma vocabSimplexWeight_sum {S : ℕ} (hS : 0 < S) (p : EuclideanSpace ℝ (Fin S)) :
    ∑ j : Fin S, vocabSimplexWeight S p j = 1 := by
  classical
  dsimp only [vocabSimplexWeight]; split_ifs with h1
  · exact h1.2
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hS.ne')
end SimplexWeight

/-- Row transition `PMF` over `Fin S` induced by `vocabSimplexWeight`. -/
noncomputable def vocabRowPMF {S : ℕ} (hS : 0 < S) (p : EuclideanSpace ℝ (Fin S)) : PMF (Fin S) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (vocabSimplexWeight S p j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ vocabSimplexWeight_nonneg S p j),
      vocabSimplexWeight_sum hS p, ENNReal.ofReal_one])
lemma vocabRowPMF_def {S : ℕ} (hS : 0 < S) (p : EuclideanSpace ℝ (Fin S)) : vocabRowPMF hS p =
    PMF.ofFintype (fun j ↦ ENNReal.ofReal (vocabSimplexWeight S p j)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ vocabSimplexWeight_nonneg S p j),
        vocabSimplexWeight_sum hS p, ENNReal.ofReal_one]) := by rfl
@[simp] lemma vocabRowPMF_apply {S : ℕ} (hS : 0 < S) (p : EuclideanSpace ℝ (Fin S)) (j : Fin S) :
    vocabRowPMF hS p j = ENNReal.ofReal (vocabSimplexWeight S p j) := by simp [vocabRowPMF_def]

/-- Shift a length-`k` context over `Fin S` left by one token and append `b` at the right end. -/
def vocabShiftContext {S k : ℕ} (u : Fin k → Fin S) (b : Fin S) : Fin k → Fin S :=
  fun j ↦ if h : j.1 + 1 < k then u ⟨j.1 + 1, h⟩ else b
lemma vocabShiftContext_def {S k : ℕ} (u : Fin k → Fin S) (b : Fin S) :
    vocabShiftContext u b = fun j ↦ if h : j.1 + 1 < k then u ⟨j.1 + 1, h⟩ else b := by rfl
@[simp] lemma vocabShiftContext_apply {S k : ℕ} (u : Fin k → Fin S) (b : Fin S) (j : Fin k) :
    vocabShiftContext u b j = if h : j.1 + 1 < k then u ⟨j.1 + 1, h⟩ else b := by rfl

/-- Concatenate `u : Fin m → Fin S` and `v : Fin n → Fin S` into `Fin (m + n) → Fin S`. -/
def vocabAppendSeq {S m n : ℕ} (u : Fin m → Fin S) (v : Fin n → Fin S) : Fin (m + n) → Fin S :=
  fun idx ↦ if hi : idx.1 < m then u ⟨idx.1, hi⟩ else v ⟨idx.1 - m, by omega⟩
lemma vocabAppendSeq_def {S m n : ℕ} (u : Fin m → Fin S) (v : Fin n → Fin S) : vocabAppendSeq u v =
    fun idx ↦ if hi : idx.1 < m then u ⟨idx.1, hi⟩ else v ⟨idx.1 - m, by omega⟩ := by rfl
@[simp] lemma vocabAppendSeq_apply {S m n : ℕ} (u : Fin m → Fin S) (v : Fin n → Fin S)
    (idx : Fin (m + n)) : vocabAppendSeq u v idx =
      if hi : idx.1 < m then u ⟨idx.1, hi⟩ else v ⟨idx.1 - m, by omega⟩ := by rfl
private lemma vocabAppendSeq_prefix {S m n : ℕ} (u : Fin m → Fin S) (v : Fin n → Fin S) :
    (fun i : Fin m ↦ vocabAppendSeq u v ⟨i.1, by omega⟩) = u := by
  funext i; simp only [vocabAppendSeq_apply, i.2, ↓reduceDIte]
private lemma vocabAppendSeq_suffix {S m n : ℕ} (u : Fin m → Fin S) (v : Fin n → Fin S) :
    (fun j : Fin n ↦ vocabAppendSeq u v ⟨m + j.1, by omega⟩) = v := by
  funext j; simp only [vocabAppendSeq_apply, show ¬ (m + j.1 < m) by omega, ↓reduceDIte]
  exact congrArg v (Fin.ext (by dsimp; omega))

/-- Append a single token `b : Fin S` to the right of `y : Fin t → Fin S`. -/
def vocabSnocSeq {S t : ℕ} (y : Fin t → Fin S) (b : Fin S) : Fin (t + 1) → Fin S :=
  fun idx ↦ if hi : idx.1 < t then y ⟨idx.1, hi⟩ else b
lemma vocabSnocSeq_def {S t : ℕ} (y : Fin t → Fin S) (b : Fin S) :
    vocabSnocSeq y b = fun idx ↦ if hi : idx.1 < t then y ⟨idx.1, hi⟩ else b := by rfl
@[simp] lemma vocabSnocSeq_apply {S t : ℕ} (y : Fin t → Fin S) (b : Fin S) (idx : Fin (t + 1)) :
    vocabSnocSeq y b idx = if hi : idx.1 < t then y ⟨idx.1, hi⟩ else b := by rfl
lemma vocabSnocSeq_castSucc {S t : ℕ} (y : Fin t → Fin S) (b : Fin S) (i : Fin t) :
    vocabSnocSeq y b i.castSucc = y i := by
  simp only [vocabSnocSeq_apply, Fin.val_castSucc, i.2, ↓reduceDIte]
lemma vocabSnocSeq_last {S t : ℕ} (y : Fin t → Fin S) (b : Fin S) :
    vocabSnocSeq y b (Fin.last t) = b := by
  simp only [vocabSnocSeq_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
lemma vocabSnocSeq_castSucc_last {S t : ℕ} (x : Fin (t + 1) → Fin S) :
    vocabSnocSeq (fun i : Fin t ↦ x i.castSucc) (x (Fin.last t)) = x := by
  ext i; rw [vocabSnocSeq_apply]; split_ifs with hi
  · rfl
  · have hlast : i = Fin.last t := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp i.2) (not_lt.mp hi))
    subst hlast; rfl
private lemma vocabSnocSeq_val_lt {S t : ℕ} (y : Fin t → Fin S) (b : Fin S) {i : ℕ}
    (hi : i < t) (hlt : i < t + 1 := Nat.lt_succ_of_lt hi) :
    vocabSnocSeq y b ⟨i, hlt⟩ = y ⟨i, hi⟩ := by simp only [vocabSnocSeq_apply, hi, ↓reduceDIte]
private def vocabSnocEquiv (S t : ℕ) : (Fin (t + 1) → Fin S) ≃ (Fin t → Fin S) × Fin S where
  toFun x := (fun i ↦ x i.castSucc, x (Fin.last t)); invFun p := vocabSnocSeq p.1 p.2
  left_inv x := vocabSnocSeq_castSucc_last x
  right_inv p := Prod.ext (funext fun i ↦ vocabSnocSeq_castSucc p.1 p.2 i)
    (vocabSnocSeq_last p.1 p.2)

/-- Iteratively shift a length-`k` context `ctx` through `n` tokens `y : Fin n → Fin S`. -/
def vocabShiftContextN {S k : ℕ} (ctx : Fin k → Fin S) :
    (n : ℕ) → (Fin n → Fin S) → Fin k → Fin S
  | 0, _ => ctx
  | n + 1, y =>
    vocabShiftContext (vocabShiftContextN ctx n (fun i : Fin n ↦ y i.castSucc)) (y (Fin.last n))
@[simp] lemma vocabShiftContextN_zero {S k : ℕ} (ctx : Fin k → Fin S) (y : Fin 0 → Fin S) :
    vocabShiftContextN ctx 0 y = ctx := by rfl
lemma vocabShiftContextN_succ {S k : ℕ} (ctx : Fin k → Fin S) (n : ℕ) (y : Fin (n + 1) → Fin S) :
    vocabShiftContextN ctx (n + 1) y = vocabShiftContext
      (vocabShiftContextN ctx n (fun i : Fin n ↦ y i.castSucc)) (y (Fin.last n)) := by rfl
@[simp] lemma vocabShiftContextN_snoc {S k : ℕ} (ctx : Fin k → Fin S) (n : ℕ)
    (y : Fin n → Fin S) (b : Fin S) : vocabShiftContextN ctx (n + 1) (vocabSnocSeq y b) =
    vocabShiftContext (vocabShiftContextN ctx n y) b := by rw [vocabShiftContextN_succ]; simp
lemma vocabShiftContextN_add {S k : ℕ} (ctx : Fin k → Fin S) (m n : ℕ) (x : Fin (m + n) → Fin S) :
    vocabShiftContextN ctx (m + n) x = vocabShiftContextN
      (vocabShiftContextN ctx m (fun i : Fin m ↦ x ⟨i.1, by omega⟩))
      n (fun j : Fin n ↦ x ⟨m + j.1, by omega⟩) := by
  induction n with
  | zero => change vocabShiftContextN ctx m x = _; rfl
  | succ n ih =>
    change vocabShiftContextN ctx ((m + n) + 1) x = _
    rw [vocabShiftContextN_succ ctx (m + n), ih, vocabShiftContextN_succ]; rfl
lemma vocabShiftContextN_appendSeq {S k m n : ℕ} (ctx : Fin k → Fin S)
    (u : Fin m → Fin S) (v : Fin n → Fin S) : vocabShiftContextN ctx (m + n) (vocabAppendSeq u v) =
    vocabShiftContextN (vocabShiftContextN ctx m u) n v := by
  rw [vocabShiftContextN_add, vocabAppendSeq_prefix, vocabAppendSeq_suffix]
private lemma vocabShiftContextN_apply {S k : ℕ} (ctx : Fin k → Fin S) :
    ∀ (n : ℕ) (y : Fin n → Fin S) (j : Fin k), vocabShiftContextN ctx n y j =
      if h : j.1 + n < k then ctx ⟨j.1 + n, h⟩ else y ⟨j.1 + n - k, by omega⟩
  | 0, _, j => by
    rw [vocabShiftContextN_zero]; split_ifs with h <;> first | rfl | exact absurd j.2 h
  | n + 1, y, j => by
    rw [vocabShiftContextN_succ, vocabShiftContext_apply]; by_cases hj : j.1 + 1 < k
    · simp only [hj, ↓reduceDIte]
      rw [vocabShiftContextN_apply ctx n _ ⟨j.1 + 1, hj⟩]; dsimp only [Fin.val_mk]
      split_ifs <;> first | (exfalso; omega) | exact congrArg _ (Fin.ext (by dsimp; omega))
    · simp only [hj, ↓reduceDIte]
      split_ifs <;> first | (exfalso; omega) | exact congrArg y (Fin.ext (by dsimp; omega))
lemma vocabShiftContextN_ge {S k n : ℕ} (hkn : k ≤ n) (ctx : Fin k → Fin S) (y : Fin n → Fin S) :
    vocabShiftContextN ctx n y = vocabLastContext S k n hkn y := by
  funext j; rw [vocabShiftContextN_apply, vocabLastContext_apply]
  split_ifs <;> first | (exfalso; omega) | exact congrArg y (Fin.ext (by dsimp; omega))
lemma vocabShiftContextN_lastContext {S k t n : ℕ} (hkt : k ≤ t) (y : Fin t → Fin S)
    (z : Fin n → Fin S) : vocabShiftContextN (vocabLastContext S k t hkt y) n z =
    vocabLastContext S k (t + n) (Nat.le_trans hkt (Nat.le_add_right t n))
      (vocabAppendSeq y z) := by
  funext j; rw [vocabShiftContextN_apply, vocabLastContext_apply, vocabAppendSeq_apply]
  dsimp only [Fin.val_mk]; split_ifs
  · rw [vocabLastContext_apply]; exact congrArg y (Fin.ext (by dsimp; omega))
  · exfalso; omega
  · exfalso; omega
  · exact congrArg z (Fin.ext (by dsimp; omega))

/-! ### Order-`k` kernel, chain law, sequence PMF, and path-law bridge -/

/-- Single-step Markov kernel on length-`k` `Fin S`-contexts induced by `P`. -/
noncomputable def vocabOrderKKernel (S k : ℕ) (hS : 0 < S)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) :
    ProbabilityTheory.Kernel (Fin k → Fin S) (Fin k → Fin S) where
  toFun u := (vocabRowPMF hS (P u)).toMeasure.map (vocabShiftContext u)
  measurable' := Measurable.of_discrete
lemma vocabOrderKKernel_apply (S k : ℕ) (hS : 0 < S)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (u : Fin k → Fin S) :
    vocabOrderKKernel S k hS P u = (vocabRowPMF hS (P u)).toMeasure.map (vocabShiftContext u) :=
  by rfl
instance instIsMarkovKernel_vocabOrderKKernel (S k : ℕ) (hS : 0 < S)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) :
    ProbabilityTheory.IsMarkovKernel (vocabOrderKKernel S k hS P) := by
  refine ⟨fun u ↦ ?_⟩; rw [vocabOrderKKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
    inferInstance
/-- Infinite path law of the order-`k` Markov chain on `Fin k → Fin S`. -/
noncomputable def vocabOrderKChainLaw (S k : ℕ) (hS : 0 < S) (ν : Measure (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) : Measure (ℕ → Fin k → Fin S) :=
  TauCeti.Probability.markovChainLaw ν (vocabOrderKKernel S k hS P)
lemma vocabOrderKChainLaw_def (S k : ℕ) (hS : 0 < S) (ν : Measure (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) : vocabOrderKChainLaw S k hS ν P =
    TauCeti.Probability.markovChainLaw ν (vocabOrderKKernel S k hS P) := by rfl
/-- Extract the length-`t` `Fin S`-token prefix from a context path `z : ℕ → (Fin k → Fin S)`. -/
def vocabExtractPrefix (S k : ℕ) (hk : 0 < k) (t : ℕ) (z : ℕ → Fin k → Fin S) (i : Fin t) :
    Fin S :=
  if hi : i.1 < k then z 0 ⟨i.1, hi⟩ else z (i.1 - k + 1) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
lemma vocabExtractPrefix_def (S k : ℕ) (hk : 0 < k) (t : ℕ) (z : ℕ → Fin k → Fin S) :
    vocabExtractPrefix S k hk t z = fun i : Fin t ↦ if hi : i.1 < k then z 0 ⟨i.1, hi⟩
      else z (i.1 - k + 1) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by rfl
@[simp] lemma vocabExtractPrefix_apply (S k : ℕ) (hk : 0 < k) (t : ℕ) (z : ℕ → Fin k → Fin S)
    (i : Fin t) : vocabExtractPrefix S k hk t z i = if hi : i.1 < k then z 0 ⟨i.1, hi⟩
      else z (i.1 - k + 1) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by rfl
/-- Finite-horizon sequence probability weight for an order-`k` Markov chain on `Fin S`. -/
noncomputable def vocabOrderKSeqWeight (S k : ℕ) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (t : ℕ) (x : Fin t → Fin S) : ℝ :=
  if hkt : k ≤ t then
    (ν (vocabFirstContext S k t hkt x)).toReal *
      ∏ i : Fin (t - k), vocabSimplexWeight S
        (P (vocabContextAt S k t x (k + i.1) (by omega) (by omega))) (x ⟨k + i.1, by omega⟩)
  else ∑ u : Fin k → Fin S, if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0
lemma vocabOrderKSeqWeight_def (S k : ℕ) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (t : ℕ) (x : Fin t → Fin S) :
    vocabOrderKSeqWeight S k ν P t x = if hkt : k ≤ t then
      (ν (vocabFirstContext S k t hkt x)).toReal *
        ∏ i : Fin (t - k), vocabSimplexWeight S
          (P (vocabContextAt S k t x (k + i.1) (by omega) (by omega))) (x ⟨k + i.1, by omega⟩)
    else ∑ u : Fin k → Fin S,
      if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0 := by rfl
lemma vocabOrderKSeqWeight_ge {S k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (x : Fin t → Fin S) :
    vocabOrderKSeqWeight S k ν P t x = (ν (vocabFirstContext S k t hkt x)).toReal *
      ∏ i : Fin (t - k), vocabSimplexWeight S
        (P (vocabContextAt S k t x (k + i.1) (by omega) (by omega))) (x ⟨k + i.1, by omega⟩) := by
  rw [vocabOrderKSeqWeight_def]; split_ifs; rfl
lemma vocabOrderKSeqWeight_lt {S k t : ℕ} (hkt : t < k) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (x : Fin t → Fin S) :
    vocabOrderKSeqWeight S k ν P t x =
      ∑ u : Fin k → Fin S, if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0 := by
  rw [vocabOrderKSeqWeight_def]; split_ifs with h
  · exact absurd hkt (not_lt.mpr h)
  · rfl
lemma vocabOrderKSeqWeight_nonneg (S k : ℕ) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (t : ℕ) (x : Fin t → Fin S) :
    0 ≤ vocabOrderKSeqWeight S k ν P t x := by
  by_cases hkt : k ≤ t
  · rw [vocabOrderKSeqWeight_ge hkt]
    exact mul_nonneg ENNReal.toReal_nonneg
      (Finset.prod_nonneg fun _ _ ↦ vocabSimplexWeight_nonneg _ _ _)
  · rw [vocabOrderKSeqWeight_lt (lt_of_not_ge hkt)]
    refine Finset.sum_nonneg fun _ _ ↦ ?_; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
lemma vocabOrderKSeqWeight_cast {S k a b : ℕ} (hab : a = b) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (x : Fin b → Fin S) :
    vocabOrderKSeqWeight S k ν P b x =
      vocabOrderKSeqWeight S k ν P a (fun i ↦ x (Fin.cast hab i)) := by subst hab; rfl
lemma vocabOrderKSeqWeight_snoc {S k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (y : Fin t → Fin S) (b : Fin S) :
    vocabOrderKSeqWeight S k ν P (t + 1) (vocabSnocSeq y b) = vocabOrderKSeqWeight S k ν P t y *
      vocabSimplexWeight S (P (vocabLastContext S k t hkt y)) b := by
  rw [vocabOrderKSeqWeight_ge hkt, vocabOrderKSeqWeight_ge (Nat.le_succ_of_le hkt)]
  have hf : vocabFirstContext S k (t + 1) (Nat.le_succ_of_le hkt) (vocabSnocSeq y b) =
      vocabFirstContext S k t hkt y := by
    funext j; rw [vocabFirstContext_apply, vocabFirstContext_apply,
      vocabSnocSeq_val_lt y b (lt_of_lt_of_le j.2 hkt)]
  rw [hf]; let e1 : Fin (t + 1 - k) ≃ Fin ((t - k) + 1) := finCongr (by omega)
  rw [← Equiv.prod_comp e1.symm, Fin.prod_univ_castSucc]
  have hhead : (∏ i : Fin (t - k), vocabSimplexWeight S (P (vocabContextAt S k (t + 1)
        (vocabSnocSeq y b) (k + (e1.symm i.castSucc).1) (by omega) (by omega)))
        (vocabSnocSeq y b ⟨k + (e1.symm i.castSucc).1, by omega⟩)) = ∏ i : Fin (t - k),
      vocabSimplexWeight S (P (vocabContextAt S k t y (k + i.1) (by omega) (by omega)))
        (y ⟨k + i.1, by omega⟩) := Finset.prod_congr rfl fun i _ ↦ by
    have hi1 : (e1.symm i.castSucc).1 = i.1 := by simp [e1]
    rw [show vocabContextAt S k (t + 1) (vocabSnocSeq y b) (k + (e1.symm i.castSucc).1)
        (by omega) (by omega) = vocabContextAt S k t y (k + i.1) (by omega) (by omega) by
      funext j; rw [vocabContextAt_apply, vocabContextAt_apply,
        vocabSnocSeq_val_lt y b (by rw [hi1]; omega)]; exact congrArg y (Fin.ext (by dsimp; omega)),
      vocabSnocSeq_val_lt y b (by rw [hi1]; omega)]
    exact congrArg _ (congrArg y (Fin.ext (by dsimp; omega)))
  have hil : (e1.symm (Fin.last (t - k))).1 = t - k := by simp [e1]
  have hlast_ctx : vocabContextAt S k (t + 1) (vocabSnocSeq y b)
      (k + (e1.symm (Fin.last (t - k))).1) (by omega) (by omega) =
      vocabLastContext S k t hkt y := by
    funext j; rw [vocabContextAt_apply, vocabLastContext_apply,
      vocabSnocSeq_val_lt y b (by rw [hil]; omega)]; exact congrArg y (Fin.ext (by dsimp; omega))
  have hlast_tok : vocabSnocSeq y b ⟨k + (e1.symm (Fin.last (t - k))).1, by omega⟩ = b := by
    rw [vocabSnocSeq_apply]; dsimp only [Fin.val_mk]
    split_ifs <;> first | (exfalso; omega) | rfl
  rw [hhead, hlast_ctx, hlast_tok]; ring
lemma sum_vocabOrderKSeqWeight (S k : ℕ) (hS : 0 < S) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (t : ℕ) :
    ∑ x : Fin t → Fin S, vocabOrderKSeqWeight S k ν P t x = 1 := by
  have hν_fin : ∑ u : Fin k → Fin S, (ν u).toReal = 1 := by
    have hsum := congrArg ENNReal.toReal (by simpa [tsum_fintype] using ν.tsum_coe)
    rwa [ENNReal.toReal_sum (fun u _ ↦ ν.apply_ne_top u), ENNReal.toReal_one] at hsum
  by_cases hkt : k ≤ t
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkt
    induction m with
    | zero =>
      let e0 : (Fin (k + 0) → Fin S) ≃ (Fin k → Fin S) :=
        { toFun := vocabFirstContext S k (k + 0) hkt, invFun := fun u j ↦ u ⟨j.1, by omega⟩
          left_inv := fun _ ↦ funext fun _ ↦ by simp only [vocabFirstContext_apply]
          right_inv := fun _ ↦ funext fun _ ↦ by simp only [vocabFirstContext_apply] }
      rw [← Equiv.sum_comp e0.symm]
      simp_rw [show ∀ u : Fin k → Fin S, vocabOrderKSeqWeight S k ν P (k + 0) (e0.symm u) =
        (ν u).toReal from fun u ↦ by
          have he0 : vocabFirstContext S k (k + 0) hkt (e0.symm u) = u := e0.apply_symm_apply u
          rw [vocabOrderKSeqWeight_ge hkt, he0,
            Finset.prod_eq_one (fun i _ ↦ absurd i.2 (by omega)), mul_one]]
      exact hν_fin
    | succ m ih =>
      have hk1 : k ≤ k + m := by omega
      let es := vocabSnocEquiv S (k + m)
      change ∑ x : Fin ((k + m) + 1) → Fin S, vocabOrderKSeqWeight S k ν P (k + (m + 1)) x = 1
      rw [← Equiv.sum_comp es.symm, Fintype.sum_prod_type]
      simp_rw [show ∀ y b, vocabOrderKSeqWeight S k ν P (k + (m + 1)) (es.symm (y, b)) =
        vocabOrderKSeqWeight S k ν P (k + m) y *
          vocabSimplexWeight S (P (vocabLastContext S k (k + m) hk1 y)) b from
        fun y b ↦ vocabOrderKSeqWeight_snoc hk1 ν P y b,
        ← Finset.mul_sum, vocabSimplexWeight_sum hS, mul_one]; exact ih hk1
  · simp_rw [vocabOrderKSeqWeight_lt (lt_of_not_ge hkt)]; rw [Finset.sum_comm]
    simp_rw [show ∀ u : Fin k → Fin S, (∑ x : Fin t → Fin S,
        if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0) = (ν u).toReal from
      fun u ↦ by
        rw [Finset.sum_eq_single (fun i : Fin t ↦ u ⟨i.1, by omega⟩)]
        · simp
        · intro x _ hx; split_ifs with h
          · exact absurd (funext fun i ↦ (h i).symm) hx
          · rfl
        · intro hm; exact absurd (Finset.mem_univ _) hm]
    exact hν_fin
/-- Finite-horizon sequence `PMF` over `Fin t → Fin S` induced by `ν` and `P`. -/
noncomputable def vocabOrderKSeqPMF (S k : ℕ) (hS : 0 < S) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (t : ℕ) : PMF (Fin t → Fin S) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (vocabOrderKSeqWeight S k ν P t x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ vocabOrderKSeqWeight_nonneg S k ν P t x),
      sum_vocabOrderKSeqWeight S k hS ν P t, ENNReal.ofReal_one])
@[simp] lemma vocabOrderKSeqPMF_apply (S k : ℕ) (hS : 0 < S) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (t : ℕ) (x : Fin t → Fin S) :
    vocabOrderKSeqPMF S k hS ν P t x = ENNReal.ofReal (vocabOrderKSeqWeight S k ν P t x) := by
  simp [vocabOrderKSeqPMF]
lemma vocabOrderKSeqPMF_toMeasure_apply (S k : ℕ) (hS : 0 < S) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (t : ℕ) (x : Fin t → Fin S) :
    (vocabOrderKSeqPMF S k hS ν P t).toMeasure {x} =
      ENNReal.ofReal (vocabOrderKSeqWeight S k ν P t x) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), vocabOrderKSeqPMF_apply]

/-! ### Path-law bridge: `vocabOrderKChainLaw` and `vocabOrderKSeqPMF` -/

private lemma vocabShiftContext_last {S k : ℕ} (hk : 0 < k) (u : Fin k → Fin S) (b : Fin S) :
    vocabShiftContext u b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = b := by
  rw [vocabShiftContext_apply]; exact dite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)
private lemma vocabShiftContext_injective {S k : ℕ} (hk : 0 < k) (u : Fin k → Fin S) :
    Function.Injective (vocabShiftContext u) := fun _ _ h ↦ by
  simpa only [vocabShiftContext_last hk] using congrFun h ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
private lemma vocabOrderKKernel_singleton {S k : ℕ} (hS : 0 < S) (hk : 0 < k)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (u v : Fin k → Fin S) :
    vocabOrderKKernel S k hS P u {v} =
      if v = vocabShiftContext u (v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) then
        vocabRowPMF hS (P u) (v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) else 0 := by
  classical
  rw [vocabOrderKKernel_apply, Measure.map_apply Measurable.of_discrete (measurableSet_singleton v)]
  split_ifs with hv
  · rw [show vocabShiftContext u ⁻¹' {v} = {v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩} from by
        ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hb ↦ vocabShiftContext_injective hk u (hb.trans hv), fun hb ↦ hb ▸ hv.symm⟩,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  · rw [show vocabShiftContext u ⁻¹' {v} = ∅ from by
        ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]; exact fun hb ↦ hv (by rw [← hb, vocabShiftContext_last hk]), measure_empty]
private def vocabProjPrefix (S k : ℕ) (hk : 0 < k) (t : ℕ)
    (w : Fin (t - k + 1) → Fin k → Fin S) (i : Fin t) : Fin S :=
  if hi : i.1 < k then w 0 ⟨i.1, hi⟩
  else w ⟨i.1 - k + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
private def vocabTrajOfPrefix {S k t : ℕ} (hkt : k ≤ t) (x : Fin t → Fin S) :
    Fin (t - k + 1) → Fin k → Fin S := fun i j ↦ x ⟨i.1 + j.1, by omega⟩
private lemma vocabProjPrefix_trajOfPrefix {S k t : ℕ} (hk : 0 < k) (hkt : k ≤ t)
    (x : Fin t → Fin S) : vocabProjPrefix S k hk t (vocabTrajOfPrefix hkt x) = x := by
  funext i; dsimp only [vocabProjPrefix, vocabTrajOfPrefix]
  split_ifs <;> exact congrArg x (Fin.ext (by dsimp; omega))
private lemma vocabTrajOfPrefix_succ {S k t : ℕ} (hkt : k ≤ t) (x : Fin t → Fin S)
    (i : Fin (t - k)) : vocabTrajOfPrefix hkt x i.succ =
      vocabShiftContext (vocabTrajOfPrefix hkt x i.castSucc) (x ⟨k + i.1, by omega⟩) := by
  funext j; rw [vocabShiftContext_apply]; dsimp only [vocabTrajOfPrefix]
  split_ifs <;> exact congrArg x (Fin.ext (by dsimp; omega))
private lemma eq_vocabTrajOfPrefix_of_step {S k t : ℕ} (hk : 0 < k) (hkt : k ≤ t)
    {x : Fin t → Fin S} {w : Fin (t - k + 1) → Fin k → Fin S}
    (hp : vocabProjPrefix S k hk t w = x) (hs : ∀ i : Fin (t - k), w i.succ = vocabShiftContext
      (w i.castSucc) (w i.succ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)) :
    w = vocabTrajOfPrefix hkt x := by
  have hstep : ∀ m (hm : m < t - k + 1), w ⟨m, hm⟩ = vocabTrajOfPrefix hkt x ⟨m, hm⟩ := by
    intro m hm; induction m with
    | zero =>
      funext r
      have hpr : w 0 r = vocabProjPrefix S k hk t w ⟨r.1, by omega⟩ := by
        dsimp only [vocabProjPrefix]; split_ifs with h <;> first | rfl | exact absurd r.2 h
      rw [show (⟨0, hm⟩ : Fin (t - k + 1)) = 0 from rfl, hpr, hp]
      exact congrArg x (Fin.ext (by dsimp; omega))
    | succ m ih =>
      have hm0 : m < t - k + 1 := by omega
      have hwi := hs ⟨m, by omega⟩
      rw [show (⟨m, by omega⟩ : Fin (t - k)).castSucc = ⟨m, hm0⟩ from Fin.ext rfl,
        show (⟨m, by omega⟩ : Fin (t - k)).succ = ⟨m + 1, hm⟩ from Fin.ext rfl, ih hm0] at hwi
      have hp_at := congrFun hp ⟨k + m, by omega⟩
      dsimp only [vocabProjPrefix] at hp_at; split_ifs at hp_at with hlt
      · omega
      · rw [show (⟨k + m - k + 1, by omega⟩ : Fin (t - k + 1)) = ⟨m + 1, hm⟩ from
          Fin.ext (by dsimp; omega)] at hp_at
        rw [hwi, hp_at]; exact (vocabTrajOfPrefix_succ hkt x ⟨m, by omega⟩).symm
  funext i j; exact congrFun (hstep i.1 i.2) j

/-- Pushing `vocabOrderKChainLaw` forward by `vocabExtractPrefix` matches `vocabOrderKSeqPMF`
for all `0 < S`, `0 < k`, and `k ≤ t`. -/
theorem vocabOrderKChainLaw_map_extractPrefix {S k : ℕ} (hS : 0 < S) (hk : 0 < k)
    (ν : PMF (Fin k → Fin S)) (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (t : ℕ) (hkt : k ≤ t) :
    (vocabOrderKChainLaw S k hS ν.toMeasure P).map (vocabExtractPrefix S k hk t) =
      (vocabOrderKSeqPMF S k hS ν P t).toMeasure := by
  classical
  refine Measure.ext_of_singleton fun x ↦ ?_
  let π : (ℕ → Fin k → Fin S) → (Fin (t - k + 1) → Fin k → Fin S) := fun z i ↦ z i.1
  let μ : Measure (Fin (t - k + 1) → Fin k → Fin S) :=
    (TauCeti.Probability.markovChainLaw ν.toMeasure (vocabOrderKKernel S k hS P)).map π
  rw [show vocabExtractPrefix S k hk t = vocabProjPrefix S k hk t ∘ π from by
      ext z i; simp only [Function.comp_apply, vocabExtractPrefix_apply, vocabProjPrefix, π]
      split_ifs <;> rfl,
    ← Measure.map_map Measurable.of_discrete (Measurable.of_eval fun i ↦ measurable_pi_apply i.1),
    vocabOrderKChainLaw_def]
  change (μ.map (vocabProjPrefix S k hk t)) {x} = (vocabOrderKSeqPMF S k hS ν P t).toMeasure {x}
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton x),
    vocabOrderKSeqPMF_toMeasure_apply, show vocabProjPrefix S k hk t ⁻¹' {x} =
      ↑(Finset.univ.filter fun w ↦ vocabProjPrefix S k hk t w = x) from by ext w; simp,
    ← sum_measure_singleton, Finset.sum_filter, Finset.sum_eq_single (vocabTrajOfPrefix hkt x)
      (fun w _ hw ↦ by
        split_ifs with hp
        · have hlaw := TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
            (ν := ν.toMeasure) (κ := vocabOrderKKernel S k hS P) (t - k) w
          change μ {w} = _ at hlaw; rw [hlaw]
          by_cases hs : ∀ i : Fin (t - k), w i.succ = vocabShiftContext (w i.castSucc)
              (w i.succ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
          · exact absurd (eq_vocabTrajOfPrefix_of_step hk hkt hp hs) hw
          · push Not at hs; obtain ⟨i₀, hi₀⟩ := hs
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by
              rw [vocabOrderKKernel_singleton hS hk, ite_eq_right_iff.mpr fun h ↦ absurd h hi₀]),
              mul_zero]
        · rfl)
      (fun hm ↦ absurd (Finset.mem_univ _) hm),
    ite_eq_left_iff.mpr fun h ↦ absurd (vocabProjPrefix_trajOfPrefix hk hkt x) h]
  have hlaw := TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
    (ν := ν.toMeasure) (κ := vocabOrderKKernel S k hS P) (t - k) (vocabTrajOfPrefix hkt x)
  change μ {vocabTrajOfPrefix hkt x} = _ at hlaw; rw [hlaw]
  rw [show vocabTrajOfPrefix hkt x 0 = vocabFirstContext S k t hkt x from by
      funext j; rw [vocabFirstContext_apply]; exact congrArg x (Fin.ext (by dsimp; omega)),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp_rw [show ∀ i : Fin (t - k), vocabOrderKKernel S k hS P (vocabTrajOfPrefix hkt x i.castSucc)
      {vocabTrajOfPrefix hkt x i.succ} = ENNReal.ofReal (vocabSimplexWeight S
      (P (vocabContextAt S k t x (k + i.1) (by omega) (by omega)))
      (x ⟨k + i.1, by omega⟩)) from fun i ↦ by
    have hcast : vocabTrajOfPrefix hkt x i.castSucc =
        vocabContextAt S k t x (k + i.1) (by omega) (by omega) := by
      funext j; rw [vocabContextAt_apply]; exact congrArg x (Fin.ext (by dsimp; omega))
    have hlast : vocabTrajOfPrefix hkt x i.succ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ =
        x ⟨k + i.1, by omega⟩ := congrArg x (Fin.ext (by dsimp; omega))
    rw [vocabOrderKKernel_singleton hS hk, hlast, hcast, ite_eq_left_iff.mpr fun h ↦
      absurd (by rw [← hcast, ← vocabTrajOfPrefix_succ hkt x i]) h, vocabRowPMF_apply]]
  rw [vocabOrderKSeqWeight_ge hkt, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ν.apply_ne_top _),
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ vocabSimplexWeight_nonneg _ _ _)]

/-! ### General recurrent evolution and finite-horizon weight factorizations -/

section Recurrent
variable {State : Type*} {S : ℕ} (h : ℕ → State → Fin S → State)
/-- Run a (possibly time-varying) recurrent map `h : ℕ → State → Fin S → State` from `s₀`. -/
def runVocabRecurrent (s₀ : State) : (t : ℕ) → (Fin t → Fin S) → State
  | 0, _ => s₀
  | t + 1, x => h t (runVocabRecurrent s₀ t (fun i : Fin t ↦ x i.castSucc)) (x (Fin.last t))
@[simp] lemma runVocabRecurrent_zero (s₀ : State) (x : Fin 0 → Fin S) :
    runVocabRecurrent h s₀ 0 x = s₀ := by rfl
@[simp] lemma runVocabRecurrent_succ (s₀ : State) (t : ℕ) (x : Fin (t + 1) → Fin S) :
    runVocabRecurrent h s₀ (t + 1) x =
      h t (runVocabRecurrent h s₀ t (fun i : Fin t ↦ x i.castSucc)) (x (Fin.last t)) := by rfl

/-- Continue running `h` starting at step index `t₀` from state `s` over `n` tokens. -/
def runVocabRecurrentFrom (s : State) (t₀ : ℕ) : (n : ℕ) → (Fin n → Fin S) → State
  | 0, _ => s
  | n + 1, y =>
    h (t₀ + n) (runVocabRecurrentFrom s t₀ n (fun i : Fin n ↦ y i.castSucc)) (y (Fin.last n))
@[simp] lemma runVocabRecurrentFrom_zero (s : State) (t₀ : ℕ) (y : Fin 0 → Fin S) :
    runVocabRecurrentFrom h s t₀ 0 y = s := by rfl
@[simp] lemma runVocabRecurrentFrom_succ (s : State) (t₀ n : ℕ) (y : Fin (n + 1) → Fin S) :
    runVocabRecurrentFrom h s t₀ (n + 1) y = h (t₀ + n)
      (runVocabRecurrentFrom h s t₀ n (fun i : Fin n ↦ y i.castSucc)) (y (Fin.last n)) := by rfl
lemma runVocabRecurrent_cast (s₀ : State) {a b : ℕ} (hab : a = b) (x : Fin b → Fin S) :
    runVocabRecurrent h s₀ b x = runVocabRecurrent h s₀ a (fun i ↦ x (Fin.cast hab i)) := by
  subst hab; rfl
lemma runVocabRecurrent_add (s₀ : State) (t n : ℕ) (x : Fin (t + n) → Fin S) :
    runVocabRecurrent h s₀ (t + n) x = runVocabRecurrentFrom h
      (runVocabRecurrent h s₀ t (fun i : Fin t ↦ x ⟨i.1, by omega⟩))
      t n (fun j : Fin n ↦ x ⟨t + j.1, by omega⟩) := by
  induction n with
  | zero => simp only [Nat.add_zero, runVocabRecurrentFrom_zero]; rfl
  | succ n ih =>
    rw [runVocabRecurrent_cast h s₀ (Nat.add_assoc t n 1) x, runVocabRecurrent_succ,
      runVocabRecurrentFrom_succ]
    have hpre : (fun i : Fin (t + n) ↦ x (Fin.cast (Nat.add_assoc t n 1) i.castSucc)) =
        fun i : Fin (t + n) ↦ x ⟨i.1, by omega⟩ := rfl
    have hlast : x (Fin.cast (Nat.add_assoc t n 1) (Fin.last (t + n))) =
        x ⟨t + n, by omega⟩ := congrArg x (Fin.ext (by simp))
    rw [hpre, ih (fun i : Fin (t + n) ↦ x ⟨i.1, by omega⟩), hlast]; rfl
lemma runVocabRecurrent_appendSeq (s₀ : State) {m n : ℕ} (u : Fin m → Fin S)
    (v : Fin n → Fin S) : runVocabRecurrent h s₀ (m + n) (vocabAppendSeq u v) =
    runVocabRecurrentFrom h (runVocabRecurrent h s₀ m u) m n v := by
  rw [runVocabRecurrent_add, vocabAppendSeq_prefix, vocabAppendSeq_suffix]
end Recurrent

private lemma vocabAppendSeq_snoc_cast {S t m : ℕ} (y : Fin t → Fin S) (z : Fin (m + 1) → Fin S) :
    (fun i : Fin (t + m + 1) ↦ vocabAppendSeq y z (Fin.cast (Nat.add_assoc t m 1) i)) =
      vocabSnocSeq (vocabAppendSeq y (fun i : Fin m ↦ z i.castSucc)) (z (Fin.last m)) := by
  funext idx; simp only [vocabAppendSeq_apply, Fin.val_cast, vocabSnocSeq_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | exact congrArg z (Fin.ext (by dsimp; omega))
lemma vocabOrderKSeqWeight_appendSeq {S k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (y : Fin t → Fin S) :
    ∀ {m : ℕ} (z : Fin m → Fin S), vocabOrderKSeqWeight S k ν P (t + m) (vocabAppendSeq y z) =
      vocabOrderKSeqWeight S k ν P t y * ∏ j : Fin m, vocabSimplexWeight S
        (P (vocabShiftContextN (vocabLastContext S k t hkt y) j.1
          (fun r : Fin j.1 ↦ z ⟨r.1, by omega⟩))) (z j)
  | 0, z => by
    rw [vocabOrderKSeqWeight_cast (Nat.add_zero t), show vocabAppendSeq y z = fun i : Fin (t + 0) ↦
        y (Fin.cast (Nat.add_zero t) i) by
      funext i; simp only [vocabAppendSeq_apply]
      split_ifs with hi <;> first | rfl | exact absurd i.2 hi, Fin.prod_univ_zero, mul_one]
  | m + 1, z => by
    rw [vocabOrderKSeqWeight_cast (Nat.add_assoc t m 1), vocabAppendSeq_snoc_cast,
      vocabOrderKSeqWeight_snoc (by omega : k ≤ t + m),
      vocabOrderKSeqWeight_appendSeq hkt ν P y (fun i : Fin m ↦ z i.castSucc),
      Fin.prod_univ_castSucc, mul_assoc, ← vocabShiftContextN_lastContext hkt y _]; rfl
private lemma sum_vocabOrderKSeqWeight_cast {S k a b : ℕ} (hab : a = b) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (f : (Fin b → Fin S) → ℝ) :
    ∑ x : Fin b → Fin S, vocabOrderKSeqWeight S k ν P b x * f x = ∑ x : Fin a → Fin S,
      vocabOrderKSeqWeight S k ν P a x * f (fun i ↦ x (Fin.cast hab.symm i)) := by subst hab; rfl
lemma sum_vocabOrderKSeqWeight_snoc {S k t : ℕ} (hS : 0 < S) (hkt : k ≤ t)
    (ν : PMF (Fin k → Fin S)) (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (f : (Fin t → Fin S) → ℝ) :
    ∑ x : Fin (t + 1) → Fin S, vocabOrderKSeqWeight S k ν P (t + 1) x * f (fun i ↦ x i.castSucc) =
      ∑ y : Fin t → Fin S, vocabOrderKSeqWeight S k ν P t y * f y := by
  rw [← Equiv.sum_comp (vocabSnocEquiv S t).symm, Fintype.sum_prod_type]
  simp_rw [show ∀ y b, vocabOrderKSeqWeight S k ν P (t + 1) ((vocabSnocEquiv S t).symm (y, b)) *
      f (fun i ↦ (vocabSnocEquiv S t).symm (y, b) i.castSucc) =
    (vocabOrderKSeqWeight S k ν P t y * f y) *
      vocabSimplexWeight S (P (vocabLastContext S k t hkt y)) b from fun y b ↦ by
    have hpre := congrArg Prod.fst ((vocabSnocEquiv S t).apply_symm_apply (y, b))
    dsimp [vocabSnocEquiv] at hpre ⊢; rw [hpre, vocabOrderKSeqWeight_snoc hkt]; ring,
    ← Finset.mul_sum, vocabSimplexWeight_sum hS, mul_one]
lemma sum_vocabOrderKSeqWeight_append_prefix {S k t : ℕ} (hS : 0 < S) (hkt : k ≤ t)
    (ν : PMF (Fin k → Fin S)) (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (f : (Fin t → Fin S) → ℝ) :
    ∀ m : ℕ, ∑ x : Fin (t + m) → Fin S,
        vocabOrderKSeqWeight S k ν P (t + m) x * f (fun i : Fin t ↦ x ⟨i.1, by omega⟩) =
      ∑ y : Fin t → Fin S, vocabOrderKSeqWeight S k ν P t y * f y
  | 0 => Finset.sum_congr rfl fun _ _ ↦ rfl
  | m + 1 => (sum_vocabOrderKSeqWeight_cast (Nat.add_assoc t m 1) ν P _).trans <|
    (sum_vocabOrderKSeqWeight_snoc hS (by omega) ν P
      (fun y : Fin (t + m) → Fin S ↦ f (fun i : Fin t ↦ y ⟨i.1, by omega⟩))).trans
      (sum_vocabOrderKSeqWeight_append_prefix hS hkt ν P f m)
end Papers.arxiv_2502_10178
