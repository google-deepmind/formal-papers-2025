module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan De Gregorio, David Sánchez, Raúl
   Toral, "Information-theoretic analysis of temporal dependence in discrete stochastic
   processes: Application to precipitation predictability", arXiv:2510.11276 (v2),
   https://arxiv.org/abs/2510.11276, DOI: https://doi.org/10.1063/5.0307092. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_11276.Defs

/-!
# Predictability Gain, Entropy Rate, and Memory Characterizations

Main theoretical properties of the predictability gain $\mathcal{G}_u$, cumulative predictability
gain $G(u \to k)$, total predictability gain $G_T$, entropy rate $h$, and asymptotic entropy line
$\mathcal{H}(r)$ for discrete-time strictly stationary processes, formalized under standard Lean
axioms from Juan De Gregorio, David Sánchez, and Raúl Toral, *"Information-theoretic analysis of
temporal dependence in discrete stochastic processes: Application to precipitation predictability"*
(`arXiv:2510.11276v2`).

## Main declarations

- `predictabilityGain_eq_condMutualInfoRVReal`, `predictabilityGain_eq_klDiv`,
  `cumulativePredictabilityGain_succ_eq`: conditional mutual information and Kullback–Leibler
  divergence representations of $\mathcal{G}_u$.
- `predictabilityGain_nonneg`, `blockEntropy_diff_antitone`,
  `predictabilityGain_eq_zero_iff_localNullHyp`,
  `predictabilityGain_eq_zero_iff_not_hasOrderCorrelation`,
  `hasMarkovMemory_iff_forall_predictabilityGain_eq_zero`,
  `hasMarkovMemory_iff_blockEntropy_linear`, `hasMarkovMemory_iff_exists_affine`,
  `hasFiniteMemory_iff_exists_hasMarkovMemory`, `processMemory_eq_sInf_hasMarkovMemory`,
  `processMemory_eq_iff_globalNullHyp`: nonnegativity, monotonicity of first differences $H_{r+1} -
  H_r$, memory-order characterizations, linearity of $H_r$ for $r \ge m$, and sequential
  hypothesis-testing consistency.
- `cumulativePredictabilityGain_eq_sub_diff`,
  `cumulativePredictabilityGain_eq_add_predictabilityGain`,
  `cumulativePredictabilityGain_eq_sum`: additivity and telescoping decomposition of $G(u \to k)$.
- `summable_predictabilityGain`, `tendsto_blockEntropy_diff_entropyRate`,
  `tendsto_blockEntropy_div_entropyRate`, `entropyRate_nonneg`, `entropyRate_le_log_card`,
  `entropyRate_eq_diff_of_hasMarkovMemory`, `totalPredictabilityGain_eq_sub_entropyRate`:
  convergence of block-entropy increments and Cesàro averages to the entropy rate $h$, and
  $G_T = H_1 - h$.
- `totalPredictabilityGain_le_log_card`, `predictabilityGain_le_log_card`: uniform upper bounds
  $G_T \le \ln |\alpha|$ and $0 \le \mathcal{G}_u \le \ln |\alpha|$.
- `asymptoticEntropyLine`, `asymptoticEntropyLine_eq_of_ge`, `asymptoticEntropyLine_unique`,
  `asymptoticEntropyLine_sub_blockEntropy_pred`, `dist_asymptoticEntropyLine_blockEntropy_pred`:
  geometric characterization of $\mathcal{G}_{m-1}$ as vertical and Euclidean distance in the
  $(r, H_r)$ plane between $H_r$ and the asymptotic line $\mathcal{H}(r)$ at $r = m - 1$.

## Source correspondence

Corresponds to Section II (Sections II, II.A, II.B) and Appendix A (`\label{sec:appA}`,
Appendices A.1–A.4, Eqs. (A1)–(A13)) of `main_v1.tex`
(`arXiv:2510.11276v2`):
- Eqs. (5)–(6): `hasMarkovMemory_iff_blockEntropy_linear`, `hasMarkovMemory_iff_exists_affine`,
  `hasFiniteMemory_iff_exists_hasMarkovMemory`, `processMemory_eq_sInf_hasMarkovMemory`.
- Eqs. (7)–(8): `predictabilityGain_eq_condMutualInfoRVReal`, `predictabilityGain_eq_klDiv`,
  `cumulativePredictabilityGain_succ_eq`.
- Proposition 1 (`\label{prop:additive}`, Eqs. (9)–(10), Appendix A.1, Eqs. (A1)–(A5)):
  `cumulativePredictabilityGain_eq_sub_diff`,
  `cumulativePredictabilityGain_eq_add_predictabilityGain`, `cumulativePredictabilityGain_eq_sum`.
- Proposition 2 (`\label{prop:total_pred_gain}`, Eqs. (11)–(12), Appendix A.2, Eqs. (A6)–(A8)):
  `summable_predictabilityGain`, `tendsto_blockEntropy_diff_entropyRate`,
  `tendsto_blockEntropy_div_entropyRate`, `entropyRate_nonneg`, `entropyRate_le_log_card`,
  `entropyRate_eq_diff_of_hasMarkovMemory`, `totalPredictabilityGain_eq_sub_entropyRate`.
- Proposition 3 (`\label{prop:bounded}`, Eq. (13), Appendix A.3, Eq. (A9)):
  `totalPredictabilityGain_le_log_card`, `predictabilityGain_le_log_card`.
- Proposition 4 (`\label{prop:pred_gain_distance}`, Eq. (14), Appendix A.4, Eqs. (A10)–(A13),
  Fig. 2 `\label{fig:example_prop}`): `asymptoticEntropyLine`, `asymptoticEntropyLine_eq_of_ge`,
  `asymptoticEntropyLine_unique`, `asymptoticEntropyLine_sub_blockEntropy_pred`,
  `dist_asymptoticEntropyLine_blockEntropy_pred`.
- Section II.B (Eqs. (15)–(16)): `predictabilityGain_eq_zero_iff_localNullHyp`,
  `predictabilityGain_eq_zero_iff_not_hasOrderCorrelation`,
  `hasMarkovMemory_iff_forall_predictabilityGain_eq_zero`, `processMemory_eq_iff_globalNullHyp`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2510_11276

section ConditionalMutualInfoBridge

private def consBlockEquiv (α : Type*) [MeasurableSpace α] (u : ℕ) :
    α × (Fin u → α) ≃ᵐ (Fin (u + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, fun i ↦ w i.succ)
  left_inv := by
    rintro ⟨x, w⟩
    ext1
    · simp
    · ext i
      simp
  right_inv w := by
    ext i
    refine Fin.cases (by simp) (fun j ↦ by simp) i
  measurable_toFun := Measurable.of_eval fun i ↦
    Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i
  measurable_invFun :=
    (measurable_pi_apply (0 : Fin (u + 1))).prodMk
      (Measurable.of_eval fun i : Fin u ↦ measurable_pi_apply i.succ)

private lemma measurable_snoc (α : Type*) [MeasurableSpace α] (u : ℕ) :
    Measurable (fun p : α × (Fin u → α) ↦ Fin.snoc (α := fun _ ↦ α) p.2 p.1) := by
  refine Measurable.of_eval fun i ↦ ?_
  induction i using Fin.lastCases with
  | last =>
    have h : (fun c : α × (Fin u → α) ↦ Fin.snoc (α := fun _ ↦ α) c.2 c.1 (Fin.last u)) =
        Prod.fst := funext fun c ↦ Fin.snoc_last (α := fun _ ↦ α) c.1 c.2
    rw [h]
    exact measurable_fst
  | cast j =>
    have h : (fun c : α × (Fin u → α) ↦ Fin.snoc (α := fun _ ↦ α) c.2 c.1 j.castSucc) =
        (fun f : Fin u → α ↦ f j) ∘ Prod.snd :=
      funext fun c ↦ Fin.snoc_castSucc (α := fun _ ↦ α) c.1 c.2 j
    rw [h]
    exact (measurable_pi_apply j).comp measurable_snd

private def snocBlockEquiv (α : Type*) [MeasurableSpace α] (u : ℕ) :
    α × (Fin u → α) ≃ᵐ (Fin (u + 1) → α) where
  toFun p := Fin.snoc p.2 p.1
  invFun w := (w (Fin.last u), fun i ↦ w i.castSucc)
  left_inv := by
    rintro ⟨y, w⟩
    ext1
    · simp
    · ext i
      simp
  right_inv w := by
    ext i
    refine Fin.lastCases (by simp) (fun j ↦ by simp) i
  measurable_toFun := measurable_snoc α u
  measurable_invFun :=
    (measurable_pi_apply (Fin.last u)).prodMk
      (Measurable.of_eval fun i : Fin u ↦ measurable_pi_apply i.castSucc)

private def consSnocBlockEquiv (α : Type*) [MeasurableSpace α] (u : ℕ) :
    (α × α) × (Fin u → α) ≃ᵐ (Fin (u + 2) → α) where
  toFun p := Fin.cons p.1.1 (Fin.snoc p.2 p.1.2)
  invFun w := ((w 0, w (Fin.last (u + 1))), fun i ↦ w i.succ.castSucc)
  left_inv := by
    rintro ⟨⟨x, y⟩, w⟩
    ext1
    · ext1
      · simp
      · exact Fin.snoc_last (α := fun _ ↦ α) y w
    · ext i
      exact Fin.snoc_castSucc (α := fun _ ↦ α) y w i
  right_inv w := by
    ext j
    induction j using Fin.cases with
    | zero => simp
    | succ k =>
      induction k using Fin.lastCases with
      | last => simp
      | cast i => simp
  measurable_toFun :=
    (((MeasurableEquiv.prodAssoc).trans
      ((MeasurableEquiv.refl α).prodCongr (snocBlockEquiv α u))).trans
      (consBlockEquiv α (u + 1))).measurable_toFun
  measurable_invFun :=
    ((measurable_pi_apply (0 : Fin (u + 2))).prodMk
      (measurable_pi_apply (Fin.last (u + 1)))).prodMk
      (Measurable.of_eval fun i : Fin u ↦ measurable_pi_apply i.succ.castSucc)

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

omit [MeasurableSpace Ω] in
private lemma consSnocBlockEquiv_comp {X : ℕ → Ω → α} (u : ℕ) :
    (consSnocBlockEquiv α u ∘
        fun ω ↦ ((X 0 ω, X (u + 1) ω), fun i : Fin u ↦ X (i.1 + 1) ω)) =
      fun ω (j : Fin (u + 2)) ↦ X j.1 ω := by
  ext ω j
  induction j using Fin.cases with
  | zero => rfl
  | succ k =>
    induction k using Fin.lastCases with
    | last => simp [consSnocBlockEquiv]
    | cast i => simp [consSnocBlockEquiv]

private lemma shannonEntropyRVReal_prefix [Fintype α]
    {μ : Measure Ω} {X : ℕ → Ω → α} (r : ℕ) :
    InformationTheory.shannonEntropyRVReal (fun ω (i : Fin r) ↦ X i.1 ω) μ =
      blockEntropy μ X r := by
  rw [InformationTheory.shannonEntropyRVReal_def, blockEntropy_def,
    TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]

private lemma shannonEntropyRVReal_shift_one [Fintype α]
    {μ : Measure Ω} {X : ℕ → Ω → α} (hX : IsStationaryProcess X μ) (r : ℕ) :
    InformationTheory.shannonEntropyRVReal (fun ω (i : Fin r) ↦ X (i.1 + 1) ω) μ =
      blockEntropy μ X r := by
  rw [InformationTheory.shannonEntropyRVReal_def, blockEntropy_def,
    ← hX.blockLaw_add_eq_prefixLaw r 1, TauCeti.Probability.blockLaw_def]
  congr 2
  ext ω i
  simp [Nat.add_comm]

private lemma shannonEntropyRVReal_head_tail [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} {X : ℕ → Ω → α} (hX : ∀ n, AEMeasurable (X n) μ) (u : ℕ) :
    InformationTheory.shannonEntropyRVReal
        (fun ω ↦ (X 0 ω, fun i : Fin u ↦ X (i.1 + 1) ω)) μ =
      blockEntropy μ X (u + 1) := by
  have hcomp :
      (consBlockEquiv α u ∘ fun ω ↦ (X 0 ω, fun i : Fin u ↦ X (i.1 + 1) ω)) =
        fun ω (j : Fin (u + 1)) ↦ X j.1 ω := by
    ext ω j
    refine Fin.cases rfl (fun i ↦ rfl) j
  have hae : AEMeasurable (fun ω ↦ (X 0 ω, fun i : Fin u ↦ X (i.1 + 1) ω)) μ :=
    (hX 0).prodMk (AEMeasurable.of_eval fun i ↦ hX (i.1 + 1))
  rw [← InformationTheory.shannonEntropyRVReal_comp_equiv (consBlockEquiv α u) hae,
    hcomp, shannonEntropyRVReal_prefix (u + 1)]

private lemma shannonEntropyRVReal_last_tail [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} {X : ℕ → Ω → α} (hX : IsStationaryProcess X μ) (u : ℕ) :
    InformationTheory.shannonEntropyRVReal
        (fun ω ↦ (X (u + 1) ω, fun i : Fin u ↦ X (i.1 + 1) ω)) μ =
      blockEntropy μ X (u + 1) := by
  have hcomp :
      (snocBlockEquiv α u ∘ fun ω ↦ (X (u + 1) ω, fun i : Fin u ↦ X (i.1 + 1) ω)) =
        fun ω (j : Fin (u + 1)) ↦ X (j.1 + 1) ω := by
    ext ω j
    induction j using Fin.lastCases with
    | last => simp [snocBlockEquiv]
    | cast i => simp [snocBlockEquiv]
  have hae : AEMeasurable (fun ω ↦ (X (u + 1) ω, fun i : Fin u ↦ X (i.1 + 1) ω)) μ :=
    (hX.aemeasurable (u + 1)).prodMk (AEMeasurable.of_eval fun i ↦ hX.aemeasurable (i.1 + 1))
  rw [← InformationTheory.shannonEntropyRVReal_comp_equiv (snocBlockEquiv α u) hae,
    hcomp, shannonEntropyRVReal_shift_one hX (u + 1)]

private lemma shannonEntropyRVReal_head_last_tail [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} {X : ℕ → Ω → α} (hX : ∀ n, AEMeasurable (X n) μ) (u : ℕ) :
    InformationTheory.shannonEntropyRVReal
        (fun ω ↦ ((X 0 ω, X (u + 1) ω), fun i : Fin u ↦ X (i.1 + 1) ω)) μ =
      blockEntropy μ X (u + 2) := by
  have hae : AEMeasurable
      (fun ω ↦ ((X 0 ω, X (u + 1) ω), fun i : Fin u ↦ X (i.1 + 1) ω)) μ :=
    ((hX 0).prodMk (hX (u + 1))).prodMk (AEMeasurable.of_eval fun i ↦ hX (i.1 + 1))
  rw [← InformationTheory.shannonEntropyRVReal_comp_equiv (consSnocBlockEquiv α u) hae,
    consSnocBlockEquiv_comp, shannonEntropyRVReal_prefix (u + 2)]

/-- For a strictly stationary discrete process `X`, the predictability gain `G_u` at lag `u`
equals the conditional mutual information `I(X_0; X_{u+1} | X_1, …, X_u)`. -/
theorem predictabilityGain_eq_condMutualInfoRVReal [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (u : ℕ) :
    predictabilityGain μ X u =
      InformationTheory.condMutualInfoRVReal
        (X 0) (X (u + 1)) (fun ω (i : Fin u) ↦ X (i.1 + 1) ω) μ := by
  rw [InformationTheory.condMutualInfoRVReal_eq_joint
      (U := X 0) (V := X (u + 1)) (W := fun ω (i : Fin u) ↦ X (i.1 + 1) ω)
      (hX.aemeasurable 0) (hX.aemeasurable (u + 1))
      (AEMeasurable.of_eval fun i ↦ hX.aemeasurable (i.1 + 1)),
    shannonEntropyRVReal_head_tail hX.aemeasurable u,
    shannonEntropyRVReal_last_tail hX u,
    shannonEntropyRVReal_head_last_tail hX.aemeasurable u,
    shannonEntropyRVReal_shift_one hX u,
    predictabilityGain_def]
  ring

private lemma blockEntropy_succ_sub_eq_condEntropyRVReal [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (r : ℕ) :
    blockEntropy μ X (r + 1) - blockEntropy μ X r =
      InformationTheory.condEntropyRVReal (X 0) (fun ω (i : Fin r) ↦ X (i.1 + 1) ω) μ := by
  have hchain := InformationTheory.shannonEntropyRVReal_prod_eq_right
    (U := X 0) (V := fun ω (i : Fin r) ↦ X (i.1 + 1) ω)
    (hX.aemeasurable 0) (AEMeasurable.of_eval fun i : Fin r ↦ hX.aemeasurable (i.1 + 1))
  rw [shannonEntropyRVReal_head_tail hX.aemeasurable r,
    shannonEntropyRVReal_shift_one hX r] at hchain
  linarith

private lemma blockEntropy_succ_le_add_zero [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (r : ℕ) :
    blockEntropy μ X r ≤ blockEntropy μ X (r + 1) := by
  have hnn := InformationTheory.condEntropyRVReal_nonneg
    (X 0) (fun ω (i : Fin r) ↦ X (i.1 + 1) ω) μ
  linarith [blockEntropy_succ_sub_eq_condEntropyRVReal hX r]

end ConditionalMutualInfoBridge

section AdditivityAndKLBridge

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

private lemma sum_blockProb_mul_tailBlock [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {m k : ℕ} (hmk : m ≤ k) (f : (Fin m → α) → ℝ) :
    ∑ w : Fin k → α, blockProb μ X k w * f (tailBlock hmk w) =
      ∑ v : Fin m → α, blockProb μ X m v * f v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction d with
  | zero => simp
  | succ d ih =>
    have hcons :
        (∑ w : Fin (m + (d + 1)) → α, blockProb μ X (m + (d + 1)) w * f (tailBlock hmk w)) =
          ∑ p : α × (Fin (m + d) → α),
            blockProb μ X (m + d + 1) (Fin.cons p.1 p.2) *
              f (tailBlock (Nat.le_succ_of_le (Nat.le_add_right m d)) (Fin.cons p.1 p.2)) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + d + 1) ↦ α)) _ _ fun _ ↦ rfl).symm
    rw [hcons, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ w' : Fin (m + d) → α,
        (∑ x : α, blockProb μ X (m + d + 1) (Fin.cons x w') *
          f (tailBlock (Nat.le_succ_of_le (Nat.le_add_right m d)) (Fin.cons x w'))) =
          blockProb μ X (m + d) w' * f (tailBlock (Nat.le_add_right m d) w') := by
      intro w'
      simp_rw [tailBlock_cons (Nat.le_add_right m d) _ w', ← Finset.sum_mul, sum_blockProb_cons hX]
    simp_rw [hinner]
    exact ih (Nat.le_add_right m d)

omit [MeasurableSpace α] in
private lemma sum_snoc_eq_block {T : Type*} [Fintype α] [AddCommMonoid T]
    (k : ℕ) (g : (Fin (k + 1) → α) → T) :
    (∑ w : Fin k → α, ∑ y : α, g (Fin.snoc w y)) = ∑ z : Fin (k + 1) → α, g z := by
  have hsnoc : (∑ z : Fin (k + 1) → α, g z) =
      ∑ p : α × (Fin k → α), g (Fin.snoc p.2 p.1) :=
    (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ α)) _ _ fun _ ↦ rfl).symm
  rw [hsnoc, Fintype.sum_prod_type]
  exact Finset.sum_comm

private lemma cumulative_summand_eq [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {u k : ℕ} (huk : u ≤ k)
    (w : Fin k → α) (y : α) :
    blockProb μ X k w * (condTransProb μ X k w y *
        Real.log (condTransProb μ X k w y / condTransProb μ X u (tailBlock huk w) y)) =
      blockProb μ X (k + 1) (Fin.snoc w y) *
        (Real.log (blockProb μ X (k + 1) (Fin.snoc w y)) -
          Real.log (blockProb μ X k w) -
          Real.log (blockProb μ X (u + 1) (Fin.snoc (tailBlock huk w) y)) +
          Real.log (blockProb μ X u (tailBlock huk w))) := by
  by_cases hwy : blockProb μ X (k + 1) (Fin.snoc w y) = 0
  · have hzero : blockProb μ X k w * condTransProb μ X k w y = 0 :=
      (blockProb_snoc_eq_mul_condTransProb hX.aemeasurable k w y).symm.trans hwy
    rw [← mul_assoc, hzero, hwy, zero_mul, zero_mul]
  · have hwy_pos : 0 < blockProb μ X (k + 1) (Fin.snoc w y) :=
      lt_of_le_of_ne (blockProb_nonneg μ X (k + 1) (Fin.snoc w y)) (Ne.symm hwy)
    have hw_pos : 0 < blockProb μ X k w :=
      lt_of_lt_of_le hwy_pos (blockProb_snoc_le_blockProb hX.aemeasurable k w y)
    have htail_snoc_le : blockProb μ X (k + 1) (Fin.snoc w y) ≤
        blockProb μ X (u + 1) (Fin.snoc (tailBlock huk w) y) := by
      have hle := blockProb_le_blockProb_tailBlock hX (Nat.succ_le_succ huk) (Fin.snoc w y)
      rwa [tailBlock_snoc huk w y] at hle
    have huv_pos : 0 < blockProb μ X (u + 1) (Fin.snoc (tailBlock huk w) y) :=
      lt_of_lt_of_le hwy_pos htail_snoc_le
    have hu_pos : 0 < blockProb μ X u (tailBlock huk w) :=
      lt_of_lt_of_le hw_pos (blockProb_le_blockProb_tailBlock hX huk w)
    rw [condTransProb_def, condTransProb_def,
      Real.log_div (div_pos hwy_pos hw_pos).ne' (div_pos huv_pos hu_pos).ne',
      Real.log_div hwy_pos.ne' hw_pos.ne', Real.log_div huv_pos.ne' hu_pos.ne']
    field_simp
    ring

/-- Telescoping difference representation of cumulative predictability gain: for any `u ≤ k`,
`G(u → k)` equals `(H_{u+1} - H_u) - (H_{k+1} - H_k)`. -/
theorem cumulativePredictabilityGain_eq_sub_diff [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {u k : ℕ} (huk : u ≤ k) :
    cumulativePredictabilityGain μ X u k huk =
      (blockEntropy μ X (u + 1) - blockEntropy μ X u) -
        (blockEntropy μ X (k + 1) - blockEntropy μ X k) := by
  rw [cumulativePredictabilityGain_def]
  simp_rw [Finset.mul_sum, cumulative_summand_eq hX huk]
  have hsplit : ∀ (w : Fin k → α) (y : α),
      blockProb μ X (k + 1) (Fin.snoc w y) *
          (Real.log (blockProb μ X (k + 1) (Fin.snoc w y)) -
            Real.log (blockProb μ X k w) -
            Real.log (blockProb μ X (u + 1) (Fin.snoc (tailBlock huk w) y)) +
            Real.log (blockProb μ X u (tailBlock huk w))) =
        blockProb μ X (k + 1) (Fin.snoc w y) *
            Real.log (blockProb μ X (k + 1) (Fin.snoc w y)) -
          blockProb μ X (k + 1) (Fin.snoc w y) * Real.log (blockProb μ X k w) -
          blockProb μ X (k + 1) (Fin.snoc w y) *
            Real.log (blockProb μ X (u + 1) (Fin.snoc (tailBlock huk w) y)) +
          blockProb μ X (k + 1) (Fin.snoc w y) *
            Real.log (blockProb μ X u (tailBlock huk w)) := by
    intro w y
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ht1 : (∑ w : Fin k → α, ∑ y : α,
      blockProb μ X (k + 1) (Fin.snoc w y) *
        Real.log (blockProb μ X (k + 1) (Fin.snoc w y))) =
      -blockEntropy μ X (k + 1) := by
    rw [sum_snoc_eq_block k fun z ↦ blockProb μ X (k + 1) z * Real.log (blockProb μ X (k + 1) z),
      blockEntropy_eq_sum, neg_neg]
  have ht2 : (∑ w : Fin k → α, ∑ y : α,
      blockProb μ X (k + 1) (Fin.snoc w y) * Real.log (blockProb μ X k w)) =
      -blockEntropy μ X k := by
    simp_rw [← Finset.sum_mul, sum_blockProb_snoc hX.aemeasurable]
    rw [blockEntropy_eq_sum, neg_neg]
  have ht3 : (∑ w : Fin k → α, ∑ y : α,
      blockProb μ X (k + 1) (Fin.snoc w y) *
        Real.log (blockProb μ X (u + 1) (Fin.snoc (tailBlock huk w) y))) =
      -blockEntropy μ X (u + 1) := by
    have hsnoc_tail : ∀ (w : Fin k → α) (y : α),
        Fin.snoc (tailBlock huk w) y = tailBlock (Nat.succ_le_succ huk) (Fin.snoc w y) :=
      fun w y ↦ (tailBlock_snoc huk w y).symm
    simp_rw [hsnoc_tail]
    rw [sum_snoc_eq_block k fun z ↦
        blockProb μ X (k + 1) z *
          Real.log (blockProb μ X (u + 1) (tailBlock (Nat.succ_le_succ huk) z)),
      sum_blockProb_mul_tailBlock hX (Nat.succ_le_succ huk)
        fun v ↦ Real.log (blockProb μ X (u + 1) v),
      blockEntropy_eq_sum, neg_neg]
  have ht4 : (∑ w : Fin k → α, ∑ y : α,
      blockProb μ X (k + 1) (Fin.snoc w y) *
        Real.log (blockProb μ X u (tailBlock huk w))) =
      -blockEntropy μ X u := by
    simp_rw [← Finset.sum_mul, sum_blockProb_snoc hX.aemeasurable]
    rw [sum_blockProb_mul_tailBlock hX huk fun v ↦ Real.log (blockProb μ X u v),
      blockEntropy_eq_sum, neg_neg]
  rw [ht1, ht2, ht3, ht4]
  ring

/-- One-step cumulative predictability gain `G(u → u + 1)` coincides with `G_u`. -/
theorem cumulativePredictabilityGain_succ_eq [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (u : ℕ) :
    cumulativePredictabilityGain μ X u (u + 1) (Nat.le_succ u) = predictabilityGain μ X u := by
  rw [cumulativePredictabilityGain_eq_sub_diff hX (Nat.le_succ u), predictabilityGain_def]
  ring

/-- Kullback–Leibler divergence representation of the predictability gain `G_u`. -/
theorem predictabilityGain_eq_klDiv [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (u : ℕ) :
    predictabilityGain μ X u =
      ∑ w : Fin (u + 1) → α, blockProb μ X (u + 1) w *
        InformationTheory.discreteKLDiv
          (condTransProb μ X (u + 1) w)
          (condTransProb μ X u (tailBlock (Nat.le_succ u) w)) := by
  rw [← cumulativePredictabilityGain_succ_eq hX u,
    cumulativePredictabilityGain_eq_sum_discreteKLDiv]

/-- Recursive decomposition of cumulative predictability gain: for `u < k`,
`G(u → k) = G(u + 1 → k) + G_u`. -/
theorem cumulativePredictabilityGain_eq_add_predictabilityGain
    [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {u k : ℕ} (huk : u < k) :
    cumulativePredictabilityGain μ X u k huk.le =
      cumulativePredictabilityGain μ X (u + 1) k huk + predictabilityGain μ X u := by
  rw [cumulativePredictabilityGain_eq_sub_diff hX huk.le,
    cumulativePredictabilityGain_eq_sub_diff hX huk, predictabilityGain_def]
  ring

private lemma sum_Ico_predictabilityGain (μ : Measure Ω) (X : ℕ → Ω → α) [Fintype α]
    {u k : ℕ} (huk : u ≤ k) :
    ∑ l ∈ Finset.Ico u k, predictabilityGain μ X l =
      (blockEntropy μ X (u + 1) - blockEntropy μ X u) -
        (blockEntropy μ X (k + 1) - blockEntropy μ X k) := by
  induction k, huk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih, predictabilityGain_def]
    ring

/-- Additivity of cumulative predictability gain: for `u < k`,
`G(u → k) = ∑ l ∈ Finset.Ico u k, G_l`. -/
theorem cumulativePredictabilityGain_eq_sum [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {u k : ℕ} (huk : u < k) :
    cumulativePredictabilityGain μ X u k huk.le =
      ∑ l ∈ Finset.Ico u k, predictabilityGain μ X l := by
  rw [cumulativePredictabilityGain_eq_sub_diff hX huk.le,
    sum_Ico_predictabilityGain μ X huk.le]

end AdditivityAndKLBridge

section NonnegativityAndMemoryEquivalence

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- The predictability gain `G_u` is nonnegative for every `u : ℕ`. -/
theorem predictabilityGain_nonneg [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (u : ℕ) :
    0 ≤ predictabilityGain μ X u := by
  rw [predictabilityGain_eq_condMutualInfoRVReal hX u]
  exact InformationTheory.condMutualInfoRVReal_nonneg
    (hX.aemeasurable 0) (hX.aemeasurable (u + 1))
    (AEMeasurable.of_eval fun i : Fin u ↦ hX.aemeasurable (i.1 + 1))

/-- The first discrete differences `r ↦ H_{r+1} - H_r` of block entropy are nonincreasing. -/
theorem blockEntropy_diff_antitone [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    Antitone (fun r ↦ blockEntropy μ X (r + 1) - blockEntropy μ X r) := by
  refine antitone_nat_of_succ_le fun r ↦ ?_
  have hnn := predictabilityGain_nonneg hX r
  rw [predictabilityGain_def] at hnn
  linarith

omit [MeasurableSpace α] in
private lemma tailBlock_succ_cons {u : ℕ} (x : α) (w : Fin u → α) :
    tailBlock (Nat.le_succ u) (Fin.cons x w) = w := by
  rw [tailBlock_cons le_rfl x w, tailBlock_self le_rfl w]

private lemma measureReal_tail_singleton [MeasurableSingletonClass α]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (u : ℕ) (w : Fin u → α) :
    μ.real ((fun ω (i : Fin u) ↦ X (i.1 + 1) ω) ⁻¹' {w}) = blockProb μ X u w := by
  rw [blockProb_def, ← hX.blockLaw_add_eq_prefixLaw u 1, TauCeti.Probability.blockLaw_def,
    Measure.real, Measure.real, Measure.map_apply_of_aemeasurable
      (AEMeasurable.of_eval fun i : Fin u ↦ hX.aemeasurable (1 + i.1))
      (measurableSet_singleton w)]
  congr 2
  ext ω
  simp [Nat.add_comm]

private lemma measureReal_cons_singleton [MeasurableSingletonClass α]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ n, AEMeasurable (X n) μ) (u : ℕ) (x : α) (w : Fin u → α) :
    μ.real ((X 0) ⁻¹' {x} ∩ (fun ω (i : Fin u) ↦ X (i.1 + 1) ω) ⁻¹' {w}) =
      blockProb μ X (u + 1) (Fin.cons x w) := by
  rw [blockProb_def, TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    Measure.real, Measure.real, Measure.map_apply_of_aemeasurable
      (AEMeasurable.of_eval fun j : Fin (u + 1) ↦ hX j.1) (measurableSet_singleton _)]
  congr 2
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun ⟨h0, hw⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · ext j
    refine Fin.cases (by simpa using h0) (fun i ↦ by simpa using congrFun hw i) j
  · simpa using congrFun h 0
  · ext i
    simpa using congrFun h i.succ

private lemma measureReal_snoc_tail_singleton [MeasurableSingletonClass α]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (u : ℕ) (y : α) (w : Fin u → α) :
    μ.real ((X (u + 1)) ⁻¹' {y} ∩ (fun ω (i : Fin u) ↦ X (i.1 + 1) ω) ⁻¹' {w}) =
      blockProb μ X (u + 1) (Fin.snoc w y) := by
  rw [blockProb_def, ← hX.blockLaw_add_eq_prefixLaw (u + 1) 1, TauCeti.Probability.blockLaw_def,
    Measure.real, Measure.real, Measure.map_apply_of_aemeasurable
      (AEMeasurable.of_eval fun j : Fin (u + 1) ↦ hX.aemeasurable (1 + j.1))
      (measurableSet_singleton _)]
  congr 2
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun ⟨hy, hw⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [Nat.add_comm] using hy
    · simpa [Nat.add_comm] using congrFun hw i
  · have hlast := congrFun h (Fin.last u)
    simpa [Nat.add_comm] using hlast
  · ext i
    have hi := congrFun h i.castSucc
    simpa [Nat.add_comm] using hi

private lemma measureReal_cons_snoc_singleton [MeasurableSingletonClass α]
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ n, AEMeasurable (X n) μ) (u : ℕ) (x y : α) (w : Fin u → α) :
    μ.real ((X 0) ⁻¹' {x} ∩
        ((X (u + 1)) ⁻¹' {y} ∩ (fun ω (i : Fin u) ↦ X (i.1 + 1) ω) ⁻¹' {w})) =
      blockProb μ X (u + 2) (Fin.snoc (Fin.cons x w) y) := by
  rw [blockProb_def, TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    Measure.real, Measure.real, Measure.map_apply_of_aemeasurable
      (AEMeasurable.of_eval fun j : Fin (u + 2) ↦ hX j.1) (measurableSet_singleton _)]
  congr 2
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun ⟨h0, hy, hw⟩ ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [Fin.snoc_last, Fin.val_last]
      exact hy
    · rw [Fin.snoc_castSucc, Fin.val_castSucc]
      refine Fin.cases ?_ (fun i ↦ ?_) k
      · exact h0
      · exact congrFun hw i
  · have h0 := congrFun h (0 : Fin (u + 1)).castSucc
    rw [Fin.snoc_castSucc, Fin.cons_zero] at h0
    exact h0
  · have hlast := congrFun h (Fin.last (u + 1))
    rw [Fin.snoc_last, Fin.val_last] at hlast
    exact hlast
  · ext i
    have hi := congrFun h i.succ.castSucc
    rw [Fin.snoc_castSucc, Fin.cons_succ] at hi
    exact hi

/-- Vanishing of `G_u` is equivalent to the local null hypothesis `N_u` of order `u`. -/
theorem predictabilityGain_eq_zero_iff_localNullHyp [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (u : ℕ) :
    predictabilityGain μ X u = 0 ↔ localNullHyp μ X u := by
  rw [predictabilityGain_eq_condMutualInfoRVReal hX u,
    InformationTheory.condMutualInfoRVReal_eq_zero_iff
      (U := X 0) (V := X (u + 1)) (W := fun ω (i : Fin u) ↦ X (i.1 + 1) ω)
      (hX.aemeasurable 0) (hX.aemeasurable (u + 1))
      (AEMeasurable.of_eval fun i : Fin u ↦ hX.aemeasurable (i.1 + 1)),
    localNullHyp_def]
  simp_rw [measureReal_tail_singleton hX u, measureReal_cons_singleton hX.aemeasurable u,
    measureReal_snoc_tail_singleton hX u, measureReal_cons_snoc_singleton hX.aemeasurable u]
  refine ⟨fun h z y ↦ ?_, fun hloc x y w ↦ ?_⟩
  · have hz : z = Fin.cons (z 0) (fun i : Fin u ↦ z i.succ) := by
      ext i
      refine Fin.cases rfl (fun j ↦ rfl) i
    have htail : (fun i : Fin u ↦ z i.succ) = tailBlock (Nat.le_succ u) z := by
      conv_rhs => rw [hz]
      exact (tailBlock_succ_cons (z 0) _).symm
    have hspec := h (z 0) y (fun i : Fin u ↦ z i.succ)
    rwa [← hz, htail] at hspec
  · have hspec := hloc (Fin.cons x w) y
    rwa [tailBlock_succ_cons] at hspec

/-- Vanishing of `G_u` is equivalent to the absence of `(u + 1)`th-order temporal
correlations. -/
theorem predictabilityGain_eq_zero_iff_not_hasOrderCorrelation
    [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (u : ℕ) :
    predictabilityGain μ X u = 0 ↔ ¬ HasOrderCorrelation μ X (u + 1) :=
  (predictabilityGain_eq_zero_iff_localNullHyp hX u).trans
    (localNullHyp_iff_not_hasOrderCorrelation hX u)

/-- A strictly stationary process has Markov memory `m` if and only if `G_u = 0` for all
`u ≥ m`. -/
theorem hasMarkovMemory_iff_forall_predictabilityGain_eq_zero
    [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (m : ℕ) :
    HasMarkovMemory μ X m ↔ ∀ u, m ≤ u → predictabilityGain μ X u = 0 := by
  rw [← globalNullHyp_iff_hasMarkovMemory hX m, globalNullHyp_def]
  exact forall₂_congr fun u _ ↦ (predictabilityGain_eq_zero_iff_localNullHyp hX u).symm

/-- Block-entropy linearity characterization of Markov memory: `X` has memory `m` if and only if
`H_r = H_m + (r - m) * (H_{m+1} - H_m)` for all `r ≥ m`. -/
theorem hasMarkovMemory_iff_blockEntropy_linear [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (m : ℕ) :
    HasMarkovMemory μ X m ↔
      ∀ r, m ≤ r →
        blockEntropy μ X r =
          blockEntropy μ X m +
            ((r - m : ℕ) : ℝ) * (blockEntropy μ X (m + 1) - blockEntropy μ X m) := by
  rw [hasMarkovMemory_iff_forall_predictabilityGain_eq_zero hX m]
  refine ⟨fun hgain r hr ↦ ?_, fun hlin u hu ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hdiff : ∀ j : ℕ,
        blockEntropy μ X (m + j + 1) - blockEntropy μ X (m + j) =
          blockEntropy μ X (m + 1) - blockEntropy μ X m := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        have hg := hgain (m + j) (Nat.le_add_right m j)
        have h1 : m + (j + 1) = m + j + 1 := by omega
        have h2 : m + (j + 1) + 1 = m + j + 2 := by omega
        rw [predictabilityGain_def] at hg
        rw [h2, h1]
        linarith
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : m ≤ m + k := Nat.le_add_right m k
      have hsub1 : ((m + k - m : ℕ) : ℝ) = (k : ℝ) := by simp
      have hsub2 : ((m + (k + 1) - m : ℕ) : ℝ) = (k : ℝ) + 1 := by
        rw [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one]
      have hadd : m + (k + 1) = m + k + 1 := Nat.add_assoc m k 1
      have hd := hdiff k
      have ih' := ih hk_le
      rw [hsub1] at ih'
      rw [hsub2, hadd]
      linarith
  · have h0 := hlin u hu
    have h1 := hlin (u + 1) (Nat.le_succ_of_le hu)
    have h2 := hlin (u + 2) (Nat.le_succ_of_le (Nat.le_succ_of_le hu))
    have hs1 : ((u + 1 - m : ℕ) : ℝ) = ((u - m : ℕ) : ℝ) + 1 := by
      rw [Nat.sub_add_comm hu, Nat.cast_add, Nat.cast_one]
    have hs2 : ((u + 2 - m : ℕ) : ℝ) = ((u - m : ℕ) : ℝ) + 2 := by
      rw [Nat.sub_add_comm hu, Nat.cast_add, Nat.cast_ofNat]
    rw [hs1] at h1
    rw [hs2] at h2
    rw [predictabilityGain_def, h0, h1, h2]
    ring

/-- Affine tail characterization of Markov memory: `X` has memory `m` if and only if there exist
constants `a, b : ℝ` such that `H_r = a * r + b` for all `r ≥ m`. -/
theorem hasMarkovMemory_iff_exists_affine [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (m : ℕ) :
    HasMarkovMemory μ X m ↔
      ∃ a b : ℝ, ∀ r, m ≤ r → blockEntropy μ X r = a * (r : ℝ) + b := by
  refine ⟨fun hm ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · refine ⟨blockEntropy μ X (m + 1) - blockEntropy μ X m,
      blockEntropy μ X m - (m : ℝ) * (blockEntropy μ X (m + 1) - blockEntropy μ X m),
      fun r hr ↦ ?_⟩
    rw [(hasMarkovMemory_iff_blockEntropy_linear hX m).1 hm r hr, Nat.cast_sub hr]
    ring
  · rw [hasMarkovMemory_iff_forall_predictabilityGain_eq_zero hX m]
    intro u hu
    have h0 := hab u hu
    have h1 := hab (u + 1) (Nat.le_succ_of_le hu)
    have h2 := hab (u + 2) (Nat.le_succ_of_le (Nat.le_succ_of_le hu))
    rw [predictabilityGain_def, h0, h1, h2]
    push_cast
    ring

/-- A strictly stationary process has finite memory if and only if it has Markov memory of some
order `m : ℕ`. -/
theorem hasFiniteMemory_iff_exists_hasMarkovMemory [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    HasFiniteMemory μ X ↔ ∃ m : ℕ, HasMarkovMemory μ X m := by
  rw [hasFiniteMemory_def]
  exact exists_congr fun m ↦ (hasMarkovMemory_iff_forall_predictabilityGain_eq_zero hX m).symm

/-- Minimal-memory characterization: for a strictly stationary process, `processMemory μ X` equals
the least `m : ℕ` for which `HasMarkovMemory μ X m` holds. -/
theorem processMemory_eq_sInf_hasMarkovMemory [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    processMemory μ X = sInf {m : ℕ | HasMarkovMemory μ X m} := by
  rw [processMemory_def]
  congr 1
  ext m
  exact (hasMarkovMemory_iff_forall_predictabilityGain_eq_zero hX m).symm

/-- Sequential hypothesis-testing consistency: rejecting `N^(v)` for all `v < m` and accepting
`N^(m)` occurs if and only if `X` has finite memory with intrinsic memory order `m`. -/
theorem processMemory_eq_iff_globalNullHyp [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (m : ℕ) :
    (∀ v < m, ¬ globalNullHyp μ X v) ∧ globalNullHyp μ X m ↔
      HasFiniteMemory μ X ∧ processMemory μ X = m := by
  simp_rw [globalNullHyp_iff_hasMarkovMemory hX]
  rw [hasFiniteMemory_iff_exists_hasMarkovMemory hX, processMemory_eq_sInf_hasMarkovMemory hX]
  refine ⟨fun ⟨hmin, hm⟩ ↦ ⟨⟨m, hm⟩, le_antisymm (Nat.sInf_le hm) ?_⟩,
    fun ⟨hfin, heq⟩ ↦ ⟨fun v hv hmem ↦ ?_,
      heq ▸ Nat.sInf_mem (show {k : ℕ | HasMarkovMemory μ X k}.Nonempty from hfin)⟩⟩
  · refine le_csInf ⟨m, hm⟩ fun v hv ↦ not_lt.1 fun hlt ↦ hmin v hlt hv
  · have hle : sInf {k : ℕ | HasMarkovMemory μ X k} ≤ v := Nat.sInf_le hmem
    omega

end NonnegativityAndMemoryEquivalence

section EntropyRateAndBounds

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

private lemma blockEntropy_eq_sum_range_diff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → α) [Fintype α] (r : ℕ) :
    blockEntropy μ X r =
      ∑ k ∈ Finset.range r, (blockEntropy μ X (k + 1) - blockEntropy μ X k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

private lemma tendsto_cesaro_of_antitone {d : ℕ → ℝ} {L : ℝ}
    (hd_anti : Antitone d) (hd_tendsto : Tendsto d atTop (𝓝 L)) :
    Tendsto (fun r : ℕ ↦ (∑ k ∈ Finset.range r, d k) / (r : ℝ)) atTop (𝓝 L) := by
  have hle_L : ∀ k : ℕ, L ≤ d k := fun k ↦ le_of_tendsto hd_tendsto
    (eventually_atTop.2 ⟨k, fun n hn ↦ hd_anti hn⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_order.1 hd_tendsto).2 (L + ε / 2) (by linarith))
  have hDN : d N < L + ε / 2 := hN N le_rfl
  let C : ℝ := ∑ k ∈ Finset.range N, d k - (N : ℝ) * d N
  have hC_tendsto : Tendsto (fun r : ℕ ↦ C / (r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((tendsto_order.1 hC_tendsto).2 (ε / 2) (by linarith))
  refine ⟨max (max N M) 1, fun r hr ↦ ?_⟩
  have hrN : N ≤ r := (le_max_left N M).trans ((le_max_left _ 1).trans hr)
  have hrM : M ≤ r := (le_max_right N M).trans ((le_max_left _ 1).trans hr)
  have hr1 : 1 ≤ r := (le_max_right _ 1).trans hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr1
  have hlow : L ≤ (∑ k ∈ Finset.range r, d k) / (r : ℝ) := by
    rw [le_div_iff₀ hr_pos]
    calc L * (r : ℝ)
        = ∑ _ ∈ Finset.range r, L := by simp [mul_comm]
      _ ≤ ∑ k ∈ Finset.range r, d k := Finset.sum_le_sum fun k _ ↦ hle_L k
  have hsum_split : ∑ k ∈ Finset.range r, d k ≤ C + (r : ℝ) * d N := by
    rw [← Finset.sum_range_add_sum_Ico d hrN]
    have hico : ∑ k ∈ Finset.Ico N r, d k ≤ ((r : ℝ) - (N : ℝ)) * d N := by
      calc ∑ k ∈ Finset.Ico N r, d k
          ≤ ∑ _ ∈ Finset.Ico N r, d N :=
            Finset.sum_le_sum fun k hk ↦ hd_anti (Finset.mem_Ico.1 hk).1
        _ = ((r - N : ℕ) : ℝ) * d N := by simp
        _ = ((r : ℝ) - (N : ℝ)) * d N := by rw [Nat.cast_sub hrN]
    dsimp [C]
    linarith
  have hhigh : (∑ k ∈ Finset.range r, d k) / (r : ℝ) < L + ε := by
    calc (∑ k ∈ Finset.range r, d k) / (r : ℝ)
        ≤ (C + (r : ℝ) * d N) / (r : ℝ) := div_le_div_of_nonneg_right hsum_split hr_pos.le
      _ = C / (r : ℝ) + d N := by field_simp [hr_pos.ne']
      _ < ε / 2 + (L + ε / 2) := add_lt_add (hM r hrM) hDN
      _ = L + ε := by ring
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_blockEntropy_diff_and_div [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    Tendsto (fun r ↦ blockEntropy μ X (r + 1) - blockEntropy μ X r)
        atTop (𝓝 (entropyRate μ X)) ∧
      Tendsto (fun r : ℕ ↦ blockEntropy μ X r / (r : ℝ)) atTop (𝓝 (entropyRate μ X)) := by
  let d : ℕ → ℝ := fun r ↦ blockEntropy μ X (r + 1) - blockEntropy μ X r
  have hd_anti : Antitone d := blockEntropy_diff_antitone hX
  have hd_bdd : BddBelow (Set.range d) :=
    ⟨0, Set.forall_mem_range.2 fun r ↦ sub_nonneg.2 (blockEntropy_succ_le_add_zero hX r)⟩
  have hd_tendsto : Tendsto d atTop (𝓝 (⨅ r : ℕ, d r)) :=
    tendsto_atTop_ciInf hd_anti hd_bdd
  have hdiv_eq : (fun r : ℕ ↦ blockEntropy μ X r / (r : ℝ)) =
      fun r : ℕ ↦ (∑ k ∈ Finset.range r, d k) / (r : ℝ) :=
    funext fun r ↦ by rw [blockEntropy_eq_sum_range_diff μ X r]
  have hdiv_tendsto :
      Tendsto (fun r : ℕ ↦ blockEntropy μ X r / (r : ℝ)) atTop (𝓝 (⨅ r : ℕ, d r)) := by
    rw [hdiv_eq]
    exact tendsto_cesaro_of_antitone hd_anti hd_tendsto
  have hent_eq : entropyRate μ X = ⨅ r : ℕ, d r := by
    rw [entropyRate_def]
    exact hdiv_tendsto.limUnder_eq
  rw [hent_eq]
  exact ⟨hd_tendsto, hdiv_tendsto⟩

/-- Increment limit of block entropy: the increments `H_{r+1} - H_r` converge to the entropy rate
`h = entropyRate μ X` as `r → ∞`. -/
theorem tendsto_blockEntropy_diff_entropyRate [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    Tendsto (fun r ↦ blockEntropy μ X (r + 1) - blockEntropy μ X r)
      atTop (𝓝 (entropyRate μ X)) :=
  (tendsto_blockEntropy_diff_and_div hX).1

/-- Cesàro limit of block entropy: `H_r / r` converges to `entropyRate μ X` as `r → ∞`. -/
theorem tendsto_blockEntropy_div_entropyRate [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    Tendsto (fun r : ℕ ↦ blockEntropy μ X r / (r : ℝ)) atTop (𝓝 (entropyRate μ X)) :=
  (tendsto_blockEntropy_diff_and_div hX).2

/-- The entropy rate of a strictly stationary process is nonnegative: `0 ≤ h`. -/
theorem entropyRate_nonneg [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    0 ≤ entropyRate μ X := by
  exact ge_of_tendsto (tendsto_blockEntropy_diff_entropyRate hX)
    (Eventually.of_forall fun r ↦ sub_nonneg.2 (blockEntropy_succ_le_add_zero hX r))

/-- The entropy rate of a strictly stationary process is bounded above by `log |α|`. -/
theorem entropyRate_le_log_card [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    entropyRate μ X ≤ Real.log (Fintype.card α) := by
  have hle1 : entropyRate μ X ≤ blockEntropy μ X 1 - blockEntropy μ X 0 :=
    le_of_tendsto (tendsto_blockEntropy_diff_entropyRate hX)
      (Eventually.of_forall fun r ↦ blockEntropy_diff_antitone hX (Nat.zero_le r))
  rw [blockEntropy_zero, sub_zero] at hle1
  have hcard := blockEntropy_le_mul_log_card μ X 1
  rw [Nat.cast_one, one_mul] at hcard
  exact hle1.trans hcard

/-- For a strictly stationary process with Markov memory `m`, the entropy rate equals the constant
increment `H_{m+1} - H_m`. -/
theorem entropyRate_eq_diff_of_hasMarkovMemory [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {m : ℕ} (hm : HasMarkovMemory μ X m) :
    entropyRate μ X = blockEntropy μ X (m + 1) - blockEntropy μ X m := by
  have hev : ∀ᶠ r : ℕ in atTop,
      blockEntropy μ X (r + 1) - blockEntropy μ X r =
        blockEntropy μ X (m + 1) - blockEntropy μ X m := by
    refine eventually_atTop.2 ⟨m, fun r hr ↦ ?_⟩
    have h0 := (hasMarkovMemory_iff_blockEntropy_linear hX m).1 hm r hr
    have h1 := (hasMarkovMemory_iff_blockEntropy_linear hX m).1 hm (r + 1) (Nat.le_succ_of_le hr)
    have hsub : ((r + 1 - m : ℕ) : ℝ) = ((r - m : ℕ) : ℝ) + 1 := by
      rw [Nat.sub_add_comm hr, Nat.cast_add, Nat.cast_one]
    rw [hsub] at h1
    linarith
  exact tendsto_nhds_unique (tendsto_blockEntropy_diff_entropyRate hX)
    (tendsto_const_nhds.congr' (hev.mono fun r hr ↦ hr.symm))

private lemma sum_range_predictabilityGain (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → α) [Fintype α] (n : ℕ) :
    ∑ l ∈ Finset.range n, predictabilityGain μ X l =
      blockEntropy μ X 1 - (blockEntropy μ X (n + 1) - blockEntropy μ X n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, predictabilityGain_def]
    ring

private lemma hasSum_predictabilityGain [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    HasSum (predictabilityGain μ X) (blockEntropy μ X 1 - entropyRate μ X) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (predictabilityGain_nonneg hX)
    (blockEntropy μ X 1 - entropyRate μ X)).2 ?_
  simp_rw [sum_range_predictabilityGain μ X]
  exact tendsto_const_nhds.sub (tendsto_blockEntropy_diff_entropyRate hX)

/-- The sequence `l ↦ G_l` of predictability gains of a strictly stationary process is
summable. -/
theorem summable_predictabilityGain [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    Summable (predictabilityGain μ X) :=
  (hasSum_predictabilityGain hX).summable

/-- Total predictability gain identity: for a strictly stationary process, `G_T = H_1 - h`. -/
theorem totalPredictabilityGain_eq_sub_entropyRate [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    totalPredictabilityGain μ X = blockEntropy μ X 1 - entropyRate μ X := by
  rw [totalPredictabilityGain_def]
  exact (hasSum_predictabilityGain hX).tsum_eq

/-- Upper bound on total predictability gain: `G_T ≤ log |α|`. -/
theorem totalPredictabilityGain_le_log_card [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) :
    totalPredictabilityGain μ X ≤ Real.log (Fintype.card α) := by
  rw [totalPredictabilityGain_eq_sub_entropyRate hX]
  have h1 := blockEntropy_le_mul_log_card μ X 1
  rw [Nat.cast_one, one_mul] at h1
  linarith [entropyRate_nonneg hX]

/-- Uniform bounds on individual predictability gains: for any `u : ℕ`, `0 ≤ G_u ≤ log |α|`. -/
theorem predictabilityGain_le_log_card [Fintype α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) (u : ℕ) :
    0 ≤ predictabilityGain μ X u ∧ predictabilityGain μ X u ≤ Real.log (Fintype.card α) := by
  refine ⟨predictabilityGain_nonneg hX u, ?_⟩
  have hle : predictabilityGain μ X u ≤ totalPredictabilityGain μ X := by
    rw [totalPredictabilityGain_def]
    exact (summable_predictabilityGain hX).le_tsum u
      fun l _ ↦ predictabilityGain_nonneg hX l
  exact hle.trans (totalPredictabilityGain_le_log_card hX)

end EntropyRateAndBounds

section AsymptoticEntropyLine

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype α]

/-- Asymptotic affine line `H(r) = (H_{m+1} - H_m) * r + (H_m - m * (H_{m+1} - H_m))`
extending the linear tail of block entropy for a process with Markov memory `m`. -/
def asymptoticEntropyLine (μ : Measure Ω) (X : ℕ → Ω → α)
    (m : ℕ) (r : ℝ) : ℝ :=
  (blockEntropy μ X (m + 1) - blockEntropy μ X m) * r +
    (blockEntropy μ X m - (m : ℝ) * (blockEntropy μ X (m + 1) - blockEntropy μ X m))

/-- Definitional expansion of `asymptoticEntropyLine`. -/
lemma asymptoticEntropyLine_def (μ : Measure Ω) (X : ℕ → Ω → α)
    (m : ℕ) (r : ℝ) :
    asymptoticEntropyLine μ X m r =
      (blockEntropy μ X (m + 1) - blockEntropy μ X m) * r +
        (blockEntropy μ X m - (m : ℝ) * (blockEntropy μ X (m + 1) - blockEntropy μ X m)) := rfl

/-- For a strictly stationary process with Markov memory `m`, `asymptoticEntropyLine μ X m r`
agrees with `blockEntropy μ X r` for all `r ≥ m`. -/
theorem asymptoticEntropyLine_eq_of_ge [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {m : ℕ} (hm : HasMarkovMemory μ X m)
    (r : ℕ) (hr : m ≤ r) :
    asymptoticEntropyLine μ X m (r : ℝ) = blockEntropy μ X r := by
  rw [asymptoticEntropyLine_def,
    (hasMarkovMemory_iff_blockEntropy_linear hX m).1 hm r hr, Nat.cast_sub hr]
  ring

/-- Uniqueness of the affine tail parameters `(a, b)` matching `blockEntropy μ X r` for all
`r ≥ m`. -/
theorem asymptoticEntropyLine_unique
    {μ : Measure Ω} {X : ℕ → Ω → α} {m : ℕ} {a b : ℝ}
    (h : ∀ r : ℕ, m ≤ r → a * (r : ℝ) + b = blockEntropy μ X r) :
    a = blockEntropy μ X (m + 1) - blockEntropy μ X m ∧
      b = blockEntropy μ X m - (m : ℝ) * (blockEntropy μ X (m + 1) - blockEntropy μ X m) := by
  have hm0 := h m le_rfl
  have hm1 := h (m + 1) (Nat.le_succ m)
  rw [Nat.cast_add, Nat.cast_one] at hm1
  have ha : a = blockEntropy μ X (m + 1) - blockEntropy μ X m := by linarith
  refine ⟨ha, ?_⟩
  rw [ha] at hm0
  linarith

/-- Vertical gap at `r = m - 1`: for a strictly stationary process with Markov memory `m ≥ 1`,
`H(m - 1) - H_{m - 1} = G_{m - 1}`. -/
theorem asymptoticEntropyLine_sub_blockEntropy_pred
    [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {m : ℕ} (hm1 : 1 ≤ m) (hm : HasMarkovMemory μ X m) :
    asymptoticEntropyLine μ X m ((m - 1 : ℕ) : ℝ) - blockEntropy μ X (m - 1) =
      predictabilityGain μ X (m - 1) := by
  have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm1
  have hm1_eq : (m - 1) + 2 = m + 1 := by omega
  have hline_m : blockEntropy μ X m = asymptoticEntropyLine μ X m (m : ℝ) :=
    (asymptoticEntropyLine_eq_of_ge hX hm m le_rfl).symm
  have hline_m1 : blockEntropy μ X (m + 1) = asymptoticEntropyLine μ X m ((m + 1 : ℕ) : ℝ) :=
    (asymptoticEntropyLine_eq_of_ge hX hm (m + 1) (Nat.le_succ m)).symm
  rw [predictabilityGain_def, hm_eq, hm1_eq, hline_m, hline_m1,
    asymptoticEntropyLine_def, asymptoticEntropyLine_def, asymptoticEntropyLine_def,
    Nat.cast_sub hm1, Nat.cast_add, Nat.cast_one]
  ring

/-- Euclidean distance in the `(r, H_r)` plane: for a strictly stationary process with Markov memory
`m ≥ 1`, the Euclidean distance between `(m - 1, H(m - 1))` and `(m - 1, H_{m - 1})` equals
`G_{m - 1}`. -/
theorem dist_asymptoticEntropyLine_blockEntropy_pred
    [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hX : IsStationaryProcess X μ) {m : ℕ} (hm1 : 1 ≤ m) (hm : HasMarkovMemory μ X m) :
    let pLine : EuclideanSpace ℝ (Fin 2) :=
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![((m - 1 : ℕ) : ℝ), asymptoticEntropyLine μ X m ((m - 1 : ℕ) : ℝ)]
    let pEnt : EuclideanSpace ℝ (Fin 2) :=
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![((m - 1 : ℕ) : ℝ), blockEntropy μ X (m - 1)]
    dist pLine pEnt = predictabilityGain μ X (m - 1) := by
  intro pLine pEnt
  have h0 : (pLine - pEnt) 0 = 0 := sub_self _
  have h1 : (pLine - pEnt) 1 = predictabilityGain μ X (m - 1) :=
    asymptoticEntropyLine_sub_blockEntropy_pred hX hm1 hm
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_sq (predictabilityGain_nonneg hX (m - 1))

end AsymptoticEntropyLine

end Papers.arxiv_2510_11276

end

end

