module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Yassir Jedra, Maryam Fazel,
   Sarah Dean, "Finite Sample Identification of Partially Observed Bilinear Dynamical Systems",
   arXiv:2501.07652 (v2), https://arxiv.org/abs/2501.07652. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07652.SystemAndStability
public import Papers.arxiv_2501_07652.CovariateFeatures
public import Papers.arxiv_2501_07652.ConcentrationTools
public import Papers.arxiv_2501_07652.MarkovParameters
import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Multiplier Process, `T = L` Counterexample, and Truncation Bias (`arXiv:2501.07652v2`)

This module formalizes §4.2, §4.3, and Appendix C.2–C.3 of `arXiv:2501.07652v2` under standard
Lean axioms:

* Repaired multiplier process high-probability operator-norm bounds
  (Proposition 1, `prop:multiplier process`, `main.tex:1525–1532, 2165–2192`) via mod-`L` blocking,
  subgaussian block-stacking, disjoint-block independence, and a `1/4`-net covering argument:
  - `measure_norm_multiplierProcessMatrix_le_succ` for all `L ≤ T` with factor `T - L + 1`;
  - `measure_norm_multiplierProcessMatrix_le` for `L < T` with factor `T - L`.
* Genuine-carrier counterexample `exists_multiplierProcessMatrix_counterexample_at_eq` showing
  that the literal `T - L` bound in Proposition 1 (`prop:multiplier process`) fails at `T = L = 1`.
* Truncation bias high-probability operator-norm bound (Proposition 2, `prop:truncation bias`,
  `main.tex:1542–1549, 2194–2231`) via right-factorization `preTruncationBiasMatrix * sys.Cᵀ`,
  backward martingale reindexing, and a `1/4`-net covering argument in
  `measure_norm_truncationBiasMatrix_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2501_07652

open MeasureTheory ProbabilityTheory Metric
open scoped Matrix Matrix.Norms.L2Operator ENNReal NNReal InnerProductSpace RealInnerProductSpace

/-! ### Private Matrix, Measurability, and Log-Bound Helpers -/

private theorem toEuclideanLin_mul_apply {α β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (M : Matrix α β ℝ) (N : Matrix β γ ℝ)
    (x : EuclideanSpace ℝ γ) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  change Matrix.toLpLin 2 2 (M * N) x = Matrix.toLpLin 2 2 M (Matrix.toLpLin 2 2 N x)
  rw [Matrix.toLpLin_mul_same]; rfl

private theorem toEuclideanLin_sum_apply {ι κ τ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    (s : Finset τ) (M : τ → Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) :
    (∑ t ∈ s, M t).toEuclideanLin v = ∑ t ∈ s, (M t).toEuclideanLin v := by
  have := Fintype.ofFinite ι
  ext i; change (Matrix.toLpLin 2 2 (∑ t ∈ s, M t) v).ofLp i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem norm_toEuclideanLin_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := κ)).trans
    LinearMap.toContinuousLinearMap M).le_opNorm v

private theorem real_inner_toEuclideanLin_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪Mᵀ.toEuclideanLin y, x⟫_ℝ := by
  change ∑ i : ι, y.ofLp i * (Matrix.toLpLin 2 2 M x).ofLp i =
    ∑ j : κ, x.ofLp j * (Matrix.toLpLin 2 2 Mᵀ y).ofLp j
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem inner_vecMulVec_toEuclideanLin {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ⟪x, (Matrix.vecMulVec a.ofLp b.ofLp).toEuclideanLin y⟫_ℝ = ⟪x, a⟫_ℝ * ⟪b, y⟫_ℝ := by
  classical
  change ∑ i : ι, (Matrix.toLpLin 2 2 (Matrix.vecMulVec a.ofLp b.ofLp) y).ofLp i * x.ofLp i =
    (∑ i : ι, a.ofLp i * x.ofLp i) * (∑ j : κ, y.ofLp j * b.ofLp j)
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem measurable_pi_of {Ω δ : Type*} (mΩ : MeasurableSpace Ω) {X : δ → Type*}
    [∀ a, MeasurableSpace (X a)] {g : Ω → ∀ a, X a}
    (hg : ∀ a, Measurable[mΩ] fun ω ↦ g ω a) : Measurable[mΩ] g :=
  (@measurable_pi_iff Ω δ X mΩ _ g).mpr hg

private theorem measurable_prod_of {Ω β γ : Type*} (mΩ : MeasurableSpace Ω) [MeasurableSpace β]
    [MeasurableSpace γ] {f : Ω → β} {g : Ω → γ} (hf : Measurable[mΩ] f)
    (hg : Measurable[mΩ] g) : Measurable[mΩ] fun ω ↦ (f ω, g ω) :=
  @Measurable.prodMk Ω mΩ β γ _ _ f g hf hg

private theorem measurable_sum_of {Ω α ι : Type*} (mΩ : MeasurableSpace Ω) [AddCommMonoid α]
    [MeasurableSpace α] [MeasurableAdd₂ α] (s : Finset ι) {f : ι → Ω → α}
    (hf : ∀ i ∈ s, Measurable[mΩ] (f i)) : Measurable[mΩ] fun ω ↦ ∑ i ∈ s, f i ω :=
  @Finset.measurable_sum α ι Ω _ _ _ mΩ f s hf

private theorem measurable_matrix_toEuclideanLin_apply {Ω : Type*} (mΩ : MeasurableSpace Ω)
    {ι κ : Type*} [Fintype κ] [DecidableEq κ] {M : Ω → Matrix ι κ ℝ}
    {v : Ω → EuclideanSpace ℝ κ} (hM : Measurable[mΩ] M) (hv : Measurable[mΩ] v) (j : ι) :
    Measurable[mΩ] fun ω ↦ (M ω).toEuclideanLin (v ω) j := by
  change Measurable[mΩ] fun ω ↦ ∑ k : κ, M ω j k * v ω k
  exact measurable_sum_of mΩ Finset.univ fun k _ ↦
    ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp hM)).mul
      ((PiLp.continuous_apply 2 _ k).measurable.comp hv)

private theorem continuous_matrix_mul_pi {n : ℕ} {β : Type*} [TopologicalSpace β] :
    ∀ {k : ℕ} (f : Fin k → β → Matrix (Fin n) (Fin n) ℝ), (∀ r, Continuous (f r)) →
      Continuous (fun x ↦ (List.ofFn fun r : Fin k ↦ f r x).prod)
  | 0, _, _ => by simp only [List.ofFn_zero, List.prod_nil]; exact continuous_const
  | _ + 1, f, hf => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hf 0).mul (continuous_matrix_mul_pi (fun r ↦ f r.succ) fun r ↦ hf r.succ)

private theorem continuous_stateMatrix {n p m : ℕ} (sys : BilinearDynamics n p m) :
    Continuous sys.stateMatrix := by
  have hfun : sys.stateMatrix = fun u ↦ sys.A₀ + ∑ k : Fin p, u k • sys.A k := by
    ext u i j; rw [sys.stateMatrix_def]
  rw [hfun]
  exact continuous_const.add (continuous_finsetSum Finset.univ fun k _ ↦
    (PiLp.continuous_apply 2 _ k).smul continuous_const)

private theorem reverseWordProd_eq_ofFn_rev {n p m : ℕ} (sys : BilinearDynamics n p m)
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (start len : ℕ) :
    sys.reverseWordProd u start len =
      (List.ofFn fun r : Fin len ↦ sys.stateMatrix (u (start + (Fin.rev r).1))).prod := by
  rw [sys.reverseWordProd_def]; congr 1
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.length_map, List.length_reverse, List.length_range] at hi₁
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range,
    List.getElem_ofFn, Fin.val_rev]
  congr 3; omega

private theorem measurable_reverseWordProd_of {Ω : Type*} (mΩ : MeasurableSpace Ω)
    {n p m : ℕ} (sys : BilinearDynamics n p m) {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {start len : ℕ} (hu : ∀ r : Fin len, Measurable[mΩ] (u (start + (Fin.rev r).1))) :
    Measurable[mΩ] (fun ω ↦ sys.reverseWordProd (fun s ↦ u s ω) start len) := by
  simp_rw [reverseWordProd_eq_ofFn_rev sys]
  have hwin : Continuous (fun v : Fin len → EuclideanSpace ℝ (Fin p) ↦
      (List.ofFn fun r : Fin len ↦ sys.stateMatrix (v (Fin.rev r))).prod) :=
    continuous_matrix_mul_pi _ fun _ ↦ (continuous_stateMatrix sys).comp (continuous_apply _)
  refine hwin.measurable.comp
    (measurable_pi_of mΩ fun r ↦ by simpa [Fin.rev_rev] using hu (Fin.rev r))

private theorem measurable_matrix_transpose_toEuclideanLin_of {Ω : Type*} (mΩ : MeasurableSpace Ω)
    {α κ : Type*} [Fintype α] [DecidableEq α] [Finite κ]
    (M : Ω → Matrix α κ ℝ) (hM : Measurable[mΩ] M) (v : EuclideanSpace ℝ α) :
    Measurable[mΩ] (fun ω ↦ (M ω)ᵀ.toEuclideanLin v) := by
  have := Fintype.ofFinite κ
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_of mΩ fun q ↦ ?_)
  change Measurable[mΩ] (fun ω ↦ ∑ i : α, M ω i q * v i)
  refine measurable_sum_of mΩ Finset.univ fun i _ ↦ ?_
  exact ((measurable_pi_apply q).comp ((measurable_pi_apply i).comp hM)).mul measurable_const

private theorem measurable_covariateVec_of {Ω : Type*} (mΩ : MeasurableSpace Ω) {p : ℕ}
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin p)) {L t : ℕ}
    (hu : ∀ r : Fin (L + 1), Measurable[mΩ] (u (t - r.1))) :
    Measurable[mΩ] (fun ω ↦ covariateVec (fun s ↦ u s ω) L t) := by
  rw [show (fun ω ↦ covariateVec (fun s ↦ u s ω) L t) =
      fun ω ↦ covariateWindowMap p L (fun r ↦ u (t - r.1) ω) from
    funext fun ω ↦ (covariateWindowMap_eq (fun s ↦ u s ω) L t).symm]
  exact (measurable_covariateWindowMap p L).comp (measurable_pi_of mΩ hu)

private theorem measurable_noisePropagationMatrix_of {Ω : Type*} (mΩ : MeasurableSpace Ω)
    {n p m : ℕ} (sys : BilinearDynamics n p m) {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {L t : ℕ} (hu : ∀ r, Measurable[mΩ] (u r)) :
    Measurable[mΩ] (fun ω ↦ sys.noisePropagationMatrix (fun s ↦ u s ω) L t) := by
  refine measurable_pi_of mΩ fun i ↦ measurable_pi_of mΩ fun idx ↦ ?_
  cases idx with
  | inl _ => simp [BilinearDynamics.noisePropagationMatrix_inl, measurable_const]
  | inr lj =>
    rcases lj with ⟨ℓ, j⟩
    simp only [BilinearDynamics.noisePropagationMatrix_inr, Matrix.mul_apply]
    refine measurable_sum_of mΩ Finset.univ fun q _ ↦ measurable_const.mul ?_
    have hrev := measurable_reverseWordProd_of mΩ sys (u := u) (start := t - ℓ.1) (len := ℓ.1)
      fun _ ↦ hu _
    exact (measurable_pi_apply j).comp ((measurable_pi_apply q).comp hrev)

private theorem two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]

private theorem nine_lt_exp_one_cube : (9 : ℝ) < (Real.exp 1) ^ 3 := by
  have h := Real.exp_one_gt_d9; nlinarith [sq_nonneg (Real.exp 1)]

private theorem two_mul_sqrt_two_mul_log_le {c δ N : ℝ} (hc : 1 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : 0 ≤ N) (d : ℕ) {extra : ℝ} (hext : (d : ℝ) ≤ extra) :
    2 * Real.sqrt (2 * N * Real.log (2 * c * (9 : ℝ) ^ d / δ)) ≤
      Real.sqrt 24 * Real.sqrt (N * (Real.log (Real.exp 1 * c / δ) + extra)) := by
  have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have h2_le : 2 * c / δ ≤ Real.exp 1 * c / δ := by gcongr; exact two_lt_exp_one.le
  have h9_le : (9 : ℝ) ^ d ≤ (Real.exp 1) ^ (3 * d) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) nine_lt_exp_one_cube.le d
  have harg : 2 * c * (9 : ℝ) ^ d / δ ≤ (Real.exp 1 * c / δ) * (Real.exp 1) ^ (3 * d) :=
    (show 2 * c * (9 : ℝ) ^ d / δ = (2 * c / δ) * (9 : ℝ) ^ d by ring).trans_le
      (mul_le_mul h2_le h9_le (by positivity) (by positivity))
  have hlog_pos : 0 ≤ Real.log (Real.exp 1 * c / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; nlinarith)
  have hlog : Real.log (2 * c * (9 : ℝ) ^ d / δ) ≤
      3 * (Real.log (Real.exp 1 * c / δ) + extra) := by
    calc Real.log (2 * c * (9 : ℝ) ^ d / δ)
        ≤ Real.log ((Real.exp 1 * c / δ) * (Real.exp 1) ^ (3 * d)) :=
          Real.log_le_log (by positivity) harg
      _ = Real.log (Real.exp 1 * c / δ) + 3 * (d : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
          push_cast; ring
      _ ≤ 3 * (Real.log (Real.exp 1 * c / δ) + extra) := by linarith
  have h26 : (2 : ℝ) * Real.sqrt 6 = Real.sqrt 24 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]; norm_num
  calc 2 * Real.sqrt (2 * N * Real.log (2 * c * (9 : ℝ) ^ d / δ))
      ≤ 2 * (Real.sqrt 6 * Real.sqrt (N * (Real.log (Real.exp 1 * c / δ) + extra))) := by
        gcongr
        exact (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq
          (by ring))).trans_eq (Real.sqrt_mul (by norm_num) _)
    _ = Real.sqrt 24 * Real.sqrt (N * (Real.log (Real.exp 1 * c / δ) + extra)) := by
        rw [← mul_assoc, h26]

private theorem measureReal_biUnion_finset_le {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset α) (f : α → Set Ω) :
    μ.real (⋃ a ∈ s, f a) ≤ ∑ a ∈ s, μ.real (f a) :=
  (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)
    (measure_biUnion_finset_le s f)).trans_eq (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _)

private theorem ae_le_all {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : ℕ → Ω → Prop} : ∀ N : ℕ, (∀ t ≤ N, ∀ᵐ ω ∂μ, P t ω) → ∀ᵐ ω ∂μ, ∀ t ≤ N, P t ω
  | 0, h => (h 0 le_rfl).mono fun _ hω t ht ↦ Nat.eq_zero_of_le_zero ht ▸ hω
  | N + 1, h => by
    filter_upwards [ae_le_all N fun t ht ↦ h t (Nat.le_succ_of_le ht), h (N + 1) le_rfl]
      with ω h1 h2 t ht
    rcases Nat.of_le_succ ht with hle | rfl <;> [exact h1 t hle; exact h2]

private theorem probReal_le_of_compl_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {a b δ : ℝ} (hab : a ≤ b)
    (hgt : μ.real {ω | a < f ω} ≤ δ) :
    1 - δ ≤ μ.real {ω | f ω ≤ b} := by
  have hms : MeasurableSet {ω | a < f ω} := measurableSet_lt measurable_const hf
  have hcompl : 1 - δ ≤ μ.real ({ω | a < f ω}ᶜ) := by rw [probReal_compl_eq_one_sub hms]; linarith
  exact hcompl.trans (measureReal_mono fun _ hω ↦ (not_lt.mp hω).trans hab)

/-! ### Private Disjoint-Block Independence Bridges for Distinct Codomains -/

private def sumFam {ι₁ ι₂ Ω α β : Type*} (u : ι₁ → Ω → α) (w : ι₂ → Ω → β) :
    ι₁ ⊕ ι₂ → Ω → α ⊕ β
  | Sum.inl i => fun ω ↦ Sum.inl (u i ω)
  | Sum.inr j => fun ω ↦ Sum.inr (w j ω)

private theorem measurable_inl_blockSigma {Ω ι₁ ι₂ α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {u : ι₁ → Ω → α} {w : ι₂ → Ω → β} (d : α) {S : Set (ι₁ ⊕ ι₂)}
    {i : ι₁} (hi : Sum.inl i ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (sumFam u w) S] (u i) :=
  (measurable_id.sumElim (measurable_const : Measurable fun _ : β ↦ d)).comp
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := sumFam u w) hi)

private theorem measurable_inr_blockSigma {Ω ι₁ ι₂ α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {u : ι₁ → Ω → α} {w : ι₂ → Ω → β} (d : β) {S : Set (ι₁ ⊕ ι₂)}
    {j : ι₂} (hj : Sum.inr j ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (sumFam u w) S] (w j) :=
  ((measurable_const : Measurable fun _ : α ↦ d).sumElim measurable_id).comp
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := sumFam u w) hj)

private theorem indepFun_blockSigma {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} {Z : ι → Ω → β} (hZ : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    {S T : Set ι} (hST : Disjoint S T) {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    {U : Ω → γ} {V : Ω → δ} (hU : Measurable[TauCeti.Probability.blockSigma Z S] U)
    (hV : Measurable[TauCeti.Probability.blockSigma Z T] V) : IndepFun U V μ :=
  TauCeti.Probability.indepFun_of_measurable_blockSigma
    (hZ.precomp Subtype.val_injective) (fun i _ ↦ hZ_meas i) hST hU hV

private theorem iIndepFun_sumFam {Ω ι₁ ι₂ α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} {u : ι₁ → Ω → α} {w : ι₂ → Ω → β}
    (hu_ind : iIndepFun u μ) (hw_ind : iIndepFun w μ)
    (hind_uw : IndepFun (fun ω i ↦ u i ω) (fun ω j ↦ w j ω) μ) :
    iIndepFun (sumFam u w) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  classical
  let S₁ := S.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
  let S₂ := S.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
  let A : Set (ι₁ → α) :=
    ⋂ s ∈ S₁, (fun f : ι₁ → α ↦ f s) ⁻¹' (Sum.inl ⁻¹' sets (Sum.inl s))
  let B : Set (ι₂ → β) :=
    ⋂ t ∈ S₂, (fun g : ι₂ → β ↦ g t) ⁻¹' (Sum.inr ⁻¹' sets (Sum.inr t))
  have hA_meas : MeasurableSet A := Finset.measurableSet_biInter S₁ fun s hs ↦
    ((hsets (Sum.inl s) (Finset.mem_preimage.mp hs)).preimage measurable_inl).preimage
      (measurable_pi_apply s)
  have hB_meas : MeasurableSet B := Finset.measurableSet_biInter S₂ fun t ht ↦
    ((hsets (Sum.inr t) (Finset.mem_preimage.mp ht)).preimage measurable_inr).preimage
      (measurable_pi_apply t)
  have hA_pre :
      (fun ω s ↦ u s ω) ⁻¹' A = ⋂ s ∈ S₁, sumFam u w (Sum.inl s) ⁻¹' sets (Sum.inl s) := by
    ext ω; simp [A, sumFam]
  have hB_pre :
      (fun ω t ↦ w t ω) ⁻¹' B = ⋂ t ∈ S₂, sumFam u w (Sum.inr t) ⁻¹' sets (Sum.inr t) := by
    ext ω; simp [B, sumFam]
  have hinter : (⋂ i ∈ S, sumFam u w i ⁻¹' sets i) =
      ((fun ω s ↦ u s ω) ⁻¹' A) ∩ ((fun ω t ↦ w t ω) ⁻¹' B) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, hA_pre, hB_pre]
    exact ⟨fun h ↦ ⟨fun s hs ↦ h _ (Finset.mem_preimage.mp hs),
        fun t ht ↦ h _ (Finset.mem_preimage.mp ht)⟩,
      fun ⟨h1, h2⟩ i hi ↦ match i with
        | Sum.inl s => h1 s (Finset.mem_preimage.mpr hi)
        | Sum.inr t => h2 t (Finset.mem_preimage.mpr hi)⟩
  have hmuA : μ ((fun ω s ↦ u s ω) ⁻¹' A) =
      ∏ s ∈ S₁, μ (sumFam u w (Sum.inl s) ⁻¹' sets (Sum.inl s)) := by
    rw [hA_pre]
    exact hu_ind.measure_inter_preimage_eq_mul S₁ (sets := fun s ↦ Sum.inl ⁻¹' sets (Sum.inl s))
      fun s hs ↦ (hsets (Sum.inl s) (Finset.mem_preimage.mp hs)).preimage measurable_inl
  have hmuB : μ ((fun ω t ↦ w t ω) ⁻¹' B) =
      ∏ t ∈ S₂, μ (sumFam u w (Sum.inr t) ⁻¹' sets (Sum.inr t)) := by
    rw [hB_pre]
    exact hw_ind.measure_inter_preimage_eq_mul S₂ (sets := fun t ↦ Sum.inr ⁻¹' sets (Sum.inr t))
      fun t ht ↦ (hsets (Sum.inr t) (Finset.mem_preimage.mp ht)).preimage measurable_inr
  have hprod_split : (∏ s ∈ S₁, μ (sumFam u w (Sum.inl s) ⁻¹' sets (Sum.inl s))) *
        (∏ t ∈ S₂, μ (sumFam u w (Sum.inr t) ⁻¹' sets (Sum.inr t))) =
      ∏ i ∈ S, μ (sumFam u w i ⁻¹' sets i) := by
    let S_inl : Finset (ι₁ ⊕ ι₂) := S₁.map ⟨Sum.inl, Sum.inl_injective⟩
    let S_inr : Finset (ι₁ ⊕ ι₂) := S₂.map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint S_inl S_inr := Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      rcases Finset.mem_map.mp hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨_, _, h⟩; cases h
    have hS_eq : S = S_inl ∪ S_inr := by ext i; cases i <;> simp [S_inl, S_inr, S₁, S₂]
    rw [hS_eq, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]; rfl
  rw [hinter, hind_uw.measure_inter_preimage_eq_mul A B hA_meas hB_meas, hmuA, hmuB, hprod_split]

private theorem iIndepFun_sumFam3 {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : ℕ → Ω → α} {w : ℕ → Ω → β} {z : ℕ → Ω → γ}
    (hw_ind : iIndepFun w μ) (hz_ind : iIndepFun z μ)
    (hind_wz : IndepFun (fun ω t ↦ w t ω) (fun ω t ↦ z t ω) μ)
    (hind_u_wz : IndepFun (fun ω t ↦ u t ω) (fun ω ↦ (fun t ↦ w t ω, fun t ↦ z t ω)) μ) :
    iIndepFun (sumFam (fun (_ : Unit) ω t ↦ u t ω) (sumFam w z)) μ := by
  have hu_unit : iIndepFun (fun (_ : Unit) ω t ↦ u t ω) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _; rcases Finset.eq_empty_or_nonempty S with rfl | ⟨⟨⟩, hne⟩
    · simp
    · rw [show S = {()} from by ext ⟨⟩; simp [hne],
        show (⋂ i ∈ ({()} : Finset Unit), (fun ω t ↦ u t ω) ⁻¹' sets i) =
          (fun ω t ↦ u t ω) ⁻¹' sets () from by
          ext ω; simp only [Set.mem_iInter, Finset.mem_singleton]
          exact ⟨fun h ↦ h () trivial, fun h _ _ ↦ h⟩,
        Finset.prod_singleton]
  have hind_u_zwz : IndepFun (fun ω (_ : Unit) t ↦ u t ω) (fun ω j ↦ sumFam w z j ω) μ := by
    have hφ : Measurable (fun (f : ℕ → α) (_ : Unit) ↦ f) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    have hψ : Measurable (fun (p : (ℕ → β) × (ℕ → γ)) (j : ℕ ⊕ ℕ) ↦
        Sum.elim (fun t ↦ Sum.inl (p.1 t)) (fun t ↦ Sum.inr (p.2 t)) j) :=
      measurable_pi_iff.mpr fun j ↦ match j with
        | Sum.inl t => measurable_inl.comp ((measurable_pi_apply t).comp measurable_fst)
        | Sum.inr t => measurable_inr.comp ((measurable_pi_apply t).comp measurable_snd)
    exact (hind_u_wz.comp hφ hψ).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
      (Filter.Eventually.of_forall fun ω ↦ funext fun j ↦ by cases j <;> rfl)
  exact iIndepFun_sumFam hu_unit (iIndepFun_sumFam hw_ind hz_ind hind_wz) hind_u_zwz

/-! ### 1. Multiplier Process Bounds (`prop:multiplier process`) -/

section MultiplierProcess

private def residueCount (L T : ℕ) (ℓ : Fin L) : ℕ :=
  if ℓ.1 ≤ T - L then (T - L - ℓ.1) / L + 1 else 0

private theorem residueCount_eq_zero {L T : ℕ} {ℓ : Fin L} (h : ¬ ℓ.1 ≤ T - L) :
    residueCount L T ℓ = 0 := ite_eq_right_iff.mpr fun h' ↦ absurd h' h

private theorem residueCount_eq_of_le {L T : ℕ} {ℓ : Fin L} (h : ℓ.1 ≤ T - L) :
    residueCount L T ℓ = (T - L - ℓ.1) / L + 1 := ite_eq_left_iff.mpr fun h' ↦ absurd h h'

private def residueTime (L : ℕ) (ℓ : Fin L) (k : ℕ) : ℕ := L + ℓ.1 + k * L

private def residueEquiv (L T : ℕ) (hL : 1 ≤ L) (hLT : L ≤ T) :
    Fin (T - L + 1) ≃ Σ ℓ : Fin L, Fin (residueCount L T ℓ) where
  toFun d :=
    let ℓ : Fin L := ⟨d.1 % L, Nat.mod_lt d.1 hL⟩
    have hrem : d.1 % L ≤ T - L := (Nat.mod_le d.1 L).trans (Nat.lt_succ_iff.mp d.2)
    have hdiv : d.1 / L < residueCount L T ℓ := by
      rw [residueCount_eq_of_le hrem, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hL]
      have hdm : d.1 / L * L + d.1 % L = d.1 := by rw [mul_comm]; exact Nat.div_add_mod d.1 L
      change d.1 / L * L ≤ T - L - d.1 % L
      omega
    ⟨ℓ, ⟨d.1 / L, hdiv⟩⟩
  invFun p :=
    have hle : p.1.1 ≤ T - L := by
      by_contra h
      exact absurd (lt_of_lt_of_eq p.2.2 (residueCount_eq_zero h)) (Nat.not_lt_zero _)
    have hd : p.1.1 + p.2.1 * L < T - L + 1 := by
      have hk := lt_of_lt_of_eq p.2.2 (residueCount_eq_of_le hle)
      have hmul := (Nat.le_div_iff_mul_le hL).mp (Nat.lt_succ_iff.mp hk)
      omega
    ⟨p.1.1 + p.2.1 * L, hd⟩
  left_inv d := by ext; dsimp only; rw [add_comm, mul_comm, Nat.div_add_mod]
  right_inv p := by
    have h1 : (p.1.1 + p.2.1 * L) % L = p.1.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.2]
    have h2 : (p.1.1 + p.2.1 * L) / L = p.2.1 := by
      rw [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt p.1.2, zero_add]
    refine Sigma.ext (Fin.ext h1)
      ((Fin.heq_ext_iff (congrArg (residueCount L T) (Fin.ext h1))).mpr h2)

private theorem sum_residueCount_eq {L T : ℕ} (hL : 1 ≤ L) (hLT : L ≤ T) :
    (∑ ℓ : Fin L, (residueCount L T ℓ : ℝ)) = (T - L + 1 : ℝ) := by
  have hnat : ∑ ℓ : Fin L, residueCount L T ℓ = T - L + 1 := by
    calc ∑ ℓ : Fin L, residueCount L T ℓ
        = ∑ ℓ : Fin L, Fintype.card (Fin (residueCount L T ℓ)) := by simp
      _ = Fintype.card (Σ ℓ : Fin L, Fin (residueCount L T ℓ)) := (Fintype.card_sigma).symm
      _ = Fintype.card (Fin (T - L + 1)) := Fintype.card_congr (residueEquiv L T hL hLT).symm
      _ = T - L + 1 := Fintype.card_fin _
  have hcast : ((∑ ℓ : Fin L, residueCount L T ℓ : ℕ) : ℝ) = ((T - L + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast; rwa [Nat.cast_sub hLT] at hcast

private theorem sum_Icc_eq_sum_residue {α : Type*} [AddCommMonoid α] (L T : ℕ) (hL : 1 ≤ L)
    (hLT : L ≤ T) (f : ℕ → α) :
    ∑ t ∈ Finset.Icc L T, f t =
      ∑ ℓ : Fin L, ∑ k : Fin (residueCount L T ℓ), f (residueTime L ℓ k.1) := by
  have hIcc : ∑ t ∈ Finset.Icc L T, f t = ∑ d : Fin (T - L + 1), f (L + d.1) := by
    rw [← Finset.Ico_succ_right_eq_Icc L T, show Order.succ T = T + 1 from rfl,
      Finset.sum_Ico_eq_sum_range, show T + 1 - L = T - L + 1 by omega,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ f (L + k))]
  rw [hIcc, ← Equiv.sum_comp (residueEquiv L T hL hLT).symm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  change f (L + (ℓ.1 + k.1 * L)) = f (L + ℓ.1 + k.1 * L); rw [add_assoc]

private theorem cauchy_schwarz_sum_sqrt_residueCount {L T : ℕ} (hL : 1 ≤ L) (hLT : L ≤ T) :
    ∑ ℓ : Fin L, Real.sqrt (residueCount L T ℓ : ℝ) ≤ Real.sqrt (L * (T - L + 1 : ℝ)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin L ↦ (1 : ℝ)) (fun ℓ ↦ Real.sqrt (residueCount L T ℓ : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ ℓ : Fin L, (Real.sqrt (residueCount L T ℓ : ℝ)) ^ 2 = (T - L + 1 : ℝ) := by
    simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)]; exact sum_residueCount_eq hL hLT
  rw [hsq] at hcs; exact Real.le_sqrt_of_sq_le hcs

private theorem measurable_stackedNoiseVec_of {Ω : Type*} (mΩ : MeasurableSpace Ω) {m n : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {z : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {L t : ℕ} (hz : Measurable[mΩ] (z t))
    (hw : ∀ ℓ : Fin L, Measurable[mΩ] (w (t - 1 - ℓ.1))) :
    Measurable[mΩ] (fun ω ↦ stackedNoiseVec (fun s ↦ w s ω) (fun s ↦ z s ω) L t) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_of mΩ fun idx ↦ ?_)
  cases idx with
  | inl i =>
    rw [show (fun ω ↦ (stackedNoiseVec (fun s ↦ w s ω) (fun s ↦ z s ω) L t).ofLp (Sum.inl i)) =
      fun ω ↦ z t ω i from funext fun ω ↦ stackedNoiseVec_inl _ _ _ _ _]
    exact (PiLp.continuous_apply 2 _ i).measurable.comp hz
  | inr lj =>
    rcases lj with ⟨ℓ, j⟩
    rw [show (fun ω ↦
        (stackedNoiseVec (fun s ↦ w s ω) (fun s ↦ z s ω) L t).ofLp (Sum.inr (ℓ, j))) =
      fun ω ↦ w (t - 1 - ℓ.1) ω j from funext fun ω ↦ stackedNoiseVec_inr _ _ _ _ _]
    exact (PiLp.continuous_apply 2 _ j).measurable.comp (hw ℓ)

private theorem measurable_multiplierProcessMatrix {Ω : Type*} [MeasurableSpace Ω] {n p m : ℕ}
    (sys : BilinearDynamics n p m) {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {z : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hu_meas : ∀ s, Measurable (u s)) (hw_meas : ∀ s, Measurable (w s))
    (hz_meas : ∀ s, Measurable (z s)) (L T : ℕ) :
    Measurable (fun ω ↦
      multiplierProcessMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) L T) := by
  refine measurable_pi_of inferInstance fun i ↦ measurable_pi_of inferInstance fun j ↦ ?_
  simp_rw [multiplierProcessMatrix_apply]
  refine Finset.measurable_sum (Finset.Icc L T) fun t _ ↦ ?_
  have hcov :=
    (PiLp.continuous_apply 2 _ i).measurable.comp (measurable_covariateVec u hu_meas L t)
  have hF := measurable_noisePropagationMatrix_of inferInstance sys (u := u) (L := L) (t := t)
    hu_meas
  have hW := measurable_stackedNoiseVec_of inferInstance (L := L) (hz_meas t) fun _ ↦ hw_meas _
  exact hcov.mul (measurable_matrix_toEuclideanLin_apply inferInstance hF hW j)

private theorem isSubgaussianVec_stackedNoiseVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {z : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {c : ℝ≥0} (hw_subG : ∀ t, IsSubgaussianVec (w t) c μ)
    (hz_subG : ∀ t, IsSubgaussianVec (z t) c μ) (hw_ind : iIndepFun w μ)
    (hind_wz : IndepFun (fun ω t ↦ w t ω) (fun ω t ↦ z t ω) μ) {L t : ℕ} (ht : L ≤ t) :
    IsSubgaussianVec (fun ω ↦ stackedNoiseVec (fun s ↦ w s ω) (fun s ↦ z s ω) L t) c μ := by
  have hpack_eq : (fun ω ↦ stackedNoiseVec (fun s ↦ w s ω) (fun s ↦ z s ω) L t) =
      fun ω ↦ WithLp.toLp 2
        (Sum.elim (z t ω).ofLp (fun lj : Fin L × Fin n ↦ w (t - 1 - lj.1.1) ω lj.2)) := by
    ext ω idx; cases idx <;> simp [stackedNoiseVec_inl, stackedNoiseVec_inr]
  rw [hpack_eq]
  have hinj : Function.Injective (fun ℓ : Fin L ↦ t - 1 - ℓ.1) := by
    intro ℓ₁ ℓ₂ h; dsimp only at h; have := ℓ₁.isLt; have := ℓ₂.isLt; ext; omega
  have hind_zw : IndepFun (z t) (fun ω (ℓ : Fin L) ↦ w (t - 1 - ℓ.1) ω) μ :=
    hind_wz.symm.comp (measurable_pi_apply t)
      (measurable_pi_iff.mpr fun (ℓ : Fin L) ↦ measurable_pi_apply (t - 1 - ℓ.1))
  exact isSubgaussianVec_blockStack_of_indepFun (hz_subG t)
    (fun (ℓ : Fin L) ↦ hw_subG (t - 1 - ℓ.1)) hind_zw (hw_ind.precomp hinj)

private theorem multiplier_block_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p m L T : ℕ} (hL : 1 ≤ L) (hLT : L ≤ T)
    (sys : BilinearDynamics n p m) {κ ρ σ δ_blk K₀ : ℝ}
    (hσ : 0 < σ) (hK₀_pos : 0 < K₀) (hδ_blk_pos : 0 < δ_blk) (hδ_blk_lt : δ_blk < 1)
    (hρ0 : 0 < ρ) (h1ρ : 0 < 1 - ρ) (hκ1 : 1 ≤ κ)
    (hstab_raw : sys.IsUniformlyStable (scaledUnitSphere p) κ ρ)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hu_meas : ∀ t, Measurable (u t)) (hw_meas : ∀ t, Measurable (w t))
    (hz_meas : ∀ t, Measurable (z t))
    (hw_subG : ∀ t, IsSubgaussianVec (w t) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hz_subG : ∀ t, IsSubgaussianVec (z t) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hw_ind : iIndepFun w μ)
    (hz_ind : iIndepFun z μ) (hind_wz : IndepFun (fun ω t ↦ w t ω) (fun ω t ↦ z t ω) μ)
    (hind_u_wz : IndepFun (fun ω t ↦ u t ω) (fun ω ↦ (fun t ↦ w t ω, fun t ↦ z t ω)) μ)
    (hae_u : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖u s ω‖ = Real.sqrt p)
    {θ : EuclideanSpace ℝ (CovariateIdx p L)} (hθ_norm : ‖θ‖ = 1)
    {lam : EuclideanSpace ℝ (Fin m)} (hlam_norm : ‖lam‖ = 1)
    (hK₀_eq : K₀ = (1 + ‖sys.C‖) * (κ / (1 - ρ)) * Real.sqrt ((p + 1 : ℝ) ^ (L + 1)))
    (ℓ : Fin L) :
    μ.real {ω | σ * K₀ * Real.sqrt (2 * (residueCount L T ℓ : ℝ) * Real.log (2 / δ_blk)) <
      |∑ k : Fin (residueCount L T ℓ),
        ⟪⟪θ, covariateVec (fun s ↦ u s ω) L (residueTime L ℓ k.1)⟫_ℝ •
            ((sys.noisePropagationMatrix (fun s ↦ u s ω) L
              (residueTime L ℓ k.1))ᵀ.toEuclideanLin lam),
          stackedNoiseVec (fun s ↦ w s ω) (fun s ↦ z s ω) L (residueTime L ℓ k.1)⟫_ℝ|} ≤
      δ_blk := by
  let Z3 := sumFam (fun (_ : Unit) ω t ↦ u t ω) (sumFam w z)
  have hZ3_ind : iIndepFun Z3 μ := iIndepFun_sumFam3 hw_ind hz_ind hind_wz hind_u_wz
  have hZ3_meas : ∀ i, Measurable (Z3 i) := by
    rintro (_ | (t | t))
    · exact measurable_inl.comp (measurable_pi_iff.mpr hu_meas)
    · exact measurable_inr.comp (measurable_inl.comp (hw_meas t))
    · exact measurable_inr.comp (measurable_inr.comp (hz_meas t))
  let Nℓ := residueCount L T ℓ
  let xℓ : Fin Nℓ → Ω → EuclideanSpace ℝ (NoiseIdx m n L) := fun k ω ↦
    ⟪θ, covariateVec (fun s ↦ u s ω) L (residueTime L ℓ k.1)⟫_ℝ •
      ((sys.noisePropagationMatrix (fun s ↦ u s ω) L (residueTime L ℓ k.1))ᵀ.toEuclideanLin lam)
  let ηℓ : Fin Nℓ → Ω → EuclideanSpace ℝ (NoiseIdx m n L) := fun k ω ↦
    stackedNoiseVec (fun s ↦ w s ω) (fun s ↦ z s ω) L (residueTime L ℓ k.1)
  have ht_ge : ∀ k : Fin Nℓ, L ≤ residueTime L ℓ k.1 := fun k ↦ by simp only [residueTime]; omega
  have ht_le : ∀ k : Fin Nℓ, residueTime L ℓ k.1 ≤ T := fun k ↦ by
    by_cases hle : ℓ.1 ≤ T - L
    · have hk := lt_of_lt_of_eq k.2 (residueCount_eq_of_le hle)
      have hmul := (Nat.le_div_iff_mul_le hL).mp (Nat.lt_succ_iff.mp hk)
      simp only [residueTime]; omega
    · exact absurd (lt_of_lt_of_eq k.2 (residueCount_eq_zero hle)) (Nat.not_lt_zero _)
  have hη_subG : ∀ k : Fin Nℓ, IsSubgaussianVec (ηℓ k) ⟨σ ^ 2, sq_nonneg σ⟩ μ := fun k ↦
    isSubgaussianVec_stackedNoiseVec hw_subG hz_subG hw_ind hind_wz (ht_ge k)
  have hη_meas : ∀ k : Fin Nℓ, Measurable (ηℓ k) := fun k ↦
    measurable_stackedNoiseVec_of inferInstance (L := L) (hz_meas _) fun _ ↦ hw_meas _
  have hx_meas : ∀ k : Fin Nℓ, Measurable (xℓ k) := fun k ↦
    ((innerSL ℝ θ).measurable.comp (measurable_covariateVec u hu_meas L _)).smul
      (measurable_matrix_transpose_toEuclideanLin_of inferInstance _
        (measurable_noisePropagationMatrix_of inferInstance sys hu_meas) lam)
  have hx_norm : ∀ k : Fin Nℓ, ∀ᵐ ω ∂μ, ‖xℓ k ω‖ ≤ K₀ := fun k ↦ by
    filter_upwards [hae_u] with ω hω
    let t := residueTime L ℓ k.1
    have hinner_le : |⟪θ, covariateVec (fun s ↦ u s ω) L t⟫_ℝ| ≤
        Real.sqrt ((p + 1 : ℝ) ^ (L + 1)) :=
      (abs_real_inner_le_norm θ _).trans (by
        rw [hθ_norm, one_mul]
        exact norm_covariateVec_le_sqrt_pow fun s _ hs2 ↦ hω s (hs2.trans (ht_le k)))
    have hF_norm := hstab_raw.norm_noisePropagationMatrix_le (u := fun s ↦ u s ω) (L := L)
      (t := t) fun i r _ ↦ mem_scaledUnitSphere_iff.mpr (hω (t - i.1 + r)
        (by have := ht_le k; omega))
    have h1_le : 1 ≤ κ / (1 - ρ) := (one_le_div h1ρ).mpr (by linarith)
    have hF_le : ‖(sys.noisePropagationMatrix (fun s ↦ u s ω) L t)ᵀ.toEuclideanLin lam‖ ≤
        (1 + ‖sys.C‖) * (κ / (1 - ρ)) := by
      refine (norm_toEuclideanLin_le _ lam).trans ?_
      rw [Matrix.l2_opNorm_transpose, hlam_norm, mul_one]
      have heq : κ * ‖sys.C‖ / (1 - ρ) = ‖sys.C‖ * (κ / (1 - ρ)) := by ring
      linarith
    calc ‖xℓ k ω‖
        = |⟪θ, covariateVec (fun s ↦ u s ω) L t⟫_ℝ| *
            ‖(sys.noisePropagationMatrix (fun s ↦ u s ω) L t)ᵀ.toEuclideanLin lam‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Real.sqrt ((p + 1 : ℝ) ^ (L + 1)) * ((1 + ‖sys.C‖) * (κ / (1 - ρ))) :=
          mul_le_mul hinner_le hF_le (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = K₀ := by rw [hK₀_eq]; ring
  have hind_step : ∀ k : Fin Nℓ, IndepFun (fun ω ↦
      (fun j : {j : Fin Nℓ // j ≤ k} ↦ xℓ j.1 ω,
       fun j : {j : Fin Nℓ // j < k} ↦ ηℓ j.1 ω)) (ηℓ k) μ := fun k ↦ by
    let t_k := residueTime L ℓ k.1
    let S₁ : Set (Unit ⊕ (ℕ ⊕ ℕ)) := {Sum.inl ()} ∪
      {i | ∃ s : ℕ, (s < t_k - L ∧ i = Sum.inr (Sum.inl s)) ∨
        (s ≤ t_k - L ∧ i = Sum.inr (Sum.inr s))}
    let S₂ : Set (Unit ⊕ (ℕ ⊕ ℕ)) :=
      {i | (∃ s : ℕ, t_k - L ≤ s ∧ s < t_k ∧ i = Sum.inr (Sum.inl s)) ∨
        i = Sum.inr (Sum.inr t_k)}
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
      rcases hi₁ with rfl | ⟨s₁, ⟨hs₁, rfl⟩ | ⟨hs₁, rfl⟩⟩
      · rcases hi₂ with ⟨_, _, _, h⟩ | h <;> cases h
      · rcases hi₂ with ⟨_, hs₂, _, h⟩ | h <;> cases h; omega
      · rcases hi₂ with ⟨_, _, _, h⟩ | h <;> cases h; have := ht_ge k; omega
    have hw_m {S : Set (Unit ⊕ (ℕ ⊕ ℕ))} {s : ℕ} (hs : Sum.inr (Sum.inl s) ∈ S) :
        Measurable[TauCeti.Probability.blockSigma Z3 S] (w s) :=
      ((measurable_const : Measurable fun _ : ℕ → EuclideanSpace ℝ (Fin p) ↦
          (0 : EuclideanSpace ℝ (Fin n))).sumElim
        (measurable_id.sumElim (measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin m) ↦
          (0 : EuclideanSpace ℝ (Fin n))))).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z3) hs)
    have hz_m {S : Set (Unit ⊕ (ℕ ⊕ ℕ))} {s : ℕ} (hs : Sum.inr (Sum.inr s) ∈ S) :
        Measurable[TauCeti.Probability.blockSigma Z3 S] (z s) :=
      ((measurable_const : Measurable fun _ : ℕ → EuclideanSpace ℝ (Fin p) ↦
          (0 : EuclideanSpace ℝ (Fin m))).sumElim
        ((measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin n) ↦
          (0 : EuclideanSpace ℝ (Fin m))).sumElim measurable_id)).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z3) hs)
    have hu_m : ∀ s : ℕ, Measurable[TauCeti.Probability.blockSigma Z3 S₁] (u s) := fun s ↦
      (measurable_pi_apply s).comp (measurable_inl_blockSigma (u := fun (_ : Unit) ω t ↦ u t ω)
        (w := sumFam w z) (fun _ ↦ 0)
        (Set.mem_union_left _ (Set.mem_singleton (Sum.inl ()))))
    have hU_meas : Measurable[TauCeti.Probability.blockSigma Z3 S₁] (fun ω ↦
        (fun j : {j : Fin Nℓ // j ≤ k} ↦ xℓ j.1 ω,
         fun j : {j : Fin Nℓ // j < k} ↦ ηℓ j.1 ω)) := by
      refine measurable_prod_of _ (measurable_pi_of _ fun j ↦ ?_) (measurable_pi_of _ fun j ↦ ?_)
      · exact ((innerSL ℝ θ).measurable.comp (measurable_covariateVec_of _ u fun _ ↦ hu_m _)).smul
          (measurable_matrix_transpose_toEuclideanLin_of _ _
            (measurable_noisePropagationMatrix_of _ sys hu_m) lam)
      · let t_j := residueTime L ℓ j.1.1
        have hmul : j.1.1 * L + L ≤ k.1 * L := by nlinarith [show j.1.1 + 1 ≤ k.1 from j.2]
        have htj_le : t_j ≤ t_k - L := by simp only [t_j, t_k, residueTime]; omega
        refine measurable_stackedNoiseVec_of _ (L := L)
          (hz_m (Set.mem_union_right _ ⟨t_j, Or.inr ⟨htj_le, rfl⟩⟩))
          fun l' ↦ hw_m (Set.mem_union_right _
            ⟨t_j - 1 - l'.1, Or.inl ⟨by have := ht_ge j.1; omega, rfl⟩⟩)
    have hV_meas : Measurable[TauCeti.Probability.blockSigma Z3 S₂] (ηℓ k) :=
      measurable_stackedNoiseVec_of _ (L := L) (hz_m (Or.inr rfl)) fun l' ↦
        hw_m (Or.inl ⟨t_k - 1 - l'.1, by have := ht_ge k; omega, by have := ht_ge k; omega, rfl⟩)
    exact indepFun_blockSigma hZ3_ind hZ3_meas hdisj hU_meas hV_meas
  exact measure_abs_sum_inner_gt_le_of_indep_isSubgaussianVec hσ.le hK₀_pos.le
    hη_subG hη_meas hx_meas hx_norm hind_step hδ_blk_pos hδ_blk_lt

private theorem measure_norm_multiplierProcessMatrix_sqrt24_le_succ
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p m L T : ℕ} (hL : 1 ≤ L) (hLT : L ≤ T)
    (sys : BilinearDynamics n p m) {κ ρ σ δ : ℝ}
    (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hstab : sys.IsSphereUniformlyStable κ ρ)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hu_meas : ∀ t, Measurable (u t))
    (hw_meas : ∀ t, Measurable (w t))
    (hz_meas : ∀ t, Measurable (z t))
    (hu_law : ∀ t, HasLaw (u t) (uniformScaledSphereMeasure p) μ)
    (hw_subG : ∀ t, IsSubgaussianVec (w t) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hz_subG : ∀ t, IsSubgaussianVec (z t) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hw_ind : iIndepFun w μ)
    (hz_ind : iIndepFun z μ)
    (hind_wz : IndepFun (fun ω t ↦ w t ω) (fun ω t ↦ z t ω) μ)
    (hind_u_wz : IndepFun (fun ω t ↦ u t ω) (fun ω ↦ (fun t ↦ w t ω, fun t ↦ z t ω)) μ) :
    1 - δ ≤ μ.real {ω |
      ‖multiplierProcessMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω)
          (fun s ↦ z s ω) L T‖ ≤
        (Real.sqrt 24 * (1 + ‖sys.C‖) * σ) * (κ / (1 - ρ)) *
          Real.sqrt (L * (T - L + 1 : ℝ) * (p + 1 : ℝ) ^ (L + 1) *
            (Real.log (Real.exp 1 * L / δ) + m + n * L + (p + 1 : ℝ) ^ (L + 1)))} := by
  have hstab_raw : sys.IsUniformlyStable (scaledUnitSphere p) κ ρ :=
    (BilinearDynamics.isSphereUniformlyStable_iff sys κ ρ).mp hstab
  rw [BilinearDynamics.isSphereUniformlyStable_iff,
    BilinearDynamics.isUniformlyStable_iff] at hstab
  obtain ⟨hκ, hρ0, hρ1, _, _⟩ := hstab
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  let d_u : ℕ := covariateDim p L
  let δ_net : ℝ := δ / (9 : ℝ) ^ (d_u + m)
  let δ_blk : ℝ := δ_net / (L : ℝ)
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  have hL_ge1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpow9_ge : (1 : ℝ) ≤ (9 : ℝ) ^ (d_u + m) := one_le_pow₀ (by norm_num)
  have hδ_net_pos : 0 < δ_net := div_pos hδ0 (by positivity)
  have hδ_net_lt : δ_net < 1 := (div_le_self hδ0.le hpow9_ge).trans_lt hδ1
  have hδ_blk_pos : 0 < δ_blk := div_pos hδ_net_pos hL_pos
  have hδ_blk_lt : δ_blk < 1 := (div_le_self hδ_net_pos.le hL_ge1).trans_lt hδ_net_lt
  let K₀ : ℝ := (1 + ‖sys.C‖) * (κ / (1 - ρ)) * Real.sqrt ((p + 1 : ℝ) ^ (L + 1))
  have hK₀_pos : 0 < K₀ := by positivity
  let r : ℝ := σ * K₀ * Real.sqrt (2 * L * (T - L + 1 : ℝ) * Real.log (2 / δ_blk))
  have hlog_blk_pos : 0 < Real.log (2 / δ_blk) :=
    Real.log_pos (by rw [one_lt_div hδ_blk_pos]; linarith)
  have hTL_pos : (0 : ℝ) < T - L + 1 := by
    have : (L : ℝ) ≤ T := by exact_mod_cast hLT
    linarith
  have hr_pos : 0 < r := by positivity
  have hae_u : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖u s ω‖ = Real.sqrt p :=
    ae_le_all T fun s _ ↦ ae_norm_eq_sqrt_of_hasLaw_uniformScaledSphere (hu_law s)
  let W : Ω → Matrix (CovariateIdx p L) (Fin m) ℝ := fun ω ↦
    multiplierProcessMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) L T
  have htail : ∀ θ ∈ sphere (0 : EuclideanSpace ℝ (CovariateIdx p L)) 1,
      ∀ lam ∈ sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      μ.real {ω | r < ⟪θ, (W ω).toEuclideanLin lam⟫_ℝ} ≤ δ_net := by
    intro θ hθ lam hlam
    have hθ_norm : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.mp hθ
    have hlam_norm : ‖lam‖ = 1 := mem_sphere_zero_iff_norm.mp hlam
    let η : ℕ → Ω → EuclideanSpace ℝ (NoiseIdx m n L) := fun t ω ↦
      stackedNoiseVec (fun s ↦ w s ω) (fun s ↦ z s ω) L t
    let x : ℕ → Ω → EuclideanSpace ℝ (NoiseIdx m n L) := fun t ω ↦
      ⟪θ, covariateVec (fun s ↦ u s ω) L t⟫_ℝ •
        ((sys.noisePropagationMatrix (fun s ↦ u s ω) L t)ᵀ.toEuclideanLin lam)
    have hinner_eq : ∀ ω, ⟪θ, (W ω).toEuclideanLin lam⟫_ℝ =
        ∑ ℓ : Fin L, ∑ k : Fin (residueCount L T ℓ),
          ⟪x (residueTime L ℓ k.1) ω, η (residueTime L ℓ k.1) ω⟫_ℝ := fun ω ↦ by
      rw [← sum_Icc_eq_sum_residue L T hL hLT fun t ↦ ⟪x t ω, η t ω⟫_ℝ]
      simp only [W, multiplierProcessMatrix_def]
      rw [toEuclideanLin_sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [inner_vecMulVec_toEuclideanLin, real_inner_toEuclideanLin_left, real_inner_smul_left]
    have hblk_tail := multiplier_block_tail hL hLT sys hσ hK₀_pos hδ_blk_pos hδ_blk_lt hρ0 h1ρ hκ
      hstab_raw hu_meas hw_meas hz_meas hw_subG hz_subG hw_ind hz_ind hind_wz hind_u_wz hae_u
      hθ_norm hlam_norm rfl
    have hcov : {ω | r < ⟪θ, (W ω).toEuclideanLin lam⟫_ℝ} ⊆
        ⋃ ℓ ∈ (Finset.univ : Finset (Fin L)),
          {ω | σ * K₀ * Real.sqrt (2 * (residueCount L T ℓ : ℝ) * Real.log (2 / δ_blk)) <
            |∑ k : Fin (residueCount L T ℓ),
              ⟪x (residueTime L ℓ k.1) ω, η (residueTime L ℓ k.1) ω⟫_ℝ|} := by
      intro ω hω; change r < ⟪θ, (W ω).toEuclideanLin lam⟫_ℝ at hω
      by_contra hnot
      simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
      have hterm (ℓ : Fin L) :
          σ * K₀ * Real.sqrt (2 * (residueCount L T ℓ : ℝ) * Real.log (2 / δ_blk)) =
            (σ * K₀ * Real.sqrt (2 * Real.log (2 / δ_blk))) *
              Real.sqrt (residueCount L T ℓ : ℝ) := by
        rw [show 2 * (residueCount L T ℓ : ℝ) * Real.log (2 / δ_blk) =
            (2 * Real.log (2 / δ_blk)) * (residueCount L T ℓ : ℝ) by ring,
          Real.sqrt_mul (by positivity)]; ring
      have hle_sum : ⟪θ, (W ω).toEuclideanLin lam⟫_ℝ ≤ r := by
        calc ⟪θ, (W ω).toEuclideanLin lam⟫_ℝ
            ≤ ∑ ℓ : Fin L, σ * K₀ * Real.sqrt (2 * (residueCount L T ℓ : ℝ) *
                Real.log (2 / δ_blk)) := by
              rw [hinner_eq ω]
              exact (Finset.sum_le_sum fun ℓ _ ↦ le_abs_self _).trans
                (Finset.sum_le_sum fun ℓ _ ↦ hnot ℓ trivial)
          _ = (σ * K₀ * Real.sqrt (2 * Real.log (2 / δ_blk))) *
                ∑ ℓ : Fin L, Real.sqrt (residueCount L T ℓ : ℝ) := by
              simp_rw [hterm, ← Finset.mul_sum]
          _ ≤ (σ * K₀ * Real.sqrt (2 * Real.log (2 / δ_blk))) *
                Real.sqrt (L * (T - L + 1 : ℝ)) :=
              mul_le_mul_of_nonneg_left (cauchy_schwarz_sum_sqrt_residueCount hL hLT)
                (by positivity)
          _ = r := by rw [mul_assoc (σ * K₀), ← Real.sqrt_mul (by positivity)]; congr 2; ring
      linarith
    calc μ.real {ω | r < ⟪θ, (W ω).toEuclideanLin lam⟫_ℝ}
        ≤ μ.real (⋃ ℓ ∈ (Finset.univ : Finset (Fin L)), _) :=
          measureReal_mono hcov (measure_ne_top μ _)
      _ ≤ ∑ ℓ ∈ (Finset.univ : Finset (Fin L)), _ :=
          measureReal_biUnion_finset_le Finset.univ _
      _ ≤ ∑ _ℓ : Fin L, δ_blk := Finset.sum_le_sum fun ℓ _ ↦ hblk_tail ℓ
      _ = δ_net := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ_blk]
          field_simp [hL_pos.ne']
  have hnet : μ.real {ω | 2 * r < ‖W ω‖} ≤ δ := by
    have h := measure_opNorm_gt_two_mul_le_nine_pow W hr_pos hδ_net_pos.le htail
    rw [card_covariateIdx, Fintype.card_fin] at h
    refine h.trans_eq ?_; change (9 : ℝ) ^ (d_u + m) * (δ / (9 : ℝ) ^ (d_u + m)) = δ; field_simp
  have h2r_le : 2 * r ≤ (Real.sqrt 24 * (1 + ‖sys.C‖) * σ) * (κ / (1 - ρ)) *
      Real.sqrt (L * (T - L + 1 : ℝ) * (p + 1 : ℝ) ^ (L + 1) *
        (Real.log (Real.exp 1 * L / δ) + m + n * L + (p + 1 : ℝ) ^ (L + 1))) := by
    have hdiv_eq : 2 / δ_blk = 2 * (L : ℝ) * (9 : ℝ) ^ (d_u + m) / δ := by
      simp only [δ_blk, δ_net]; field_simp
    have hlog_bd : 2 * Real.sqrt (2 * (L * (T - L + 1 : ℝ)) * Real.log (2 / δ_blk)) ≤
        Real.sqrt 24 * Real.sqrt (L * (T - L + 1 : ℝ) *
          (Real.log (Real.exp 1 * L / δ) + m + n * L + (p + 1 : ℝ) ^ (L + 1))) := by
      simpa only [← hdiv_eq, add_assoc] using
        two_mul_sqrt_two_mul_log_le hL_ge1 hδ0 hδ1 (N := L * (T - L + 1 : ℝ))
          (by positivity) (d_u + m) (extra := (m : ℝ) + n * L + (p + 1 : ℝ) ^ (L + 1)) (by
            have hdu_le : (d_u : ℝ) ≤ (p + 1 : ℝ) ^ (L + 1) := by
              exact_mod_cast covariateDim_le_pow (p := p) (L := L)
            push_cast; linarith [show (0 : ℝ) ≤ (n : ℝ) * L by positivity])
    calc 2 * r
        = σ * K₀ * (2 * Real.sqrt (2 * (L * (T - L + 1 : ℝ)) * Real.log (2 / δ_blk))) := by
          dsimp only [r]; ring_nf
      _ ≤ σ * K₀ * (Real.sqrt 24 * Real.sqrt (L * (T - L + 1 : ℝ) *
            (Real.log (Real.exp 1 * L / δ) + m + n * L + (p + 1 : ℝ) ^ (L + 1)))) := by gcongr
      _ = (Real.sqrt 24 * (1 + ‖sys.C‖) * σ) * (κ / (1 - ρ)) *
            (Real.sqrt ((p + 1 : ℝ) ^ (L + 1)) * Real.sqrt (L * (T - L + 1 : ℝ) *
              (Real.log (Real.exp 1 * L / δ) + m + n * L + (p + 1 : ℝ) ^ (L + 1)))) := by
          dsimp only [K₀]; ring
      _ = (Real.sqrt 24 * (1 + ‖sys.C‖) * σ) * (κ / (1 - ρ)) *
            Real.sqrt (L * (T - L + 1 : ℝ) * (p + 1 : ℝ) ^ (L + 1) *
              (Real.log (Real.exp 1 * L / δ) + m + n * L + (p + 1 : ℝ) ^ (L + 1))) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 2; ring
  exact probReal_le_of_compl_gt (continuous_norm.measurable.comp
    (measurable_multiplierProcessMatrix sys hu_meas hw_meas hz_meas L T)) h2r_le hnet

/-- Repaired high-probability operator-norm bound for `multiplierProcessMatrix` valid for all
`L ≤ T` (replacing `T - L` in `\label{prop:multiplier process}` by `T - L + 1`). -/
theorem measure_norm_multiplierProcessMatrix_le_succ
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p m L T : ℕ} (hL : 1 ≤ L) (hLT : L ≤ T)
    (sys : BilinearDynamics n p m) {κ ρ σ δ : ℝ}
    (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hstab : sys.IsSphereUniformlyStable κ ρ)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hu_meas : ∀ t, Measurable (u t))
    (hw_meas : ∀ t, Measurable (w t))
    (hz_meas : ∀ t, Measurable (z t))
    (hu_law : ∀ t, HasLaw (u t) (uniformScaledSphereMeasure p) μ)
    (hw_subG : ∀ t, IsSubgaussianVec (w t) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hz_subG : ∀ t, IsSubgaussianVec (z t) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hw_ind : iIndepFun w μ)
    (hz_ind : iIndepFun z μ)
    (hind_wz : IndepFun (fun ω t ↦ w t ω) (fun ω t ↦ z t ω) μ)
    (hind_u_wz : IndepFun (fun ω t ↦ u t ω) (fun ω ↦ (fun t ↦ w t ω, fun t ↦ z t ω)) μ) :
    1 - δ ≤ μ.real {ω |
      ‖multiplierProcessMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω)
          (fun s ↦ z s ω) L T‖ ≤
        (5 * (1 + ‖sys.C‖) * σ) * (κ / (1 - ρ)) *
          Real.sqrt (L * (T - L + 1 : ℝ) * (p + 1 : ℝ) ^ (L + 1) *
            (Real.log (Real.exp 1 * L / δ) + m + n * L + (p + 1 : ℝ) ^ (L + 1)))} := by
  have hcore := measure_norm_multiplierProcessMatrix_sqrt24_le_succ hL hLT sys hσ hδ0 hδ1
    hstab hu_meas hw_meas hz_meas hu_law hw_subG hz_subG hw_ind hz_ind hind_wz hind_u_wz
  rw [BilinearDynamics.isSphereUniformlyStable_iff,
    BilinearDynamics.isUniformlyStable_iff] at hstab
  have h5 : Real.sqrt 24 ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hκ_pos : 0 ≤ κ / (1 - ρ) :=
    div_nonneg (zero_le_one.trans hstab.1) (sub_pos.mpr hstab.2.2.1).le
  refine hcore.trans (measureReal_mono fun ω (hω : _ ≤ _) ↦ hω.trans ?_)
  gcongr

/-- Sharp `L < T` repair of `\label{prop:multiplier process}` (`main.tex:1528`), retaining the
exact `T - L` horizon factor with constant `7 * (1 + ‖sys.C‖) * σ`. -/
theorem measure_norm_multiplierProcessMatrix_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p m L T : ℕ} (hL : 1 ≤ L) (hLT : L < T)
    (sys : BilinearDynamics n p m) {κ ρ σ δ : ℝ}
    (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hstab : sys.IsSphereUniformlyStable κ ρ)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hu_meas : ∀ t, Measurable (u t))
    (hw_meas : ∀ t, Measurable (w t))
    (hz_meas : ∀ t, Measurable (z t))
    (hu_law : ∀ t, HasLaw (u t) (uniformScaledSphereMeasure p) μ)
    (hw_subG : ∀ t, IsSubgaussianVec (w t) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hz_subG : ∀ t, IsSubgaussianVec (z t) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hw_ind : iIndepFun w μ)
    (hz_ind : iIndepFun z μ)
    (hind_wz : IndepFun (fun ω t ↦ w t ω) (fun ω t ↦ z t ω) μ)
    (hind_u_wz : IndepFun (fun ω t ↦ u t ω) (fun ω ↦ (fun t ↦ w t ω, fun t ↦ z t ω)) μ) :
    1 - δ ≤ μ.real {ω |
      ‖multiplierProcessMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω)
          (fun s ↦ z s ω) L T‖ ≤
        (7 * (1 + ‖sys.C‖) * σ) * (κ / (1 - ρ)) *
          Real.sqrt (L * (T - L : ℝ) * (p + 1 : ℝ) ^ (L + 1) *
            (Real.log (Real.exp 1 * L / δ) + m + n * L + (p + 1 : ℝ) ^ (L + 1)))} := by
  have hcore := measure_norm_multiplierProcessMatrix_sqrt24_le_succ hL hLT.le sys hσ hδ0 hδ1
    hstab hu_meas hw_meas hz_meas hu_law hw_subG hz_subG hw_ind hz_ind hind_wz hind_u_wz
  rw [BilinearDynamics.isSphereUniformlyStable_iff,
    BilinearDynamics.isUniformlyStable_iff] at hstab
  have h1_le : (1 : ℝ) ≤ T - L := by
    have : ((L + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast hLT
    push_cast at this; linarith
  have hκ_pos : 0 ≤ κ / (1 - ρ) :=
    div_nonneg (zero_le_one.trans hstab.1) (sub_pos.mpr hstab.2.2.1).le
  let X : ℝ := Real.log (Real.exp 1 * L / δ) + m + n * L + (p + 1 : ℝ) ^ (L + 1)
  have hX_nn : 0 ≤ X := by
    have hlog_pos : 0 ≤ Real.log (Real.exp 1 * L / δ) := Real.log_nonneg (by
      rw [one_le_div hδ0]; have : (1 : ℝ) ≤ L := by exact_mod_cast hL
      nlinarith [two_lt_exp_one])
    dsimp only [X]; positivity
  have hsqrt_48 : Real.sqrt 24 * Real.sqrt 2 ≤ 7 := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hinner : Real.sqrt (L * (T - L + 1 : ℝ) * (p + 1 : ℝ) ^ (L + 1) * X) ≤
      Real.sqrt 2 * Real.sqrt (L * (T - L : ℝ) * (p + 1 : ℝ) ^ (L + 1) * X) := by
    rw [← Real.sqrt_mul (by norm_num)]; refine Real.sqrt_le_sqrt ?_
    calc L * (T - L + 1 : ℝ) * (p + 1 : ℝ) ^ (L + 1) * X
        ≤ L * (2 * (T - L : ℝ)) * (p + 1 : ℝ) ^ (L + 1) * X := by gcongr; linarith
      _ = 2 * (L * (T - L : ℝ) * (p + 1 : ℝ) ^ (L + 1) * X) := by ring
  refine hcore.trans (measureReal_mono fun ω (hω : _ ≤ _) ↦ hω.trans ?_)
  calc (Real.sqrt 24 * (1 + ‖sys.C‖) * σ) * (κ / (1 - ρ)) *
        Real.sqrt (L * (T - L + 1 : ℝ) * (p + 1 : ℝ) ^ (L + 1) * X)
      ≤ (Real.sqrt 24 * (1 + ‖sys.C‖) * σ) * (κ / (1 - ρ)) *
          (Real.sqrt 2 * Real.sqrt (L * (T - L : ℝ) * (p + 1 : ℝ) ^ (L + 1) * X)) := by gcongr
    _ = ((Real.sqrt 24 * Real.sqrt 2) * (1 + ‖sys.C‖) * σ) * (κ / (1 - ρ)) *
          Real.sqrt (L * (T - L : ℝ) * (p + 1 : ℝ) ^ (L + 1) * X) := by ring
    _ ≤ (7 * (1 + ‖sys.C‖) * σ) * (κ / (1 - ρ)) *
          Real.sqrt (L * (T - L : ℝ) * (p + 1 : ℝ) ^ (L + 1) * X) := by gcongr

/-! ### 1C. Counterexample at `T = L` (`exists_multiplierProcessMatrix_counterexample_at_eq`) -/

private theorem map_inner_stdGaussian {p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) :
    (stdGaussian (EuclideanSpace ℝ (Fin p))).map (fun x ↦ ⟪θ, x⟫_ℝ) =
      gaussianReal 0 (‖θ‖₊ ^ 2) := by
  refine Measure.ext_of_charFun ?_; ext t
  change charFun ((stdGaussian (EuclideanSpace ℝ (Fin p))).map (innerSL ℝ θ)) t = _
  rw [charFun_map_eq_charFunDual_smul, charFunDual_stdGaussian, charFun_gaussianReal]
  simp only [norm_smul, Real.norm_eq_abs, innerSL_apply_norm, Complex.ofReal_mul,
    Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, coe_nnNorm, Complex.ofReal_pow,
    zero_sub]
  congr 1; norm_cast; rw [mul_pow, sq_abs]; ring

private theorem isSubgaussianVec_of_hasLaw_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {X : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin p))) μ) :
    IsSubgaussianVec X 1 μ := fun θ ↦ by
  have hlaw : HasLaw (fun ω ↦ ⟪θ, X ω⟫_ℝ) (gaussianReal 0 (‖θ‖₊ ^ 2)) μ :=
    ({ aemeasurable := (innerSL ℝ θ).continuous.aemeasurable,
       map_eq := map_inner_stdGaussian θ } :
      HasLaw (fun x ↦ ⟪θ, x⟫_ℝ) (gaussianReal 0 (‖θ‖₊ ^ 2))
        (stdGaussian (EuclideanSpace ℝ (Fin p)))).comp hX
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (μ.map (fun ω ↦ ⟪θ, X ω⟫_ℝ)) := by
      rw [hlaw.map_eq]; exact integrable_exp_mul_gaussianReal t
    exact (integrable_map_measure (by fun_prop) hlaw.aemeasurable).mp hint
  · rw [mgf_gaussianReal hlaw t, zero_mul, zero_add]
    exact Real.exp_le_exp.mpr (by simp only [mul_one, NNReal.coe_pow, coe_nnNorm]; rfl)

/-- Genuine-carrier counterexample showing that `\label{prop:multiplier process}`
(`main.tex:1528`, with `T - L` instead of `T - L + 1`) fails at `T = L = 1` for every constant
`C₂ : ℝ` and every `δ ∈ (0, 1)`. -/
theorem exists_multiplierProcessMatrix_counterexample_at_eq :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (sys : BilinearDynamics 1 1 1)
      (u w z : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      sys.IsSphereUniformlyStable 1 (1 / 2) ∧
      (∀ t, Measurable (u t)) ∧ (∀ t, Measurable (w t)) ∧ (∀ t, Measurable (z t)) ∧
      (∀ t, HasLaw (u t) (uniformScaledSphereMeasure 1) μ) ∧
      (∀ t, IsSubgaussianVec (w t) 1 μ) ∧
      (∀ t, IsSubgaussianVec (z t) 1 μ) ∧
      iIndepFun u μ ∧ iIndepFun w μ ∧ iIndepFun z μ ∧
      IndepFun (fun ω t ↦ w t ω) (fun ω t ↦ z t ω) μ ∧
      IndepFun (fun ω t ↦ u t ω) (fun ω ↦ (fun t ↦ w t ω, fun t ↦ z t ω)) μ ∧
      iIndepFun (Sum.elim u (Sum.elim w z)) μ ∧
      ∀ (C₂ δ : ℝ), 0 < δ → δ < 1 →
        μ.real {ω |
          ‖multiplierProcessMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) 1 1‖ ≤
            C₂ * ((1 : ℝ) / (1 - (1 / 2 : ℝ))) *
              Real.sqrt (1 * ((1 - 1 : ℕ) : ℝ) * (1 + 1 : ℝ) ^ (1 + 1) *
                (Real.log (Real.exp 1 * 1 / δ) + 1 + 1 * 1 + (1 + 1 : ℝ) ^ (1 + 1)))} = 0 ∧
        (0 : ℝ) < 1 - δ := by
  let P : ℕ ⊕ ℕ ⊕ ℕ → Measure (EuclideanSpace ℝ (Fin 1)) :=
    Sum.elim (fun _ ↦ uniformScaledSphereMeasure 1)
      (Sum.elim (fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin 1)))
        (fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin 1))))
  have hP : ∀ i, IsProbabilityMeasure (P i) := fun i ↦ by
    rcases i with _ | (_ | _)
    exacts [isProbabilityMeasure_uniformScaledSphereMeasure le_rfl,
      ProbabilityTheory.isProbabilityMeasure_stdGaussian,
      ProbabilityTheory.isProbabilityMeasure_stdGaussian]
  let Ω := (ℕ ⊕ ℕ ⊕ ℕ) → EuclideanSpace ℝ (Fin 1)
  let μ : Measure Ω := Measure.infinitePi P
  let sys : BilinearDynamics 1 1 1 := ⟨0, 0, 1, 1, 1⟩
  let u : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ ω (Sum.inl t)
  let w : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ ω (Sum.inr (Sum.inl t))
  let z : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ ω (Sum.inr (Sum.inr t))
  have hstab : sys.IsSphereUniformlyStable 1 (1 / 2) := by
    rw [BilinearDynamics.isSphereUniformlyStable_iff, BilinearDynamics.isUniformlyStable_iff]
    have hstate : ∀ x, sys.stateMatrix x = 0 := fun x ↦ by
      simp [BilinearDynamics.stateMatrix_def, sys]
    have himg : sys.inputMatrixSet (scaledUnitSphere 1) = {0} := by
      ext M; simp only [BilinearDynamics.mem_inputMatrixSet_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, _, h⟩ ↦ h ▸ hstate x, fun h ↦ by
        obtain ⟨u₀, hu₀⟩ := scaledUnitSphere_nonempty (p := 1) le_rfl
        exact ⟨u₀, hu₀, h ▸ hstate u₀⟩⟩
    refine ⟨le_rfl, by norm_num, by norm_num, ?_, fun k hk f hf ↦ ?_⟩
    · rw [himg, Matrix.jointSpectralRadius_singleton, Matrix.perronRoot_zero]; norm_num
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      have hf0 : f 0 = 0 := by simpa [himg] using hf 0
      rw [List.ofFn_succ, List.prod_cons, hf0, zero_mul, norm_zero]; positivity
  have hu_meas : ∀ t, Measurable (u t) := fun _ ↦ measurable_pi_apply _
  have hw_meas : ∀ t, Measurable (w t) := fun _ ↦ measurable_pi_apply _
  have hz_meas : ∀ t, Measurable (z t) := fun _ ↦ measurable_pi_apply _
  have hu_law : ∀ t, HasLaw (u t) (uniformScaledSphereMeasure 1) μ := fun t ↦
    ⟨(hu_meas t).aemeasurable, Measure.infinitePi_map_eval P (Sum.inl t)⟩
  have hw_law : ∀ t, HasLaw (w t) (stdGaussian (EuclideanSpace ℝ (Fin 1))) μ := fun t ↦
    ⟨(hw_meas t).aemeasurable, Measure.infinitePi_map_eval P (Sum.inr (Sum.inl t))⟩
  have hz_law : ∀ t, HasLaw (z t) (stdGaussian (EuclideanSpace ℝ (Fin 1))) μ := fun t ↦
    ⟨(hz_meas t).aemeasurable, Measure.infinitePi_map_eval P (Sum.inr (Sum.inr t))⟩
  have hall_ind : iIndepFun (fun i (ω : Ω) ↦ ω i) μ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi P
  have helim_ind : iIndepFun (Sum.elim u (Sum.elim w z)) μ :=
    hall_ind.congr (by rintro (t | (t | t)) <;> exact Filter.Eventually.of_forall fun _ ↦ rfl)
  have hwz_ind : iIndepFun (Sum.elim w z) μ :=
    (hall_ind.precomp Sum.inr_injective).congr
      (by rintro (t | t) <;> exact Filter.Eventually.of_forall fun _ ↦ rfl)
  have hind_wz := hwz_ind.indepFun_fun_sumElim hw_meas hz_meas
  have hind_u_wz : IndepFun (fun ω t ↦ u t ω) (fun ω ↦ (fun t ↦ w t ω, fun t ↦ z t ω)) μ :=
    (helim_ind.indepFun_fun_sumElim hu_meas (Sum.rec hw_meas hz_meas)).comp measurable_id
      (Measurable.prodMk (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (Sum.inl t))
        (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (Sum.inr t)))
  refine ⟨Ω, inferInstance, μ, inferInstance, sys, u, w, z, hstab, hu_meas, hw_meas, hz_meas,
    hu_law, fun t ↦ isSubgaussianVec_of_hasLaw_stdGaussian (hw_law t),
    fun t ↦ isSubgaussianVec_of_hasLaw_stdGaussian (hz_law t),
    hall_ind.precomp Sum.inl_injective,
    hall_ind.precomp (Sum.inr_injective.comp Sum.inl_injective),
    hall_ind.precomp (Sum.inr_injective.comp Sum.inr_injective), hind_wz, hind_u_wz, helim_ind,
    fun C₂ δ _ hδ1 ↦ ⟨?_, sub_pos.mpr hδ1⟩⟩
  have hae_cov : ∀ᵐ ω ∂μ, ‖covariateVec (fun s ↦ u s ω) 1 1‖ = Real.sqrt 2 := by
    filter_upwards [ae_norm_eq_sqrt_of_hasLaw_uniformScaledSphere (hu_law 0),
      ae_norm_eq_sqrt_of_hasLaw_uniformScaledSphere (hu_law 1)] with ω h0 h1
    rw [norm_covariateVec_of_norm_eq fun s _ hs2 ↦ by
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> assumption, covariateDim_def]
    norm_num
  let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have h0_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (PiLp.continuous_apply 2 _ 0).measurable
  have hz1_map : μ.map (fun ω ↦ z 1 ω 0) = gaussianReal 0 1 := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = fun x ↦ ⟪e0, x⟫_ℝ := by
      ext x; simp [PiLp.inner_apply, e0]
    rw [← Function.comp_def (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (z 1),
      ← Measure.map_map h0_meas (hz_meas 1), (hz_law 1).map_eq, heq, map_inner_stdGaussian]
    congr 1; exact Subtype.ext (by simp [e0, EuclideanSpace.real_norm_sq_eq])
  have hzw_indep : IndepFun (fun ω ↦ z 1 ω 0) (fun ω ↦ w 0 ω 0) μ :=
    (hall_ind.indepFun (show (Sum.inr (Sum.inr 1) : ℕ ⊕ ℕ ⊕ ℕ) ≠
      Sum.inr (Sum.inl 0) by decide)).comp h0_meas h0_meas
  have hnull_sum : μ {ω | z 1 ω 0 + w 0 ω 0 = 0} = 0 := by
    have hm1 : Measurable (fun ω ↦ z 1 ω 0) := h0_meas.comp (hz_meas 1)
    have hm2 : Measurable (fun ω ↦ w 0 ω 0) := h0_meas.comp (hw_meas 0)
    have hset_diag : MeasurableSet ({p : ℝ × ℝ | p.1 + p.2 = 0}) :=
      (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet
    rw [show {ω | z 1 ω 0 + w 0 ω 0 = 0} =
        (fun ω ↦ (z 1 ω 0, w 0 ω 0)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 0} from rfl,
      ← Measure.map_apply (hm1.prodMk hm2) hset_diag,
      hzw_indep.map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable,
      Measure.prod_apply_symm hset_diag, hz1_map]
    have hnull := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    calc ∫⁻ y, gaussianReal 0 1 (Prod.mk y ⁻¹' Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 0})
          ∂μ.map (fun ω ↦ w 0 ω 0)
        = ∫⁻ y, gaussianReal 0 1 {-y} ∂μ.map (fun ω ↦ w 0 ω 0) := by
          refine lintegral_congr fun y ↦ ?_; congr 1; ext x; simp [add_eq_zero_iff_eq_neg]
      _ = 0 := by simp
  have hae_pos : ∀ᵐ ω ∂μ,
      0 < ‖multiplierProcessMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) 1 1‖ := by
    have hae_ne : ∀ᵐ ω ∂μ, z 1 ω 0 + w 0 ω 0 ≠ 0 := by rw [ae_iff]; simpa using hnull_sum
    filter_upwards [hae_cov, hae_ne] with ω hcov hne
    have he0 : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e0]
    have hM_eq : multiplierProcessMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) 1 1 =
        Matrix.vecMulVec (covariateVec (fun s ↦ u s ω) 1 1).ofLp (z 1 ω + w 0 ω).ofLp := by
      simp only [multiplierProcessMatrix_def, Finset.Icc_self, Finset.sum_singleton]
      congr 1; rw [sys.noisePropagationMatrix_toEuclideanLin_stackedNoiseVec]; simp [sys]
    have hlin : (Matrix.vecMulVec (covariateVec (fun s ↦ u s ω) 1 1).ofLp
        (z 1 ω + w 0 ω).ofLp).toEuclideanLin e0 =
        (z 1 ω 0 + w 0 ω 0) • covariateVec (fun s ↦ u s ω) 1 1 := by
      ext i; change (Matrix.toLpLin 2 2 (Matrix.vecMulVec _ _) e0).ofLp i = _
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, e0, mul_comm]
    calc (0 : ℝ) < |z 1 ω 0 + w 0 ω 0| * Real.sqrt 2 :=
          mul_pos (abs_pos.mpr hne) (Real.sqrt_pos.mpr (by norm_num))
      _ = ‖(Matrix.vecMulVec (covariateVec (fun s ↦ u s ω) 1 1).ofLp
            (z 1 ω + w 0 ω).ofLp).toEuclideanLin e0‖ := by
          rw [hlin, norm_smul, Real.norm_eq_abs, hcov]
      _ ≤ ‖Matrix.vecMulVec (covariateVec (fun s ↦ u s ω) 1 1).ofLp
            (z 1 ω + w 0 ω).ofLp‖ * ‖e0‖ := norm_toEuclideanLin_le _ _
      _ = ‖multiplierProcessMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω)
            (fun s ↦ z s ω) 1 1‖ := by rw [he0, mul_one, ← hM_eq]
  rw [show C₂ * ((1 : ℝ) / (1 - (1 / 2 : ℝ))) *
      Real.sqrt (1 * ((1 - 1 : ℕ) : ℝ) * (1 + 1 : ℝ) ^ (1 + 1) *
        (Real.log (Real.exp 1 * 1 / δ) + 1 + 1 * 1 + (1 + 1 : ℝ) ^ (1 + 1))) = 0 by simp,
    Measure.real, (measure_eq_zero_iff_ae_notMem.mpr (hae_pos.mono fun ω hω hle ↦ by
      change ‖multiplierProcessMatrix sys _ _ _ 1 1‖ ≤ 0 at hle; linarith)), ENNReal.toReal_zero]

end MultiplierProcess

/-! ### 2. Truncation Bias (`prop:truncation bias`) -/

section TruncationBias

/-- Pre-observation truncation bias matrix `\sum_{t=L}^T \tilde{u}_t (\prod_{\ell=1}^L (u_{t-\ell}
\circ A) x_{t-L})^\top \in \mathbb{R}^{d_{\tilde{u}} \times n}`, factoring `Cᵀ` on the right. -/
def preTruncationBiasMatrix {n p m : ℕ} (sys : BilinearDynamics n p m)
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n)) (L T : ℕ) :
    Matrix (CovariateIdx p L) (Fin n) ℝ :=
  ∑ t ∈ Finset.Icc L T,
    Matrix.vecMulVec (covariateVec u L t).ofLp
      ((sys.reverseWordProd u (t - L) L).toEuclideanLin (sys.stateTrajectory u w (t - L))).ofLp

/-- Explicit formula for `preTruncationBiasMatrix`. -/
theorem preTruncationBiasMatrix_def {n p m : ℕ} (sys : BilinearDynamics n p m)
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n)) (L T : ℕ) :
    preTruncationBiasMatrix sys u w L T =
      ∑ t ∈ Finset.Icc L T,
        Matrix.vecMulVec (covariateVec u L t).ofLp
          ((sys.reverseWordProd u (t - L) L).toEuclideanLin
            (sys.stateTrajectory u w (t - L))).ofLp := by rfl

/-- Entrywise expansion of `preTruncationBiasMatrix`. -/
@[simp] theorem preTruncationBiasMatrix_apply {n p m : ℕ} (sys : BilinearDynamics n p m)
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n)) (L T : ℕ)
    (i : CovariateIdx p L) (j : Fin n) :
    preTruncationBiasMatrix sys u w L T i j =
      ∑ t ∈ Finset.Icc L T, covariateVec u L t i *
        ((sys.reverseWordProd u (t - L) L).toEuclideanLin
          (sys.stateTrajectory u w (t - L))) j := by
  simp [preTruncationBiasMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Right factorization `truncationBiasMatrix sys u w L T = preTruncationBiasMatrix sys u w L T *
sys.Cᵀ`. -/
theorem truncationBiasMatrix_eq_preTruncationBiasMatrix_mul {n p m : ℕ}
    (sys : BilinearDynamics n p m) (u : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (L T : ℕ) :
    truncationBiasMatrix sys u w L T = preTruncationBiasMatrix sys u w L T * sys.Cᵀ := by
  ext i j
  simp only [truncationBiasMatrix_apply, Matrix.mul_apply, preTruncationBiasMatrix_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [sys.truncationError_eq_C_toEuclideanLin u w L t]
  change covariateVec u L t i * (Matrix.toLpLin 2 2 sys.C _).ofLp j =
    ∑ q : Fin n, covariateVec u L t i * _ * sys.C j q
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Operator-norm bound `‖truncationBiasMatrix‖ ≤ ‖sys.C‖ * ‖preTruncationBiasMatrix‖`. -/
theorem norm_truncationBiasMatrix_le_mul_preTruncationBiasMatrix {n p m : ℕ}
    (sys : BilinearDynamics n p m) (u : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (L T : ℕ) :
    ‖truncationBiasMatrix sys u w L T‖ ≤
      ‖sys.C‖ * ‖preTruncationBiasMatrix sys u w L T‖ := by
  rw [truncationBiasMatrix_eq_preTruncationBiasMatrix_mul]
  calc ‖preTruncationBiasMatrix sys u w L T * sys.Cᵀ‖
      ≤ ‖preTruncationBiasMatrix sys u w L T‖ * ‖sys.Cᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ = ‖sys.C‖ * ‖preTruncationBiasMatrix sys u w L T‖ := by
        rw [Matrix.l2_opNorm_transpose, mul_comm]

private theorem truncationBiasMatrix_eq_zero_of_le {n p m : ℕ} (sys : BilinearDynamics n p m)
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (w : ℕ → EuclideanSpace ℝ (Fin n)) {L T : ℕ}
    (hTL : T ≤ L) : truncationBiasMatrix sys u w L T = 0 := by
  rcases Nat.lt_or_eq_of_le hTL with hlt | rfl
  · simp [truncationBiasMatrix_def, Finset.Icc_eq_empty_of_lt hlt]
  · simp only [truncationBiasMatrix_def, Finset.Icc_self, Finset.sum_singleton,
      BilinearDynamics.truncationError_self]
    ext i j; simp [Matrix.vecMulVec_apply]

private theorem measurable_stateTrajectory {Ω : Type*} [MeasurableSpace Ω] {n p m : ℕ}
    (sys : BilinearDynamics n p m) {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hu_meas : ∀ s, Measurable (u s))
    (hw_meas : ∀ s, Measurable (w s)) (t : ℕ) :
    Measurable (fun ω ↦ sys.stateTrajectory (fun s ↦ u s ω) (fun s ↦ w s ω) t) := by
  induction t with
  | zero => simp [BilinearDynamics.stateTrajectory_zero, measurable_const]
  | succ t ih =>
    simp_rw [BilinearDynamics.stateTrajectory_succ]
    have hA := (continuous_stateMatrix sys).measurable.comp (hu_meas t)
    have hAx : Measurable (fun ω ↦ (sys.stateMatrix (u t ω)).toEuclideanLin
        (sys.stateTrajectory (fun s ↦ u s ω) (fun s ↦ w s ω) t)) :=
      (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
        measurable_matrix_toEuclideanLin_apply inferInstance hA ih i)
    exact (hAx.add ((LinearMap.continuous_of_finiteDimensional
      sys.B.toEuclideanLin).measurable.comp (hu_meas t))).add (hw_meas t)

private theorem measurable_preTruncationBiasMatrix {Ω : Type*} [MeasurableSpace Ω] {n p m : ℕ}
    (sys : BilinearDynamics n p m) {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hu_meas : ∀ s, Measurable (u s))
    (hw_meas : ∀ s, Measurable (w s)) (L T : ℕ) :
    Measurable (fun ω ↦ preTruncationBiasMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) L T) := by
  refine measurable_pi_of inferInstance fun i ↦ measurable_pi_of inferInstance fun j ↦ ?_
  simp_rw [preTruncationBiasMatrix_apply]
  refine Finset.measurable_sum (Finset.Icc L T) fun t _ ↦ ?_
  have hcov :=
    (PiLp.continuous_apply 2 _ i).measurable.comp (measurable_covariateVec u hu_meas L t)
  have hrev := measurable_reverseWordProd_of inferInstance sys (u := u) (start := t - L)
    (len := L) fun _ ↦ hu_meas _
  have hst := measurable_stateTrajectory sys hu_meas hw_meas (t - L)
  exact hcov.mul (measurable_matrix_toEuclideanLin_apply inferInstance hrev hst j)

private theorem preTruncationBiasMatrix_inner_eq_sum_back {n p m L T : ℕ}
    (sys : BilinearDynamics n p m) (u : ℕ → EuclideanSpace ℝ (Fin p))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) (hLT : L < T)
    (θ : EuclideanSpace ℝ (CovariateIdx p L)) (ν : EuclideanSpace ℝ (Fin n)) :
    ⟪θ, (preTruncationBiasMatrix sys u w L T).toEuclideanLin ν⟫_ℝ =
      ∑ k : Fin (T - L), ⟪∑ m' ∈ Finset.Ico (T - L - 1 - k.1) (T - L),
        ⟪θ, covariateVec u L (L + 1 + m')⟫_ℝ •
          ((sys.reverseWordProd u (T - L - 1 - k.1 + 1)
            (m' - (T - L - 1 - k.1) + L))ᵀ.toEuclideanLin ν),
        sys.B.toEuclideanLin (u (T - L - 1 - k.1)) + w (T - L - 1 - k.1)⟫_ℝ := by
  let N := T - L
  have hIcc : Finset.Icc L T = insert L (Finset.Ioc L T) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  have hlin_sum : (preTruncationBiasMatrix sys u w L T).toEuclideanLin ν =
      ∑ t ∈ Finset.Ioc L T, (Matrix.vecMulVec (covariateVec u L t).ofLp
        ((sys.reverseWordProd u (t - L) L).toEuclideanLin
          (sys.stateTrajectory u w (t - L))).ofLp).toEuclideanLin ν := by
    have h0 : Matrix.vecMulVec (covariateVec u L L).ofLp
        ((sys.reverseWordProd u (L - L) L).toEuclideanLin
          (sys.stateTrajectory u w (L - L))).ofLp = 0 := by
      ext i j; simp [Matrix.vecMulVec_apply]
    rw [preTruncationBiasMatrix_def, hIcc, Finset.sum_insert (by simp), h0, zero_add,
      toEuclideanLin_sum_apply]
  rw [hlin_sum, inner_sum]
  have hIoc_eq : Finset.Ioc L T = Finset.Ico (L + 1) (T + 1) := by
    ext t; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  have hIoc_range (f : ℕ → ℝ) :
      ∑ t ∈ Finset.Ioc L T, f t = ∑ m' ∈ Finset.range N, f (L + 1 + m') := by
    rw [hIoc_eq, Finset.sum_Ico_eq_sum_range, show T + 1 - (L + 1) = N by omega]
  simp_rw [inner_vecMulVec_toEuclideanLin _ _ θ ν, hIoc_range]
  have hstep (m' : ℕ) :
      ⟪θ, covariateVec u L (L + 1 + m')⟫_ℝ *
        ⟪(sys.reverseWordProd u (L + 1 + m' - L) L).toEuclideanLin
          (sys.stateTrajectory u w (L + 1 + m' - L)), ν⟫_ℝ =
        ∑ s ∈ Finset.range (m' + 1), ⟪θ, covariateVec u L (L + 1 + m')⟫_ℝ *
          ⟪((sys.reverseWordProd u (s + 1) (m' - s + L))ᵀ.toEuclideanLin ν),
            sys.B.toEuclideanLin (u s) + w s⟫_ℝ := by
    rw [show L + 1 + m' - L = m' + 1 by omega,
      sys.stateTrajectory_eq_sum u w (m' + 1), map_sum, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs; rw [← toEuclideanLin_mul_apply]
    have hmul := sys.reverseWordProd_mul_reverseWordProd u (s + 1) (m' - s) L
    rw [show (s + 1) + (m' - s) = m' + 1 by omega] at hmul
    rw [show m' + 1 - 1 - s = m' - s by omega, hmul, real_inner_toEuclideanLin_left]
  simp_rw [hstep]
  let g : ℕ → ℕ → ℝ := fun m' s ↦ ⟪θ, covariateVec u L (L + 1 + m')⟫_ℝ *
    ⟪((sys.reverseWordProd u (s + 1) (m' - s + L))ᵀ.toEuclideanLin ν),
      sys.B.toEuclideanLin (u s) + w s⟫_ℝ
  have hL1 : (∑ m' ∈ Finset.range N, ∑ s ∈ Finset.range (m' + 1), g m' s) =
      ∑ m' ∈ Finset.range N, ∑ s ∈ Finset.range N, if s ≤ m' then g m' s else 0 :=
    Finset.sum_congr rfl fun m' hm' ↦ by
      rw [Finset.mem_range] at hm'; rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s; simp only [Finset.mem_range, Finset.mem_filter]; omega
  have hL2 : (∑ s ∈ Finset.range N, ∑ m' ∈ Finset.Ico s N, g m' s) =
      ∑ s ∈ Finset.range N, ∑ m' ∈ Finset.range N, if s ≤ m' then g m' s else 0 :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m'; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
  rw [hL1, Finset.sum_comm, ← hL2,
    ← Finset.sum_range_reflect (fun s ↦ ∑ m' ∈ Finset.Ico s N, g m' s) N,
    ← Fin.sum_univ_eq_sum_range]
  dsimp only [N]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [g, sum_inner, real_inner_smul_left]

private theorem truncationBias_block_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p m L T : ℕ} (hp : 1 ≤ p) (hL_lt_T : L < T)
    (sys : BilinearDynamics n p m) {κ ρ σ δ' : ℝ}
    (hσ : 0 < σ) (hδ'_pos : 0 < δ') (hδ'_lt : δ' < 1) (h1ρ : 0 < 1 - ρ)
    (hκ : 1 ≤ κ) (hρ0 : 0 < ρ) (hstab_raw : sys.IsSphereUniformlyStable κ ρ)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hu_meas : ∀ t, Measurable (u t)) (hw_meas : ∀ t, Measurable (w t))
    (hu_law : ∀ t, HasLaw (u t) (uniformScaledSphereMeasure p) μ)
    (hw_subG : ∀ t, IsSubgaussianVec (w t) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hu_ind : iIndepFun u μ) (hw_ind : iIndepFun w μ)
    (hind_uw : IndepFun (fun ω t ↦ u t ω) (fun ω t ↦ w t ω) μ)
    (hae_u : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖u s ω‖ = Real.sqrt p)
    {θ : EuclideanSpace ℝ (CovariateIdx p L)} (hθ_norm : ‖θ‖ = 1)
    {ν : EuclideanSpace ℝ (Fin n)} (hν_norm : ‖ν‖ = 1) :
    μ.real {ω | ((p : ℝ) * (‖sys.B‖ + σ)) *
      ((κ ^ 2 * ρ ^ L / (1 - ρ)) * Real.sqrt ((p + 1 : ℝ) ^ (L + 1))) *
      Real.sqrt (2 * ((T - L : ℕ) : ℝ) * Real.log (2 / δ')) <
      ⟪θ, (preTruncationBiasMatrix sys (fun s ↦ u s ω)
        (fun s ↦ w s ω) L T).toEuclideanLin ν⟫_ℝ} ≤ δ' := by
  let N := T - L
  let σ_eff : ℝ := (p : ℝ) * (‖sys.B‖ + σ)
  let K_back : ℝ := (κ ^ 2 * ρ ^ L / (1 - ρ)) * Real.sqrt ((p + 1 : ℝ) ^ (L + 1))
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hσ_eff_pos : 0 < σ_eff := mul_pos hp_pos (by positivity)
  have hK_back_pos : 0 < K_back := by positivity
  let Z2 := sumFam u w
  have hZ2_ind : iIndepFun Z2 μ := iIndepFun_sumFam hu_ind hw_ind hind_uw
  have hZ2_meas : ∀ i, Measurable (Z2 i) := by
    rintro (t | t); exacts [measurable_inl.comp (hu_meas t), measurable_inr.comp (hw_meas t)]
  let sIdx : Fin N → ℕ := fun k ↦ N - 1 - k.1
  let η_back : Fin N → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
    sys.B.toEuclideanLin (u (sIdx k) ω) + w (sIdx k) ω
  let x_back : Fin N → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
    ∑ m' ∈ Finset.Ico (sIdx k) N,
      ⟪θ, covariateVec (fun r ↦ u r ω) L (L + 1 + m')⟫_ℝ •
        ((sys.reverseWordProd (fun r ↦ u r ω) (sIdx k + 1) (m' - sIdx k + L))ᵀ.toEuclideanLin ν)
  have hinner_eq : ∀ ω, ⟪θ, (preTruncationBiasMatrix sys (fun s ↦ u s ω)
      (fun s ↦ w s ω) L T).toEuclideanLin ν⟫_ℝ = ∑ k : Fin N, ⟪x_back k ω, η_back k ω⟫_ℝ :=
    fun ω ↦ preTruncationBiasMatrix_inner_eq_sum_back sys _ _ hL_lt_T θ ν
  have hη_subG : ∀ k : Fin N, IsSubgaussianVec (η_back k) ⟨σ_eff ^ 2, sq_nonneg σ_eff⟩ μ :=
    fun k ↦ by
      let s := sIdx k
      have hind_s : IndepFun (fun ω ↦ sys.B.toEuclideanLin (u s ω)) (w s) μ := hind_uw.comp
        ((LinearMap.continuous_of_finiteDimensional sys.B.toEuclideanLin).measurable.comp
          (measurable_pi_apply s)) (measurable_pi_apply s)
      have hle_sig : ‖sys.B‖₊ ^ 2 * (p : ℝ≥0) + NNReal.mk (σ ^ 2) (sq_nonneg σ) ≤
          NNReal.mk (σ_eff ^ 2) (sq_nonneg σ_eff) := by
        rw [← NNReal.coe_le_coe]
        push_cast
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
        have hp_le_sq : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        have h1_le_sq : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        rw [show σ_eff ^ 2 = (p : ℝ) ^ 2 * ‖sys.B‖ ^ 2 + 2 * (p : ℝ) ^ 2 * ‖sys.B‖ * σ +
            (p : ℝ) ^ 2 * σ ^ 2 by dsimp only [σ_eff]; ring]
        nlinarith [sq_nonneg ‖sys.B‖, sq_nonneg σ, mul_nonneg (norm_nonneg sys.B) hσ.le]
      exact ((isSubgaussianVec_toEuclideanLin
        (isSubgaussianVec_sqrt_of_hasLaw_uniformScaledSphere (hu_law s))
          sys.B).add_of_indepFun (hw_subG s) hind_s).mono hle_sig
  have hη_meas : ∀ k : Fin N, Measurable (η_back k) := fun k ↦
    ((LinearMap.continuous_of_finiteDimensional sys.B.toEuclideanLin).measurable.comp
      (hu_meas (sIdx k))).add (hw_meas (sIdx k))
  have hx_meas : ∀ k : Fin N, Measurable (x_back k) := fun k ↦
    Finset.measurable_sum _ fun m' _ ↦
      ((innerSL ℝ θ).measurable.comp (measurable_covariateVec u hu_meas L (L + 1 + m'))).smul
        (measurable_matrix_transpose_toEuclideanLin_of inferInstance _
          (measurable_reverseWordProd_of inferInstance sys fun _ ↦ hu_meas _) ν)
  have hx_norm : ∀ k : Fin N, ∀ᵐ ω ∂μ, ‖x_back k ω‖ ≤ K_back := fun k ↦ by
    filter_upwards [hae_u] with ω hω
    have hterm (m' : ℕ) (hm' : m' ∈ Finset.Ico (sIdx k) N) :
        ‖⟪θ, covariateVec (fun r ↦ u r ω) L (L + 1 + m')⟫_ℝ •
          ((sys.reverseWordProd (fun r ↦ u r ω) (sIdx k + 1) (m' - sIdx k + L))ᵀ.toEuclideanLin
            ν)‖ ≤ κ ^ 2 * ρ ^ L * Real.sqrt ((p + 1 : ℝ) ^ (L + 1)) * ρ ^ (m' - sIdx k) := by
      have hm'_lt : m' < T - L := (Finset.mem_Ico.mp hm').2
      have hinner_le : |⟪θ, covariateVec (fun r ↦ u r ω) L (L + 1 + m')⟫_ℝ| ≤
          Real.sqrt ((p + 1 : ℝ) ^ (L + 1)) :=
        (abs_real_inner_le_norm θ _).trans (by
          rw [hθ_norm, one_mul]
          exact norm_covariateVec_le_sqrt_pow fun r _ hr2 ↦ hω r (by omega))
      have hrev_le := hstab_raw.norm_reverseWordProd_le (u := fun r ↦ u r ω)
        (start := sIdx k + 1) (len := m' - sIdx k + L)
        fun r hr ↦ mem_scaledUnitSphere_iff.mpr (hω _ (by dsimp only [sIdx, N] at *; omega))
      have hκ_le : κ ≤ κ ^ 2 := by nlinarith [hκ]
      have hRT_le : ‖(sys.reverseWordProd (fun r ↦ u r ω) (sIdx k + 1)
            (m' - sIdx k + L))ᵀ.toEuclideanLin ν‖ ≤ κ ^ 2 * ρ ^ L * ρ ^ (m' - sIdx k) := by
        refine (norm_toEuclideanLin_le _ ν).trans ?_
        rw [Matrix.l2_opNorm_transpose, hν_norm, mul_one]
        calc ‖sys.reverseWordProd (fun r ↦ u r ω) (sIdx k + 1) (m' - sIdx k + L)‖
            ≤ κ * ρ ^ (m' - sIdx k + L) := hrev_le
          _ = κ * ρ ^ L * ρ ^ (m' - sIdx k) := by rw [pow_add]; ring
          _ ≤ κ ^ 2 * ρ ^ L * ρ ^ (m' - sIdx k) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ_le (pow_nonneg hρ0.le L))
                (pow_nonneg hρ0.le _)
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hinner_le hRT_le (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hgeom : ∑ m' ∈ Finset.Ico (sIdx k) N, ρ ^ (m' - sIdx k) ≤ 1 / (1 - ρ) := by
      have hshift : ∑ m' ∈ Finset.Ico (sIdx k) N, ρ ^ (m' - sIdx k) =
          ∑ j ∈ Finset.range (N - sIdx k), ρ ^ j := by
        rw [Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel_left]
      rw [hshift, le_div_iff₀ h1ρ]
      have htel (M : ℕ) : (∑ j ∈ Finset.range M, ρ ^ j) * (1 - ρ) = 1 - ρ ^ M := by
        induction M with
        | zero => simp | succ _ ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
      rw [htel]; exact sub_le_self 1 (pow_nonneg hρ0.le _)
    calc ‖x_back k ω‖
        ≤ ∑ m' ∈ Finset.Ico (sIdx k) N, _ := norm_sum_le _ _
      _ ≤ (κ ^ 2 * ρ ^ L * Real.sqrt ((p + 1 : ℝ) ^ (L + 1))) *
            ∑ m' ∈ Finset.Ico (sIdx k) N, ρ ^ (m' - sIdx k) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ K_back := (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)
  have hind_step : ∀ k : Fin N, IndepFun (fun ω ↦
      (fun j : {j : Fin N // j ≤ k} ↦ x_back j.1 ω,
       fun j : {j : Fin N // j < k} ↦ η_back j.1 ω)) (η_back k) μ := fun k ↦ by
    let sk := sIdx k
    let S₁ : Set (ℕ ⊕ ℕ) := {i | ∃ r : ℕ, sk < r ∧ (i = Sum.inl r ∨ i = Sum.inr r)}
    let S₂ : Set (ℕ ⊕ ℕ) := {Sum.inl sk, Sum.inr sk}
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
      rcases hi₁ with ⟨r, hr, rfl | rfl⟩ <;> rcases hi₂ with h | h <;> cases h <;> omega
    have hu_mem : ∀ r, sk < r →
        Measurable[TauCeti.Probability.blockSigma Z2 S₁] (u r) := fun r hr ↦
      measurable_inl_blockSigma 0 ⟨r, hr, Or.inl rfl⟩
    have hU_meas : Measurable[TauCeti.Probability.blockSigma Z2 S₁] (fun ω ↦
        (fun j : {j : Fin N // j ≤ k} ↦ x_back j.1 ω,
         fun j : {j : Fin N // j < k} ↦ η_back j.1 ω)) := by
      refine measurable_prod_of _ (measurable_pi_of _ fun j ↦ ?_) (measurable_pi_of _ fun j ↦ ?_)
      · refine measurable_sum_of _ (Finset.Ico (sIdx j.1) N) fun m' hm' ↦ ?_
        have hsj : sk ≤ sIdx j.1 := by dsimp only [sk, sIdx, N]; omega
        have hm'_ge : sIdx j.1 ≤ m' := (Finset.mem_Ico.mp hm').1
        have hcov_m := (innerSL ℝ θ).measurable.comp
          (measurable_covariateVec_of _ u (L := L) (t := L + 1 + m')
            fun r ↦ hu_mem _ (by have := r.isLt; dsimp only [sk, sIdx, N] at *; omega))
        have hrev_m := measurable_reverseWordProd_of _ sys (u := u)
          (start := sIdx j.1 + 1) (len := m' - sIdx j.1 + L)
          fun r ↦ hu_mem _ (by dsimp only [sk, sIdx, N] at *; omega)
        exact hcov_m.smul (measurable_matrix_transpose_toEuclideanLin_of _ _ hrev_m ν)
      · have hlt : sk < sIdx j.1 := by have : j.1.1 < k.1 := j.2; dsimp only [sk, sIdx, N]; omega
        exact ((LinearMap.continuous_of_finiteDimensional sys.B.toEuclideanLin).measurable.comp
          (hu_mem _ hlt)).add (measurable_inr_blockSigma 0 ⟨sIdx j.1, hlt, Or.inr rfl⟩)
    have hV_meas : Measurable[TauCeti.Probability.blockSigma Z2 S₂] (η_back k) :=
      ((LinearMap.continuous_of_finiteDimensional sys.B.toEuclideanLin).measurable.comp
        (measurable_inl_blockSigma 0 (Set.mem_insert (Sum.inl sk) _))).add
        (measurable_inr_blockSigma 0 (Set.mem_insert_of_mem _ (Set.mem_singleton (Sum.inr sk))))
    exact indepFun_blockSigma hZ2_ind hZ2_meas hdisj hU_meas hV_meas
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measure_abs_sum_inner_gt_le_of_indep_isSubgaussianVec hσ_eff_pos.le hK_back_pos.le
      hη_subG hη_meas hx_meas hx_norm hind_step hδ'_pos hδ'_lt)
  change σ_eff * K_back * Real.sqrt (2 * (N : ℝ) * Real.log (2 / δ')) <
    ⟪θ, (preTruncationBiasMatrix sys _ _ L T).toEuclideanLin ν⟫_ℝ at hω
  rw [hinner_eq ω] at hω; exact hω.trans_le (le_abs_self _)

/-- High-probability operator-norm bound on `truncationBiasMatrix`
(`\label{prop:truncation bias}`, `main.tex:1545`). -/
theorem measure_norm_truncationBiasMatrix_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p m L T : ℕ} (hp : 1 ≤ p) (hLT : L ≤ T)
    (sys : BilinearDynamics n p m) {κ ρ σ δ : ℝ}
    (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hstab : sys.IsSphereUniformlyStable κ ρ)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hu_meas : ∀ t, Measurable (u t))
    (hw_meas : ∀ t, Measurable (w t))
    (hu_law : ∀ t, HasLaw (u t) (uniformScaledSphereMeasure p) μ)
    (hw_subG : ∀ t, IsSubgaussianVec (w t) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hu_ind : iIndepFun u μ)
    (hw_ind : iIndepFun w μ)
    (hind_uw : IndepFun (fun ω t ↦ u t ω) (fun ω t ↦ w t ω) μ) :
    1 - δ ≤ μ.real {ω |
      ‖truncationBiasMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) L T‖ ≤
        (5 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ ^ 2 * ρ ^ L / (1 - ρ)) *
          Real.sqrt ((T - L : ℕ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) *
            (Real.log (Real.exp 1 / δ) + n + (p + 1 : ℝ) ^ (L + 1)))} := by
  have hstab_raw := hstab
  rw [BilinearDynamics.isSphereUniformlyStable_iff,
    BilinearDynamics.isUniformlyStable_iff] at hstab
  obtain ⟨hκ, hρ0, hρ1, _, _⟩ := hstab
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  let Bnd : ℝ := (5 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ ^ 2 * ρ ^ L / (1 - ρ)) *
    Real.sqrt ((T - L : ℕ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) *
      (Real.log (Real.exp 1 / δ) + n + (p + 1 : ℝ) ^ (L + 1)))
  have hBnd_nn : 0 ≤ Bnd := by positivity
  rcases Nat.eq_or_lt_of_le hLT with rfl | hL_lt_T
  · have huniv : {ω | ‖truncationBiasMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) L L‖ ≤ Bnd} =
        Set.univ := by ext ω; simp [truncationBiasMatrix_eq_zero_of_le sys _ _ le_rfl, hBnd_nn]
    rw [huniv, probReal_univ]; linarith
  · let N : ℕ := T - L
    let d_u : ℕ := covariateDim p L
    let δ' : ℝ := δ / (9 : ℝ) ^ (d_u + n)
    have hδ'_pos : 0 < δ' := div_pos hδ0 (by positivity)
    have hδ'_lt : δ' < 1 := (div_le_self hδ0.le (one_le_pow₀ (by norm_num))).trans_lt hδ1
    let σ_eff : ℝ := (p : ℝ) * (‖sys.B‖ + σ)
    let K_back : ℝ := (κ ^ 2 * ρ ^ L / (1 - ρ)) * Real.sqrt ((p + 1 : ℝ) ^ (L + 1))
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    have hσ_eff_pos : 0 < σ_eff := mul_pos hp_pos (by positivity)
    have hK_back_pos : 0 < K_back := by positivity
    let r : ℝ := σ_eff * K_back * Real.sqrt (2 * (N : ℝ) * Real.log (2 / δ'))
    have hlog_pos : 0 < Real.log (2 / δ') := Real.log_pos (by rw [one_lt_div hδ'_pos]; linarith)
    have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hL_lt_T)
    have hr_pos : 0 < r := by positivity
    have hae_u : ∀ᵐ ω ∂μ, ∀ s ≤ T, ‖u s ω‖ = Real.sqrt p :=
      ae_le_all T fun s _ ↦ ae_norm_eq_sqrt_of_hasLaw_uniformScaledSphere (hu_law s)
    let Pmat : Ω → Matrix (CovariateIdx p L) (Fin n) ℝ := fun ω ↦
      preTruncationBiasMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) L T
    have htail : ∀ θ ∈ sphere (0 : EuclideanSpace ℝ (CovariateIdx p L)) 1,
        ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        μ.real {ω | r < ⟪θ, (Pmat ω).toEuclideanLin ν⟫_ℝ} ≤ δ' := fun θ hθ ν hν ↦
      truncationBias_block_tail hp hL_lt_T sys hσ hδ'_pos hδ'_lt h1ρ hκ hρ0 hstab_raw
        hu_meas hw_meas hu_law hw_subG hu_ind hw_ind hind_uw hae_u
        (mem_sphere_zero_iff_norm.mp hθ) (mem_sphere_zero_iff_norm.mp hν)
    have hnet : μ.real {ω | 2 * r < ‖Pmat ω‖} ≤ δ := by
      have h := measure_opNorm_gt_two_mul_le_nine_pow Pmat hr_pos hδ'_pos.le htail
      rw [card_covariateIdx, Fintype.card_fin] at h
      refine h.trans_eq ?_; change (9 : ℝ) ^ (d_u + n) * (δ / (9 : ℝ) ^ (d_u + n)) = δ; field_simp
    have h2r_le : (1 + ‖sys.C‖) * (2 * r) ≤ Bnd := by
      have hdiv_eq : 2 / δ' = 2 * (9 : ℝ) ^ (d_u + n) / δ := by simp only [δ']; field_simp
      let Lterm : ℝ := Real.log (Real.exp 1 / δ) + n + (p + 1 : ℝ) ^ (L + 1)
      have hlog_bd0 := two_mul_sqrt_two_mul_log_le (c := 1) le_rfl hδ0 hδ1 (N := (N : ℝ))
        (Nat.cast_nonneg N) (d_u + n) (extra := (n : ℝ) + (p + 1 : ℝ) ^ (L + 1)) (by
          have hdu_le : (d_u : ℝ) ≤ (p + 1 : ℝ) ^ (L + 1) := by
            exact_mod_cast covariateDim_le_pow (p := p) (L := L)
          push_cast; linarith)
      simp only [mul_one] at hlog_bd0; rw [← hdiv_eq] at hlog_bd0
      have hlog_bd : 2 * Real.sqrt (2 * (N : ℝ) * Real.log (2 / δ')) ≤
          Real.sqrt 24 * Real.sqrt ((N : ℝ) * Lterm) := by
        simpa only [add_assoc, Lterm] using hlog_bd0
      have h2sqrt6 : Real.sqrt 24 ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsqrt_p : (p : ℝ) * Real.sqrt ((p + 1 : ℝ) ^ (L + 1)) * Real.sqrt ((N : ℝ) * Lterm) =
          Real.sqrt ((T - L : ℕ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) * Lterm) := by
        calc (p : ℝ) * Real.sqrt ((p + 1 : ℝ) ^ (L + 1)) * Real.sqrt ((N : ℝ) * Lterm)
            = Real.sqrt ((p : ℝ) ^ 2) * Real.sqrt ((p + 1 : ℝ) ^ (L + 1)) *
                Real.sqrt ((N : ℝ) * Lterm) := by rw [Real.sqrt_sq hp_pos.le]
          _ = Real.sqrt ((T - L : ℕ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) * Lterm) := by
              rw [← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (by positivity)]
              congr 1; simp only [N]; ring
      calc (1 + ‖sys.C‖) * (2 * r)
          = (1 + ‖sys.C‖) * σ_eff * K_back *
              (2 * Real.sqrt (2 * (N : ℝ) * Real.log (2 / δ'))) := by dsimp only [r]; ring
        _ ≤ (1 + ‖sys.C‖) * σ_eff * K_back *
              (Real.sqrt 24 * Real.sqrt ((N : ℝ) * Lterm)) := by gcongr
        _ = (Real.sqrt 24 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ ^ 2 * ρ ^ L / (1 - ρ)) *
              ((p : ℝ) * Real.sqrt ((p + 1 : ℝ) ^ (L + 1)) *
                Real.sqrt ((N : ℝ) * Lterm)) := by dsimp only [σ_eff, K_back]; ring
        _ ≤ Bnd := by rw [hsqrt_p]; exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)
    have hP_meas : Measurable (fun ω ↦ ‖Pmat ω‖) :=
      continuous_norm.measurable.comp (measurable_preTruncationBiasMatrix sys hu_meas hw_meas L T)
    refine (probReal_le_of_compl_gt hP_meas le_rfl hnet).trans (measureReal_mono fun ω hω ↦ ?_)
    change ‖Pmat ω‖ ≤ 2 * r at hω
    calc ‖truncationBiasMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) L T‖
        ≤ ‖sys.C‖ * ‖Pmat ω‖ :=
          norm_truncationBiasMatrix_le_mul_preTruncationBiasMatrix sys _ _ L T
      _ ≤ (1 + ‖sys.C‖) * ‖Pmat ω‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (1 + ‖sys.C‖) * (2 * r) := mul_le_mul_of_nonneg_left hω (by positivity)
      _ ≤ Bnd := h2r_le

end TruncationBias

end Papers.arxiv_2501_07652
