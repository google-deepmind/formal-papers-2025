module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Krishna Kumar, Markos A. Katsoulakis, "Stability of Transformers
   under Layer Normalization", arXiv:2510.09904 (v2), https://arxiv.org/abs/2510.09904. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09904.MeanFieldControl

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Compactness.Compact

/-!
# Stability of Transformers under Layer Normalization: Pre-LN Ill-Posedness and Peri-LN Hamiltonian

Ill-posedness of Pre-LN mean-field control and well-posedness / closed-form Hamiltonian and
optimal velocity characterization of Peri-LN mean-field control from `arXiv:2510.09904v2`
(Kan et al., Sections 3.2--3.3 and Appendices F and H).

## Main declarations

- `mfcHamiltonian_zero_eq_zero`, `mfcHamiltonian_zero_eq_top`, `preLNAttn_unbounded`,
  `preLNFFN_unbounded`, `preLN_optimal_control_unbounded`, `preLN_optimal_control_unbounded_min`.
- `periVelocitySet`, `closedLnEllipsoid`, `closedPeriVelocitySet`, `periIndicator`,
  `closedPeriIndicator`, `closedPeriIndicator_isMFCAdmissible`,
  `closedPeriIndicator_sq_isMFCAdmissible`, `not_convex_epigraph_periIndicator`,
  `periIndicator_bellman`,
  `mfcHamiltonian_closedPeriIndicator_lt_top`, `mfcHamiltonian_periIndicator_lt_top`,
  `periOptMatrix`, `periOptMatrix_mem`, `frobenius_inner_periOptMatrix`,
  `mfcHamiltonian_periIndicator_eq`, `periOptMatrix_unique`, `periOptMatrix_neg_grad_apply`,
  `peri_bellman_optimal_velocity`, `periIndicator_subdiff_optimal_velocity`.

## Source correspondence

- Section 3.2 / Appendix F (`\label{thm:Pre-LN_illposed}`): `mfcHamiltonian_zero_eq_top`,
  `preLNAttn_unbounded`, `preLNFFN_unbounded`, `preLN_optimal_control_unbounded`.
- Section 3.3 / Appendix H (`\label{eq:U_Peri}`--`\label{eq:optimal_velocity_Peri}`):
  `periVelocitySet`, `periIndicator`, `closedPeriVelocitySet`, `closedPeriIndicator`,
  `periOptMatrix`, `mfcHamiltonian_periIndicator_eq`, `periOptMatrix_unique`,
  `peri_bellman_optimal_velocity` (stating the standard nonvanishing-column domain condition
  `∀ j, colVec P j ≠ 0` explicitly where `\label{eq:fjstar_Peri}` through
  `\label{eq:optimal_velocity_Peri}` normalize by `√(p_jᵀ Γ² p_j)`).

-/

@[expose] public section

namespace Papers.arxiv_2510_09904

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace NNReal Topology

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert _ _ hnot ih =>
    simp only [Finset.sum_insert hnot]
    exact (hf _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_add_smul_matrix {d n : ℕ} (dt : ℝ) :
    Continuous (fun p : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ ↦ p.1 + dt • p.2) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    let f1 : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ → ℝ := fun p ↦ p.1 i j
    let f2 : Matrix (Fin d) (Fin n) ℝ × Matrix (Fin d) (Fin n) ℝ → ℝ := fun p ↦ p.2 i j
    have hf1 : Continuous f1 := (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    have hf2 : Continuous f2 := (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    hf1.add (continuous_const.mul hf2)

private lemma isCompact_frobenius_norm_le {d n : ℕ} (B : ℝ) :
    IsCompact {V : Matrix (Fin d) (Fin n) ℝ | ‖V‖ ≤ B} := by
  let box : Set (Matrix (Fin d) (Fin n) ℝ) :=
    Set.univ.pi fun _ : Fin d ↦ Set.univ.pi fun _ : Fin n ↦ Icc (-B) B
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {V : Matrix (Fin d) (Fin n) ℝ | ‖V‖ ≤ B} ⊆ box := fun V hV i _ j _ ↦
    abs_le.mp ((Real.norm_eq_abs _ ▸ Matrix.norm_apply_le_frobenius_norm V i j).trans hV)
  by_cases hB : 0 ≤ B
  · have hclosed : IsClosed {V : Matrix (Fin d) (Fin n) ℝ | ‖V‖ ≤ B} := by
      have heq : {V : Matrix (Fin d) (Fin n) ℝ | ‖V‖ ≤ B} =
          (fun V : Matrix (Fin d) (Fin n) ℝ ↦ ∑ i : Fin d, ∑ j : Fin n, V i j ^ 2) ⁻¹'
            Iic (B ^ 2) := by
        ext V; simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iic, ← frobenius_norm_sq_eq_sum_sq]
        exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg V) h 2, fun h ↦ le_of_sq_le_sq h hB⟩
      rw [heq]
      exact isClosed_Iic.preimage (continuous_sum_finset _ _ fun i _ ↦
        continuous_sum_finset _ _ fun j _ ↦ ((continuous_apply j).comp (continuous_apply i)).pow 2)
    exact hbox.of_isClosed_subset hclosed hsub
  · have hemp : {V : Matrix (Fin d) (Fin n) ℝ | ‖V‖ ≤ B} = ∅ := by
      ext V; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]; linarith [norm_nonneg V]
    exact hemp ▸ isCompact_empty


/-! ### 5. Ill-Posedness of Pre-LN Training -/

section PreLNIllPosed

/-- Under zero running cost `L ≡ 0`, the Hamiltonian at `P = 0` equals `0`. -/
theorem mfcHamiltonian_zero_eq_zero {d n : ℕ} :
    mfcHamiltonian (fun _ : Matrix (Fin d) (Fin n) ℝ ↦ (0 : EReal)) 0 = 0 := by
  simp only [mfcHamiltonian_apply, inner_zero_right, EReal.coe_zero, sub_zero, iSup_const]

/-- Under zero running cost `L ≡ 0`, the Hamiltonian at any nonzero momentum `P ≠ 0` is `⊤`. -/
theorem mfcHamiltonian_zero_eq_top {d n : ℕ} {P : Matrix (Fin d) (Fin n) ℝ} (hP : P ≠ 0) :
    mfcHamiltonian (fun _ : Matrix (Fin d) (Fin n) ℝ ↦ (0 : EReal)) P = ⊤ := by
  rw [mfcHamiltonian_apply, EReal.eq_top_iff_forall_lt]; intro r
  have hnorm_pos : 0 < ‖P‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hP)
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one r)) ?_
  refine (le_of_eq ?_).trans (le_iSup (fun V ↦ (⟪V, P⟫_ℝ : EReal) - 0) (((r + 1) / ‖P‖ ^ 2) • P))
  rw [sub_zero, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    EReal.coe_eq_coe_iff]; field_simp

private lemma preLN_nonzero_of_coordVar_pos {d n : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    {X : Matrix (Fin d) (Fin n) ℝ} {j0 : Fin n}
    (hvar : 0 < NeuralNetwork.coordVar (colVec X j0)) :
    layerNormAffineMat eps (⟨1, 0⟩ : NeuralNetwork.LayerNormAffine d) X ≠ 0 := by
  intro hzero; have hden_pos := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hvar heps)
  have hcol : (⟨1, 0⟩ : NeuralNetwork.LayerNormAffine d).eval eps (colVec X j0) = 0 := by
    have := congrArg (fun M ↦ colVec M j0) hzero; simpa [colVec_layerNormAffineMat] using this
  have hdev : ∀ r : Fin d, X r j0 - NeuralNetwork.coordMean (colVec X j0) = 0 := fun r ↦ by
    have hr := congrFun hcol r
    rw [NeuralNetwork.LayerNormAffine.eval_apply, NeuralNetwork.layerNorm_apply, colVec_apply] at hr
    simpa [hden_pos.ne'] using hr
  linarith [show NeuralNetwork.coordVar (colVec X j0) = 0 by
    rw [NeuralNetwork.coordVar_def]; simp [colVec_apply, hdev]]

private lemma sum_mul_exp_pos_of_sum_zero_ne_zero {n : ℕ} {u : Fin n → ℝ}
    (hsum : ∑ l : Fin n, u l = 0) {j0 : Fin n} (hj0 : u j0 ≠ 0) :
    0 < ∑ l : Fin n, u l * Real.exp (u l) := by
  have hnn : ∀ l : Fin n, 0 ≤ u l * (Real.exp (u l) - 1) := fun l ↦ by
    rcases lt_trichotomy (u l) 0 with h | h | h
    · exact (mul_pos_of_neg_of_neg h (sub_neg.mpr (Real.exp_lt_one_iff.mpr h))).le
    · simp [h]
    · exact (mul_pos h (sub_pos.mpr (Real.one_lt_exp_iff.mpr h))).le
  have hpos : 0 < u j0 * (Real.exp (u j0) - 1) := by
    rcases lt_or_gt_of_ne hj0 with h | h
    · exact mul_pos_of_neg_of_neg h (sub_neg.mpr (Real.exp_lt_one_iff.mpr h))
    · exact mul_pos h (sub_pos.mpr (Real.one_lt_exp_iff.mpr h))
  have hid : ∑ l : Fin n, u l * Real.exp (u l) = ∑ l : Fin n, u l * (Real.exp (u l) - 1) := by
    calc ∑ l : Fin n, u l * Real.exp (u l)
        = ∑ l : Fin n, (u l * (Real.exp (u l) - 1) + u l) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ l : Fin n, u l * (Real.exp (u l) - 1) := by rw [Finset.sum_add_distrib, hsum, add_zero]
  exact hid ▸ Finset.sum_pos' (fun l _ ↦ hnn l) ⟨j0, Finset.mem_univ j0, hpos⟩

/-- Parametric unboundedness of Pre-LN self-attention for `0 ≤ eps`, `0 < d, k, H`, and any
matrix `X` having a nonconstant column. -/
theorem preLNAttn_unbounded {d n k H d_ff : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (hd : 0 < d) (hk : 0 < k) (hH : 0 < H) (X : Matrix (Fin d) (Fin n) ℝ) {j0 : Fin n}
    (hvar : 0 < NeuralNetwork.coordVar (colVec X j0)) (R : ℝ) :
    ∃ blk : PreLNBlock d k H d_ff, R ≤ ‖preLNAttn eps blk X‖ := by
  have hn : 0 < n := Fin.pos j0
  let ln : NeuralNetwork.LayerNormAffine d := ⟨1, 0⟩
  let Z : Matrix (Fin d) (Fin n) ℝ := layerNormAffineMat eps ln X
  obtain ⟨r0, j1, hZr0⟩ : ∃ r0 : Fin d, ∃ j1 : Fin n, Z r0 j1 ≠ 0 := by
    by_contra h; push Not at h
    exact preLN_nonzero_of_coordVar_pos heps hvar (Matrix.ext fun r j ↦ h r j)
  let r_zero : Fin d := ⟨0, hd⟩; let a_zero : Fin k := ⟨0, hk⟩; let h_zero : Fin H := ⟨0, hH⟩
  let V0 : Matrix (Fin k) (Fin d) ℝ := Matrix.of fun a r ↦ if a = a_zero ∧ r = r0 then 1 else 0
  let W_unit : Matrix (Fin d) (Fin k) ℝ :=
    Matrix.of fun r a ↦ if r = r_zero ∧ a = a_zero then 1 else 0
  have hW : ∀ l : Fin n, (W_unit * V0 * Z) r_zero l = Z r0 l := fun l ↦ by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hVZ : ∀ a : Fin k, (V0 * Z) a l = if a = a_zero then Z r0 l else 0 := fun a ↦ by
      rw [Matrix.mul_apply]; by_cases ha : a = a_zero <;> simp [V0, ha]
    simp_rw [hVZ]; simp [W_unit]
  have h_exists_QK : ∃ Q0 K0 : Matrix (Fin k) (Fin d) ℝ,
      selfAttnHead ⟨Q0, K0, V0, W_unit⟩ Z r_zero j1 ≠ 0 := by
    by_cases hsum : ∑ l : Fin n, Z r0 l = 0
    · let Q0 : Matrix (Fin k) (Fin d) ℝ :=
        Matrix.of fun a r ↦ if a = a_zero ∧ r = r0 then Real.sqrt k / Z r0 j1 else 0
      let K0 : Matrix (Fin k) (Fin d) ℝ := Matrix.of fun a r ↦ if a = a_zero ∧ r = r0 then 1 else 0
      refine ⟨Q0, K0, ?_⟩
      have hscore : (fun l : Fin n ↦ attnScoreMat ⟨Q0, K0, V0, W_unit⟩ Z l j1) =
          fun l ↦ Z r0 l := funext fun l ↦ by
        rw [attnScoreMat_apply, Matrix.mul_apply]
        have h1 : ∀ a : Fin k, (K0 * Z)ᵀ l a = if a = a_zero then Z r0 l else 0 := fun a ↦ by
          rw [Matrix.transpose_apply, Matrix.mul_apply]; by_cases ha : a = a_zero <;> simp [K0, ha]
        have h2 : ∀ a : Fin k, (Q0 * Z) a j1 =
            if a = a_zero then Real.sqrt k / Z r0 j1 * Z r0 j1 else 0 := fun a ↦ by
          rw [Matrix.mul_apply]; by_cases ha : a = a_zero <;> simp [Q0, ha]
        simp_rw [h1, h2]
        simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, div_mul_cancel₀ _ hZr0]
        rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne']
      have hval : selfAttnHead ⟨Q0, K0, V0, W_unit⟩ Z r_zero j1 =
          (∑ l : Fin n, Z r0 l * Real.exp (Z r0 l)) / ∑ l : Fin n, Real.exp (Z r0 l) := by
        rw [selfAttnHead_apply, Matrix.mul_apply]
        simp_rw [hW, attnWeightsMat_apply, hscore, Finset.softmax_apply, mul_div_assoc',
          ← Finset.sum_div]
      rw [hval]
      exact (div_pos (sum_mul_exp_pos_of_sum_zero_ne_zero hsum hZr0)
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j1, Finset.mem_univ j1⟩)).ne'
    · refine ⟨0, 0, ?_⟩
      have hscore : (fun l' : Fin n ↦ attnScoreMat ⟨0, 0, V0, W_unit⟩ Z l' j1) = fun _ ↦ 0 :=
        funext fun l' ↦ by simp [attnScoreMat_apply]
      have hsoft : ∀ l : Fin n, attnWeightsMat ⟨0, 0, V0, W_unit⟩ Z l j1 = (n : ℝ)⁻¹ := fun l ↦ by
        rw [attnWeightsMat_apply, hscore, Finset.softmax_const ⟨j1, Finset.mem_univ j1⟩ 0]; simp
      have hval : selfAttnHead ⟨0, 0, V0, W_unit⟩ Z r_zero j1 =
          (∑ l : Fin n, Z r0 l) * (n : ℝ)⁻¹ := by
        rw [selfAttnHead_apply, Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [hW l, hsoft l]
      rw [hval]; exact mul_ne_zero hsum (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
  obtain ⟨Q0, K0, hnonzero⟩ := h_exists_QK
  let val := selfAttnHead ⟨Q0, K0, V0, W_unit⟩ Z r_zero j1; let c : ℝ := max R 0 / |val|
  let mha : MultiHeadAttn d k H :=
    ⟨fun h ↦ if h = h_zero then ⟨Q0, K0, V0, c • W_unit⟩ else ⟨0, 0, 0, 0⟩⟩
  let blk : PreLNBlock d k H d_ff := ⟨ln, mha, ln, ⟨0, 0, Real.tanh⟩⟩
  refine ⟨blk, ?_⟩
  have hattn_entry : preLNAttn eps blk X r_zero j1 = c * val := by
    rw [preLNAttn_def, selfAttnMat_apply]
    change (∑ h : Fin H, selfAttnHead (mha.heads h) Z r_zero j1) = c * val
    have hsum_h : ∀ h : Fin H, selfAttnHead (mha.heads h) Z r_zero j1 =
        if h = h_zero then c * val else 0 := fun h ↦ by
      by_cases hh : h = h_zero
      · subst hh
        have hwt : attnWeightsMat ⟨Q0, K0, V0, c • W_unit⟩ Z =
            attnWeightsMat ⟨Q0, K0, V0, W_unit⟩ Z := rfl
        simp only [mha, ite_true, selfAttnHead_apply, Matrix.smul_mul, hwt, val]
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      · simp [mha, hh, selfAttnHead_apply]
    simp_rw [hsum_h]; simp
  have hnorm_le := Matrix.norm_apply_le_frobenius_norm (preLNAttn eps blk X) r_zero j1
  rw [hattn_entry, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (le_max_right R 0)
    (abs_nonneg val)), div_mul_cancel₀ _ (abs_ne_zero.mpr hnonzero)] at hnorm_le
  exact (le_max_left R 0).trans hnorm_le

/-- Parametric unboundedness of Pre-LN feed-forward network for `0 ≤ eps`, `0 < d, d_ff`, and
any matrix `X` having a nonconstant column (with `Real.tanh` activation). -/
theorem preLNFFN_unbounded {d n k H d_ff : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (hd : 0 < d) (hd_ff : 0 < d_ff) (X : Matrix (Fin d) (Fin n) ℝ) {j0 : Fin n}
    (hvar : 0 < NeuralNetwork.coordVar (colVec X j0)) (R : ℝ) :
    ∃ blk : PreLNBlock d k H d_ff, R ≤ ‖preLNFFN eps blk X‖ := by
  let ln : NeuralNetwork.LayerNormAffine d := ⟨1, 0⟩
  let Z : Matrix (Fin d) (Fin n) ℝ := layerNormAffineMat eps ln X
  obtain ⟨r0, j1, hZr0⟩ : ∃ r0 : Fin d, ∃ j1 : Fin n, Z r0 j1 ≠ 0 := by
    by_contra h; push Not at h
    exact preLN_nonzero_of_coordVar_pos heps hvar (Matrix.ext fun r j ↦ h r j)
  let r_zero : Fin d := ⟨0, hd⟩; let a_zero : Fin d_ff := ⟨0, hd_ff⟩
  let W1 : Matrix (Fin d_ff) (Fin d) ℝ := Matrix.of fun a r ↦ if a = a_zero ∧ r = r0 then 1 else 0
  have htanh_ne : Real.tanh (Z r0 j1) ≠ 0 := by
    intro ht0; rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at ht0
    rcases ht0 with hs | hc
    · rw [Real.sinh_eq_zero] at hs; exact hZr0 hs
    · exact (Real.cosh_pos _).ne' hc
  let c : ℝ := max R 0 / |Real.tanh (Z r0 j1)|
  let W2 : Matrix (Fin d) (Fin d_ff) ℝ :=
    Matrix.of fun r a ↦ if r = r_zero ∧ a = a_zero then c else 0
  let blk : PreLNBlock d k H d_ff :=
    ⟨ln, ⟨fun _ ↦ ⟨0, 0, 0, 0⟩⟩, ln, ⟨W1, W2, Real.tanh⟩⟩
  refine ⟨blk, ?_⟩
  have hffn_entry : preLNFFN eps blk X r_zero j1 = c * Real.tanh (Z r0 j1) := by
    rw [preLNFFN_def, ffnMat_apply, ffnVec_apply]
    simp only [blk, Matrix.mulVec, dotProduct, NeuralNetwork.multidimAct_apply]
    rw [Finset.sum_eq_single a_zero (fun b _ hb ↦ by simp [W2, hb]) (by simp)]
    have hZ_sum :
        ∑ x : Fin d, W1 a_zero x * colVec (layerNormAffineMat eps ln X) j1 x = Z r0 j1 := by
      simp [W1, Z]
    simp only [W2, Matrix.of_apply, hZ_sum]; simp
  have hnorm_le := Matrix.norm_apply_le_frobenius_norm (preLNFFN eps blk X) r_zero j1
  rw [hffn_entry, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (le_max_right R 0)
    (abs_nonneg _)), div_mul_cancel₀ _ (abs_ne_zero.mpr htanh_ne)] at hnorm_le
  exact (le_max_left R 0).trans hnorm_le

/-- Unboundedness of optimal controls under Pre-LN (`L ≡ 0`, `K ≥ 2`): perturbing any policy `f`
by `+V, -V` at steps `0, 1` preserves the terminal state and total cost while making
`‖f' 0 X0‖ ≥ R`. -/
theorem preLN_optimal_control_unbounded {K d n : ℕ} {Y : Type*}
    (hd : 0 < d) (hn : 0 < n) (hK : 2 ≤ K) {dt : ℝ}
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (y : Y) (X0 : Matrix (Fin d) (Fin n) ℝ)
    (f : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ) (R : ℝ) :
    ∃ f' : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ,
      trajCost G (fun _ _ ↦ (0 : EReal)) dt y f' X0 =
        trajCost G (fun _ _ ↦ (0 : EReal)) dt y f X0 ∧ R ≤ ‖f' ⟨0, by omega⟩ X0‖ := by
  let i0 : Fin K := ⟨0, by omega⟩; let i1 : Fin K := ⟨1, by omega⟩
  let U : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun r j ↦ if r = ⟨0, hd⟩ ∧ j = ⟨0, hn⟩ then 1 else 0
  have hU_norm : ‖U‖ = 1 := by
    have hsq : ‖U‖ ^ 2 = 1 := by
      rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_eq_single ⟨0, hd⟩ (fun r _ hr ↦
        Finset.sum_eq_zero fun j _ ↦ by simp [U, hr]) (by simp),
        Finset.sum_eq_single ⟨0, hn⟩ (fun j _ hj ↦ by simp [U, hj]) (by simp)]
      simp [U]
    nlinarith [norm_nonneg U]
  let c : ℝ := max R 0 + ‖f i0 X0‖; let V : Matrix (Fin d) (Fin n) ℝ := c • U
  let X1 : Matrix (Fin d) (Fin n) ℝ := X0 + dt • f i0 X0
  let f' : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ := fun i Z ↦
    if i = i0 then f i0 X0 + V else if i = i1 then f i1 X1 - V else f i Z
  have hstate : ∀ m : ℕ, 2 ≤ m → mfcStateFrom dt f' 0 X0 m = mfcStateFrom dt f 0 X0 m := by
    intro m hm; obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction q with
    | zero =>
      simp only [zero_add]
      have h1f' : mfcStateFrom dt f' 0 X0 1 = X1 + dt • V := by
        rw [mfcStateFrom_succ dt f' 0 X0 (Nat.zero_le _) (by omega), mfcStateFrom_self]
        change X0 + dt • f' i0 X0 = X1 + dt • V; simp only [f', ite_true, X1, smul_add]; abel
      have h1f : mfcStateFrom dt f 0 X0 1 = X1 := by
        rw [mfcStateFrom_succ dt f 0 X0 (Nat.zero_le _) (by omega), mfcStateFrom_self]
      rw [mfcStateFrom_succ dt f' 0 X0 (Nat.zero_le _) (by omega),
        mfcStateFrom_succ dt f 0 X0 (Nat.zero_le _) (by omega), h1f', h1f]
      have hi1_ne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
      change (X1 + dt • V) + dt • f' i1 (X1 + dt • V) = X1 + dt • f i1 X1
      simp only [f', ite_eq_right hi1_ne, ite_true, smul_sub]; abel
    | succ q ih =>
      have ih' := ih (Nat.le_add_left 2 q); rw [show q + 1 + 2 = (q + 2) + 1 by omega]
      by_cases hlt : q + 2 < K
      · rw [mfcStateFrom_succ dt f' 0 X0 (Nat.zero_le _) hlt,
          mfcStateFrom_succ dt f 0 X0 (Nat.zero_le _) hlt, ih']
        have hne0 : (⟨q + 2, hlt⟩ : Fin K) ≠ i0 := by simp [i0, Fin.ext_iff]
        have hne1 : (⟨q + 2, hlt⟩ : Fin K) ≠ i1 := by simp [i1, Fin.ext_iff]
        simp [f', hne0, hne1]
      · have hle := Nat.le_of_not_lt hlt
        rw [mfcStateFrom_succ_ge dt f' 0 X0 (Nat.zero_le _) hle,
          mfcStateFrom_succ_ge dt f 0 X0 (Nat.zero_le _) hle, ih']
  refine ⟨f', ?_, ?_⟩
  · have hlast : mfcState dt f' X0 (Fin.last K) = mfcState dt f X0 (Fin.last K) := by
      rw [mfcState_def, mfcState_def, Fin.val_last]; exact hstate K hK
    rw [trajCost_def, trajCost_def]
    simp only [hlast, Finset.sum_const_zero, mul_zero, add_zero]
  · change R ≤ ‖f' i0 X0‖
    have hV_norm : ‖V‖ = c := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (le_max_right R 0) (norm_nonneg _)), hU_norm, mul_one]
    have htri : ‖V‖ - ‖f i0 X0‖ ≤ ‖f i0 X0 + V‖ := by
      have := norm_sub_le (f i0 X0 + V) (f i0 X0); rw [add_sub_cancel_left] at this; linarith
    simp only [f', ite_true]; linarith [le_max_left R 0, hV_norm]

/-- If `G (·, y)` attains its global minimum at `X_min`, Pre-LN optimal controls exist with
arbitrarily large initial velocity norm `‖f' 0 X0‖ ≥ R`. -/
theorem preLN_optimal_control_unbounded_min {K d n : ℕ} {Y : Type*}
    (hd : 0 < d) (hn : 0 < n) (hK : 2 ≤ K) {dt : ℝ} (hdt : dt ≠ 0)
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (y : Y) (X0 X_min : Matrix (Fin d) (Fin n) ℝ)
    (hmin : ∀ X : Matrix (Fin d) (Fin n) ℝ, G X_min y ≤ G X y) (R : ℝ) :
    ∃ f' : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ,
      trajCost G (fun (_ : Fin K) _ ↦ (0 : EReal)) dt y f' X0 =
        optTrajCost G (fun (_ : Fin K) _ ↦ (0 : EReal)) dt y X0 ∧
      R ≤ ‖f' ⟨0, by omega⟩ X0‖ := by
  let f_base : Fin K → Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ :=
    fun i _ ↦ if i.val = 0 then (1 / dt) • (X_min - X0) else 0
  have hstate_K : mfcState dt f_base X0 (Fin.last K) = X_min := by
    have hge1 : ∀ m : ℕ, 1 ≤ m → m ≤ K → mfcStateFrom dt f_base 0 X0 m = X_min := by
      intro m hm1 hmK; obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      induction q with
      | zero =>
        rw [zero_add, mfcStateFrom_succ dt f_base 0 X0 (Nat.zero_le _) (by omega),
          mfcStateFrom_self]
        simp only [f_base, ↓reduceIte, smul_smul, one_div, mul_inv_cancel₀ hdt, one_smul,
          add_sub_cancel]
      | succ q ih =>
        have hqK : q + 1 < K := by omega
        rw [show q + 1 + 1 = (q + 1) + 1 by omega,
          mfcStateFrom_succ dt f_base 0 X0 (Nat.zero_le _) hqK, ih (Nat.le_add_left 1 q) hqK.le]
        simp [f_base]
    rw [mfcState_def, Fin.val_last]; exact hge1 K (by omega) le_rfl
  have hopt_base : trajCost G (fun (_ : Fin K) _ ↦ (0 : EReal)) dt y f_base X0 =
      optTrajCost G (fun (_ : Fin K) _ ↦ (0 : EReal)) dt y X0 := by
    refine le_antisymm (le_iInf fun f ↦ ?_) (iInf_le _ f_base)
    rw [trajCost_def, trajCost_def]
    simp only [hstate_K, Finset.sum_const_zero, mul_zero, add_zero, EReal.coe_le_coe_iff]
    exact hmin _
  obtain ⟨f', hf'_eq, hf'_norm⟩ :=
    preLN_optimal_control_unbounded (K := K) hd hn hK (dt := dt) G y X0 f_base R
  exact ⟨f', hf'_eq.trans hopt_base, hf'_norm⟩

end PreLNIllPosed

/-! ### 6. Peri-LN Ellipsoid Hamiltonian and Optimal Velocity -/

section PeriLNHamiltonian

/-- Admissible Peri-LN velocity set `{V | ∀ j, colVec V j ∈ lnEllipsoid γ β}`. -/
def periVelocitySet {d n : ℕ} (γ β : Fin d → ℝ) : Set (Matrix (Fin d) (Fin n) ℝ) :=
  {V | ∀ j : Fin n, colVec V j ∈ lnEllipsoid γ β}

@[simp, grind =]
lemma mem_periVelocitySet_iff {d n : ℕ} {γ β : Fin d → ℝ} {V : Matrix (Fin d) (Fin n) ℝ} :
    V ∈ periVelocitySet γ β ↔ ∀ j : Fin n, ∑ l : Fin d, (V l j - β l) ^ 2 / γ l ^ 2 = d := by
  simp only [periVelocitySet, Set.mem_ofPred_eq, mem_lnEllipsoid_iff, colVec_apply]

/-- Closed solid LayerNorm ellipsoid `{z : Fin d → ℝ | ∑ l, (z l - β l)^2 / γ l^2 ≤ d}`. -/
def closedLnEllipsoid {d : ℕ} (γ β : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {z | ∑ l : Fin d, (z l - β l) ^ 2 / γ l ^ 2 ≤ (d : ℝ)}

/-- Closed solid Peri-LN velocity set `{V | ∀ j, colVec V j ∈ closedLnEllipsoid γ β}`. -/
def closedPeriVelocitySet {d n : ℕ} (γ β : Fin d → ℝ) : Set (Matrix (Fin d) (Fin n) ℝ) :=
  {V | ∀ j : Fin n, colVec V j ∈ closedLnEllipsoid γ β}

@[simp, grind =]
lemma mem_closedPeriVelocitySet_iff {d n : ℕ} {γ β : Fin d → ℝ} {V : Matrix (Fin d) (Fin n) ℝ} :
    V ∈ closedPeriVelocitySet γ β ↔
      ∀ j : Fin n, ∑ l : Fin d, (V l j - β l) ^ 2 / γ l ^ 2 ≤ d := by
  simp only [closedPeriVelocitySet, Set.mem_ofPred_eq, closedLnEllipsoid, colVec_apply]

lemma periVelocitySet_subset_closed {d n : ℕ} (γ β : Fin d → ℝ) :
    periVelocitySet (n := n) γ β ⊆ closedPeriVelocitySet (n := n) γ β := fun _ hV j ↦
  le_of_eq (mem_periVelocitySet_iff.mp hV j)

/-- Extended-real indicator function of `periVelocitySet γ β` (`0` on set, `⊤` outside). -/
noncomputable def periIndicator {d n : ℕ} (γ β : Fin d → ℝ)
    (V : Matrix (Fin d) (Fin n) ℝ) : EReal :=
  let _ := Classical.propDecidable (V ∈ periVelocitySet γ β)
  if V ∈ periVelocitySet γ β then 0 else ⊤

lemma periIndicator_of_mem {d n : ℕ} {γ β : Fin d → ℝ} {V : Matrix (Fin d) (Fin n) ℝ}
    (hV : V ∈ periVelocitySet γ β) : periIndicator γ β V = 0 := by
  unfold periIndicator; exact ite_eq_left hV

lemma periIndicator_of_notMem {d n : ℕ} {γ β : Fin d → ℝ} {V : Matrix (Fin d) (Fin n) ℝ}
    (hV : V ∉ periVelocitySet γ β) : periIndicator γ β V = ⊤ := by
  unfold periIndicator; exact ite_eq_right hV

lemma periIndicator_nonneg {d n : ℕ} (γ β : Fin d → ℝ) (V : Matrix (Fin d) (Fin n) ℝ) :
    0 ≤ periIndicator γ β V := by
  by_cases hV : V ∈ periVelocitySet γ β <;>
    simp [periIndicator_of_mem, periIndicator_of_notMem, hV]

/-- Extended-real indicator function of the closed solid ellipsoid `closedPeriVelocitySet γ β`. -/
noncomputable def closedPeriIndicator {d n : ℕ} (γ β : Fin d → ℝ)
    (V : Matrix (Fin d) (Fin n) ℝ) : EReal :=
  let _ := Classical.propDecidable (V ∈ closedPeriVelocitySet γ β)
  if V ∈ closedPeriVelocitySet γ β then 0 else ⊤

lemma closedPeriIndicator_of_mem {d n : ℕ} {γ β : Fin d → ℝ} {V : Matrix (Fin d) (Fin n) ℝ}
    (hV : V ∈ closedPeriVelocitySet γ β) : closedPeriIndicator γ β V = 0 := by
  unfold closedPeriIndicator; exact ite_eq_left hV

lemma closedPeriIndicator_of_notMem {d n : ℕ} {γ β : Fin d → ℝ} {V : Matrix (Fin d) (Fin n) ℝ}
    (hV : V ∉ closedPeriVelocitySet γ β) : closedPeriIndicator γ β V = ⊤ := by
  unfold closedPeriIndicator; exact ite_eq_right hV

lemma closedPeriIndicator_nonneg {d n : ℕ} (γ β : Fin d → ℝ) (V : Matrix (Fin d) (Fin n) ℝ) :
    0 ≤ closedPeriIndicator γ β V := by
  by_cases hV : V ∈ closedPeriVelocitySet γ β <;>
    simp [closedPeriIndicator_of_mem, closedPeriIndicator_of_notMem, hV]

private lemma isClosed_indicator_lsc {E : Type*} [TopologicalSpace E] {S : Set E}
    (hS : IsClosed S) (f : E → EReal) (hf_mem : ∀ x ∈ S, f x = 0)
    (hf_not : ∀ x ∉ S, f x = ⊤) : LowerSemicontinuous f := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  rcases lt_trichotomy y (0 : EReal) with hy_neg | rfl | hy_pos
  · have hemp : f ⁻¹' Iic y = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      by_cases hx : x ∈ S
      · rw [hf_mem x hx]; exact hy_neg
      · rw [hf_not x hx]; exact hy_neg.trans (EReal.coe_lt_top 0)
    exact hemp ▸ isClosed_empty
  · have heq : f ⁻¹' Iic (0 : EReal) = S := by
      ext x; by_cases hx : x ∈ S <;> simp [hx, hf_mem, hf_not]
    exact heq ▸ hS
  · by_cases hy_top : y = ⊤
    · subst hy_top; simp only [Iic_top, preimage_univ, isClosed_univ]
    · have heq : f ⁻¹' Iic y = S := by
        ext x; by_cases hx : x ∈ S <;> simp [hx, hf_mem, hf_not, hy_pos.le, hy_top]
      exact heq ▸ hS

private lemma closedPeriVelocitySet_norm_bound {d n : ℕ} {γ : Fin d → ℝ}
    (hγ : ∀ r : Fin d, γ r ≠ 0) (β : Fin d → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ V ∈ closedPeriVelocitySet (n := n) γ β, ‖V‖ ≤ B := by
  let B : ℝ := Real.sqrt (∑ j : Fin n, ∑ l : Fin d, (|β l| + Real.sqrt d * |γ l|) ^ 2)
  refine ⟨B, Real.sqrt_nonneg _, fun V hV ↦ ?_⟩; rw [mem_closedPeriVelocitySet_iff] at hV
  have hsq : ‖V‖ ^ 2 ≤ B ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_colVec, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ ?_; rw [colVec_apply]
    have hterm : (V l j - β l) ^ 2 / γ l ^ 2 ≤ (d : ℝ) :=
      (Finset.single_le_sum (fun r _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ l)).trans (hV j)
    have hsq_diff : (V l j - β l) ^ 2 ≤ (Real.sqrt d * |γ l|) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), sq_abs]
      exact (div_le_iff₀ (sq_pos_iff.mpr (hγ l))).mp hterm
    have habs_diff : |V l j - β l| ≤ Real.sqrt d * |γ l| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))]
      exact Real.sqrt_le_sqrt hsq_diff
    have habs : |V l j| ≤ |β l| + Real.sqrt d * |γ l| := by
      have htri := abs_add_le (V l j - β l) (β l); rw [sub_add_cancel] at htri; linarith
    rw [← sq_abs (V l j)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

private lemma quad_sum_continuous {d n : ℕ} (γ β : Fin d → ℝ) (j : Fin n) :
    Continuous (fun V : Matrix (Fin d) (Fin n) ℝ ↦ ∑ l : Fin d, (V l j - β l) ^ 2 / γ l ^ 2) :=
  continuous_sum_finset _ _ fun l _ ↦
    ((((continuous_apply j).comp (continuous_apply l :
      Continuous (fun V : Matrix (Fin d) (Fin n) ℝ ↦ V l))).sub continuous_const).pow 2).div_const
      _

/-- `closedPeriVelocitySet γ β` is closed in `Matrix (Fin d) (Fin n) ℝ`. -/
theorem closedPeriVelocitySet_isClosed {d : ℕ} (n : ℕ) (γ β : Fin d → ℝ) :
    IsClosed (closedPeriVelocitySet (n := n) γ β) := by
  have heq : closedPeriVelocitySet (n := n) γ β =
      ⋂ j : Fin n, (fun V : Matrix (Fin d) (Fin n) ℝ ↦
        ∑ l : Fin d, (V l j - β l) ^ 2 / γ l ^ 2) ⁻¹' Iic (d : ℝ) := by ext V; simp
  exact heq ▸ isClosed_iInter fun j ↦ isClosed_Iic.preimage (quad_sum_continuous γ β j)

/-- `periVelocitySet γ β` is closed in `Matrix (Fin d) (Fin n) ℝ`. -/
theorem periVelocitySet_isClosed {d : ℕ} (n : ℕ) (γ β : Fin d → ℝ) :
    IsClosed (periVelocitySet (n := n) γ β) := by
  have heq : periVelocitySet (n := n) γ β =
      ⋂ j : Fin n, (fun V : Matrix (Fin d) (Fin n) ℝ ↦
        ∑ l : Fin d, (V l j - β l) ^ 2 / γ l ^ 2) ⁻¹' {(d : ℝ)} := by ext V; simp
  exact heq ▸ isClosed_iInter fun j ↦ isClosed_singleton.preimage (quad_sum_continuous γ β j)

/-- `closedPeriVelocitySet γ β` is compact whenever `∀ r, γ r ≠ 0`. -/
theorem closedPeriVelocitySet_isCompact {d : ℕ} (n : ℕ) {γ : Fin d → ℝ}
    (hγ : ∀ r : Fin d, γ r ≠ 0) (β : Fin d → ℝ) :
    IsCompact (closedPeriVelocitySet (n := n) γ β) := by
  obtain ⟨B, _, hB⟩ := closedPeriVelocitySet_norm_bound (n := n) hγ β
  exact (isCompact_frobenius_norm_le B).of_isClosed_subset (closedPeriVelocitySet_isClosed n γ β) hB

/-- `periVelocitySet γ β` is compact whenever `∀ r, γ r ≠ 0`. -/
theorem periVelocitySet_isCompact {d : ℕ} (n : ℕ) {γ : Fin d → ℝ}
    (hγ : ∀ r : Fin d, γ r ≠ 0) (β : Fin d → ℝ) :
    IsCompact (periVelocitySet (n := n) γ β) :=
  (closedPeriVelocitySet_isCompact n hγ β).of_isClosed_subset (periVelocitySet_isClosed n γ β)
    (periVelocitySet_subset_closed γ β)

/-- `periVelocitySet γ β` is nonempty whenever `0 < d` and `∀ r, γ r ≠ 0`. -/
theorem periVelocitySet_nonempty {d : ℕ} (n : ℕ) (hd : 0 < d) {γ : Fin d → ℝ}
    (hγ : ∀ r : Fin d, γ r ≠ 0) (β : Fin d → ℝ) :
    (periVelocitySet (n := n) γ β).Nonempty := by
  let r0 : Fin d := ⟨0, hd⟩
  let z0 : Fin d → ℝ := fun r ↦ if r = r0 then β r0 + Real.sqrt d * γ r0 else β r
  refine ⟨ofColVecs (fun _ ↦ z0), mem_periVelocitySet_iff.mpr fun j ↦ ?_⟩
  have hsum : ∑ l : Fin d, (ofColVecs (fun _ : Fin n ↦ z0) l j - β l) ^ 2 / γ l ^ 2 =
      ∑ l : Fin d, if l = r0 then (d : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [ofColVecs_apply]
    by_cases hl : l = r0
    · subst hl; simp [z0, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
        mul_div_cancel_right₀ _ (pow_ne_zero 2 (hγ r0))]
    · simp [z0, hl]
  rw [hsum]; simp

/-- `closedPeriVelocitySet γ β` is convex. -/
theorem closedPeriVelocitySet_convex {d : ℕ} (n : ℕ) (γ β : Fin d → ℝ) :
    Convex ℝ (closedPeriVelocitySet (n := n) γ β) := by
  intro x hx y hy a b ha hb hab; rw [mem_closedPeriVelocitySet_iff] at hx hy ⊢; intro j
  have hle : ∑ l : Fin d, ((a • x + b • y) l j - β l) ^ 2 / γ l ^ 2 ≤
      a * (∑ l : Fin d, (x l j - β l) ^ 2 / γ l ^ 2) +
        b * (∑ l : Fin d, (y l j - β l) ^ 2 / γ l ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hsub : (a • x + b • y) l j - β l = a * (x l j - β l) + b * (y l j - β l) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc a * x l j + b * y l j - β l
          = a * x l j + b * y l j - (a + b) * β l := by rw [hab, one_mul]
        _ = a * (x l j - β l) + b * (y l j - β l) := by ring
    have hcs : (a * (x l j - β l) + b * (y l j - β l)) ^ 2 ≤
        a * (x l j - β l) ^ 2 + b * (y l j - β l) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x l j - β l) - (y l j - β l))), hab]
    have hdiv := div_le_div_of_nonneg_right (hsub ▸ hcs) (sq_nonneg (γ l))
    linarith [show (a * (x l j - β l) ^ 2 + b * (y l j - β l) ^ 2) / γ l ^ 2 =
      a * ((x l j - β l) ^ 2 / γ l ^ 2) + b * ((y l j - β l) ^ 2 / γ l ^ 2) by ring]
  exact hle.trans (by nlinarith [mul_le_mul_of_nonneg_left (hx j) ha,
    mul_le_mul_of_nonneg_left (hy j) hb, hab])

private lemma indicator_coercive_of_norm_bound {d n : ℕ} {S : Set (Matrix (Fin d) (Fin n) ℝ)}
    {f : Matrix (Fin d) (Fin n) ℝ → EReal} (hf_not : ∀ V ∉ S, f V = ⊤) (B : ℝ)
    (hB : ∀ V ∈ S, ‖V‖ ≤ B) :
    Tendsto (fun V : Matrix (Fin d) (Fin n) ℝ ↦ f V / (‖V‖ : EReal))
      (Filter.cocompact (Matrix (Fin d) (Fin n) ℝ)) (𝓝 ⊤) := by
  have hev : ∀ᶠ V : Matrix (Fin d) (Fin n) ℝ in Filter.cocompact (Matrix (Fin d) (Fin n) ℝ),
      f V / (‖V‖ : EReal) = ⊤ := by
    rw [Filter.eventually_iff, Filter.mem_cocompact]
    refine ⟨{V | ‖V‖ ≤ max B 0}, isCompact_frobenius_norm_le (max B 0), fun V hV ↦ ?_⟩
    change ¬ (‖V‖ ≤ max B 0) at hV; rw [not_le] at hV
    have hV_not : V ∉ S := fun hVS ↦ by linarith [hB V hVS, le_max_left B 0]
    have hnorm_pos : (0 : ℝ) < ‖V‖ := lt_of_le_of_lt (le_max_right B 0) hV
    change f V / (‖V‖ : EReal) = ⊤
    rw [hf_not V hV_not, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hnorm_pos)
      (EReal.coe_ne_top _)]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- The closed solid Peri-LN ellipsoid indicator `closedPeriIndicator γ β` satisfies all
admissibility assumptions `(A1)`--`(A4)` (`IsMFCAdmissible`) for any `γ` with `∀ r, γ r ≠ 0`
and any terminal cost `G` satisfying `(A4)`. -/
theorem closedPeriIndicator_isMFCAdmissible {K d n : ℕ} {Y : Type*}
    {γ : Fin d → ℝ} (hγ : ∀ r : Fin d, γ r ≠ 0) (β : Fin d → ℝ)
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (y : Y) (M : ℝ)
    (hG_cont : Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ G X y))
    (hM_pos : 0 < M) (hG_ge : ∀ X : Matrix (Fin d) (Fin n) ℝ, -M ≤ G X y) :
    IsMFCAdmissible (fun _ : Fin K ↦ closedPeriIndicator γ β) G y M where
  proper _ := ⟨ofColVecs (fun _ ↦ β), by
    have hmem : ofColVecs (fun _ : Fin n ↦ β) ∈ closedPeriVelocitySet γ β := by
      rw [mem_closedPeriVelocitySet_iff]; intro j; simp [Nat.cast_nonneg]
    simp [closedPeriIndicator_of_mem hmem]⟩
  convex _ := by
    have hepi : {p : Matrix (Fin d) (Fin n) ℝ × ℝ |
        closedPeriIndicator γ β p.1 ≤ (p.2 : EReal)} =
        closedPeriVelocitySet (n := n) γ β ×ˢ Set.Ici (0 : ℝ) := by
      ext ⟨V, t⟩
      by_cases hV : V ∈ closedPeriVelocitySet γ β <;>
        simp [hV, closedPeriIndicator_of_mem, closedPeriIndicator_of_notMem]
    exact hepi ▸ (closedPeriVelocitySet_convex n γ β).prod (convex_Ici 0)
  lsc _ := isClosed_indicator_lsc (closedPeriVelocitySet_isClosed n γ β) _
    (fun _ h ↦ closedPeriIndicator_of_mem h) (fun _ h ↦ closedPeriIndicator_of_notMem h)
  coercive _ := by
    obtain ⟨B, _, hB⟩ := closedPeriVelocitySet_norm_bound (n := n) hγ β
    exact indicator_coercive_of_norm_bound (fun _ h ↦ closedPeriIndicator_of_notMem h) B hB
  nonneg _ V := closedPeriIndicator_nonneg γ β V
  continuous_G := hG_cont; M_pos := hM_pos; G_ge := hG_ge

/-- Non-degenerate benchmark instantiation of `IsMFCAdmissible` on `closedPeriIndicator`. -/
theorem closedPeriIndicator_sq_isMFCAdmissible :
    IsMFCAdmissible (K := 2) (d := 3) (n := 2)
      (fun _ ↦ closedPeriIndicator (fun r : Fin 3 ↦ (r : ℝ) + 1)
        (fun r : Fin 3 ↦ (r : ℝ) + (1 / 2 : ℝ)))
      (fun (X : Matrix (Fin 3) (Fin 2) ℝ) (_ : Unit) ↦ ‖X‖ ^ 2) () 1 :=
  closedPeriIndicator_isMFCAdmissible (fun r ↦ by fin_cases r <;> norm_num) _ _ () 1
    (continuous_norm.pow 2) one_pos fun X ↦ by linarith [sq_nonneg ‖X‖]

/-- Counterexample demonstrating that the equality ellipsoid shell indicator `periIndicator γ β`
is NOT convex whenever `0 < d`, `0 < n`, and `∀ r, γ r ≠ 0`. -/
theorem not_convex_epigraph_periIndicator {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {γ : Fin d → ℝ} (hγ : ∀ r : Fin d, γ r ≠ 0) (β : Fin d → ℝ) :
    ¬ Convex ℝ {p : Matrix (Fin d) (Fin n) ℝ × ℝ | periIndicator γ β p.1 ≤ (p.2 : EReal)} := by
  intro hconv; let r0 : Fin d := ⟨0, hd⟩
  let V_pm : ℝ → Matrix (Fin d) (Fin n) ℝ := fun s ↦
    ofColVecs (fun _ r ↦ if r = r0 then β r0 + s * Real.sqrt d * γ r0 else β r)
  have hmem_pm : ∀ s : ℝ, s = 1 ∨ s = -1 → V_pm s ∈ periVelocitySet γ β := by
    intro s hs; rw [mem_periVelocitySet_iff]; intro j
    have hsum : ∑ l : Fin d, (V_pm s l j - β l) ^ 2 / γ l ^ 2 =
        ∑ l : Fin d, if l = r0 then (d : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [show V_pm s l j = _ from ofColVecs_apply _ l j]
      by_cases hl : l = r0
      · subst hl
        have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
        have hnum : (s * Real.sqrt d * γ r0) ^ 2 = d * γ r0 ^ 2 := by
          calc (s * Real.sqrt d * γ r0) ^ 2 = s ^ 2 * (Real.sqrt d) ^ 2 * γ r0 ^ 2 := by ring
            _ = d * γ r0 ^ 2 := by rw [hs2, Real.sq_sqrt (Nat.cast_nonneg d), one_mul]
        simp only [ite_true, add_sub_cancel_left]
        rw [hnum, mul_div_cancel_right₀ _ (pow_ne_zero 2 (hγ r0))]
      · simp [hl]
    rw [hsum]; simp
  have hp1 : (V_pm 1, (0 : ℝ)) ∈
      {p : Matrix (Fin d) (Fin n) ℝ × ℝ | periIndicator γ β p.1 ≤ (p.2 : EReal)} := by
    simp [periIndicator_of_mem (hmem_pm 1 (Or.inl rfl))]
  have hp2 : (V_pm (-1), (0 : ℝ)) ∈
      {p : Matrix (Fin d) (Fin n) ℝ × ℝ | periIndicator γ β p.1 ≤ (p.2 : EReal)} := by
    simp [periIndicator_of_mem (hmem_pm (-1) (Or.inr rfl))]
  have hmid := hconv hp1 hp2 (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid_val : (1 / 2 : ℝ) • V_pm 1 + (1 / 2 : ℝ) • V_pm (-1) = ofColVecs (fun _ ↦ β) := by
    ext r j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, V_pm, ofColVecs_apply]
    by_cases hr : r = r0 <;> simp [hr] <;> ring
  have hnot_mem : ofColVecs (fun _ : Fin n ↦ β) ∉ periVelocitySet γ β := by
    intro hm; have h0 := (mem_periVelocitySet_iff.mp hm) ⟨0, hn⟩
    simp only [ofColVecs_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, Finset.sum_const_zero] at h0
    linarith [show (0 : ℝ) < d from Nat.cast_pos.mpr hd]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, hmid_val, Set.mem_ofPred_eq,
    periIndicator_of_notMem hnot_mem, EReal.coe_zero, top_le_iff] at hmid
  exact EReal.zero_ne_top hmid

/-- Bellman recursion and attainment still hold for `periIndicator γ β` (without convexity) when
`0 < d`, `∀ r, γ r ≠ 0`, `0 < dt`, and `G` satisfies `(A4)`. -/
theorem periIndicator_bellman {K d n : ℕ} {Y : Type*} (hd : 0 < d)
    {γ : Fin d → ℝ} (hγ : ∀ r : Fin d, γ r ≠ 0) (β : Fin d → ℝ)
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (y : Y) {M : ℝ}
    (hG_cont : Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ G X y))
    (hG_ge : ∀ X : Matrix (Fin d) (Fin n) ℝ, -M ≤ G X y) {dt : ℝ} (hdt : 0 < dt) :
    let L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal := fun _ ↦ periIndicator γ β
    (∀ k ≤ K, ∀ X, -(M : EReal) ≤ valueFun G L dt y k X) ∧
    (∀ k ≤ K, ∀ X, valueFun G L dt y k X ≠ ⊤) ∧
    (∀ k ≤ K, LowerSemicontinuous (valueFun G L dt y k)) ∧
    (∀ (k : ℕ) (hk : k < K) (X : Matrix (Fin d) (Fin n) ℝ),
      valueFun G L dt y k X =
        ⨅ v : Matrix (Fin d) (Fin n) ℝ,
          valueFun G L dt y (k + 1) (X + dt • v) + (dt : EReal) * L ⟨k, hk⟩ v) ∧
    (∀ (k : ℕ) (hk : k < K) (X : Matrix (Fin d) (Fin n) ℝ),
      ∃ v : Matrix (Fin d) (Fin n) ℝ,
        valueFun G L dt y k X =
          valueFun G L dt y (k + 1) (X + dt • v) + (dt : EReal) * L ⟨k, hk⟩ v) := by
  obtain ⟨V0, hV0⟩ := periVelocitySet_nonempty n hd hγ β
  obtain ⟨B, _, hB⟩ := closedPeriVelocitySet_norm_bound (n := n) hγ β
  exact bellman_of_backward_aux G (fun _ ↦ periIndicator γ β) hdt y
    (fun _ ↦ ⟨V0, by simp [periIndicator_of_mem hV0]⟩)
    (fun _ ↦ isClosed_indicator_lsc (periVelocitySet_isClosed n γ β) _
      (fun _ h ↦ periIndicator_of_mem h) (fun _ h ↦ periIndicator_of_notMem h))
    (fun _ ↦ indicator_coercive_of_norm_bound (fun _ h ↦ periIndicator_of_notMem h) B
      fun V hV ↦ hB V (periVelocitySet_subset_closed γ β hV))
    (fun _ V ↦ periIndicator_nonneg γ β V) hG_cont hG_ge

/-- Boundedness of the solid Peri-LN ellipsoid Hamiltonian when `∀ r, γ r ≠ 0`. -/
theorem mfcHamiltonian_closedPeriIndicator_lt_top {d n : ℕ} {γ : Fin d → ℝ}
    (hγ : ∀ r : Fin d, γ r ≠ 0) (β : Fin d → ℝ) (P : Matrix (Fin d) (Fin n) ℝ) :
    mfcHamiltonian (closedPeriIndicator γ β) P < ⊤ := by
  obtain ⟨B, _, hB⟩ := closedPeriVelocitySet_norm_bound (n := n) hγ β
  rw [mfcHamiltonian_apply]; refine lt_of_le_of_lt (iSup_le fun V ↦ ?_) (EReal.coe_lt_top (B * ‖P‖))
  by_cases hV : V ∈ closedPeriVelocitySet γ β
  · rw [closedPeriIndicator_of_mem hV, sub_zero, EReal.coe_le_coe_iff]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm V P).trans
      (mul_le_mul_of_nonneg_right (hB V hV) (norm_nonneg P)))
  · rw [closedPeriIndicator_of_notMem hV, EReal.sub_top]; exact bot_le

/-- Boundedness of the equality-shell Peri-LN Hamiltonian when `∀ r, γ r ≠ 0`. -/
theorem mfcHamiltonian_periIndicator_lt_top {d n : ℕ} {γ : Fin d → ℝ}
    (hγ : ∀ r : Fin d, γ r ≠ 0) (β : Fin d → ℝ) (P : Matrix (Fin d) (Fin n) ℝ) :
    mfcHamiltonian (periIndicator γ β) P < ⊤ := by
  have hle : mfcHamiltonian (periIndicator γ β) P ≤
      mfcHamiltonian (closedPeriIndicator γ β) P := by
    rw [mfcHamiltonian_apply, mfcHamiltonian_apply]
    refine iSup_mono fun V ↦ EReal.sub_le_sub le_rfl ?_
    by_cases hV : V ∈ periVelocitySet γ β
    · rw [periIndicator_of_mem hV,
        closedPeriIndicator_of_mem (periVelocitySet_subset_closed γ β hV)]
    · rw [periIndicator_of_notMem hV]; exact le_top
  exact lt_of_le_of_lt hle (mfcHamiltonian_closedPeriIndicator_lt_top hγ β P)

/-- Explicit Peri-LN ellipsoid maximizer `f*` from `(eq:fstar_Peri)` for nonzero columns of `P`. -/
noncomputable def periOptMatrix {d n : ℕ} (γ β : Fin d → ℝ) (P : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    Real.sqrt d * γ i ^ 2 * P i j / Real.sqrt (∑ r : Fin d, γ r ^ 2 * P r j ^ 2) + β i

lemma periOptMatrix_apply {d n : ℕ} (γ β : Fin d → ℝ) (P : Matrix (Fin d) (Fin n) ℝ)
    (i : Fin d) (j : Fin n) :
    periOptMatrix γ β P i j =
      Real.sqrt d * γ i ^ 2 * P i j / Real.sqrt (∑ r : Fin d, γ r ^ 2 * P r j ^ 2) + β i := rfl

private lemma sum_weighted_sq_pos {d n : ℕ} {γ : Fin d → ℝ} (hγ : ∀ r : Fin d, γ r ≠ 0)
    {P : Matrix (Fin d) (Fin n) ℝ} {j : Fin n} (hj : colVec P j ≠ 0) :
    0 < ∑ r : Fin d, γ r ^ 2 * P r j ^ 2 := by
  obtain ⟨r0, hr0⟩ : ∃ r : Fin d, P r j ≠ 0 := by
    by_contra h; push Not at h; exact hj (funext fun r ↦ h r)
  exact Finset.sum_pos' (fun r _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ⟨r0, Finset.mem_univ r0, mul_pos (sq_pos_iff.mpr (hγ r0)) (sq_pos_iff.mpr hr0)⟩

/-- `periOptMatrix γ β P` lies on `periVelocitySet γ β` whenever `∀ r, γ r ≠ 0` and
`∀ j, colVec P j ≠ 0`. -/
theorem periOptMatrix_mem {d n : ℕ} {γ : Fin d → ℝ} (hγ : ∀ r : Fin d, γ r ≠ 0)
    (β : Fin d → ℝ) {P : Matrix (Fin d) (Fin n) ℝ} (hP : ∀ j : Fin n, colVec P j ≠ 0) :
    periOptMatrix γ β P ∈ periVelocitySet γ β := by
  rw [mem_periVelocitySet_iff]; intro j
  set S : ℝ := ∑ r : Fin d, γ r ^ 2 * P r j ^ 2; have hS : 0 < S := sum_weighted_sq_pos hγ (hP j)
  have hterm : ∀ l : Fin d, (periOptMatrix γ β P l j - β l) ^ 2 / γ l ^ 2 =
      (d : ℝ) * (γ l ^ 2 * P l j ^ 2) / S := fun l ↦ by
    rw [periOptMatrix_apply, add_sub_cancel_right, div_pow, Real.sq_sqrt hS.le]
    have hnum : (Real.sqrt d * γ l ^ 2 * P l j) ^ 2 = d * γ l ^ 2 * (γ l ^ 2 * P l j ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    rw [hnum]; field_simp [hγ l, hS.ne']
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]; exact mul_div_cancel_right₀ _ hS.ne'

/-- Exact Frobenius inner product `⟪P, periOptMatrix γ β P⟫_ℝ`. -/
theorem frobenius_inner_periOptMatrix {d n : ℕ} {γ : Fin d → ℝ}
    (hγ : ∀ r : Fin d, γ r ≠ 0) (β : Fin d → ℝ)
    {P : Matrix (Fin d) (Fin n) ℝ} (hP : ∀ j : Fin n, colVec P j ≠ 0) :
    ⟪P, periOptMatrix γ β P⟫_ℝ =
      ∑ j : Fin n, (Real.sqrt d * Real.sqrt (∑ r : Fin d, γ r ^ 2 * P r j ^ 2) +
        ∑ r : Fin d, P r j * β r) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set S : ℝ := ∑ r : Fin d, γ r ^ 2 * P r j ^ 2; have hS : 0 < S := sum_weighted_sq_pos hγ (hP j)
  calc ∑ r : Fin d, P r j * periOptMatrix γ β P r j
      = ∑ r : Fin d, (Real.sqrt d * (γ r ^ 2 * P r j ^ 2) / Real.sqrt S + P r j * β r) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [periOptMatrix_apply]; ring
    _ = Real.sqrt d * S / Real.sqrt S + ∑ r : Fin d, P r j * β r := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    _ = Real.sqrt d * Real.sqrt S + ∑ r : Fin d, P r j * β r := by
        congr 1; rw [mul_div_assoc, Real.div_sqrt]

private lemma col_inner_le_ellipsoid {d n : ℕ} {γ : Fin d → ℝ} (hγ : ∀ r : Fin d, γ r ≠ 0)
    (β : Fin d → ℝ) (P V : Matrix (Fin d) (Fin n) ℝ)
    (hV : V ∈ closedPeriVelocitySet γ β) (j : Fin n) :
    ∑ r : Fin d, P r j * V r j ≤
      Real.sqrt d * Real.sqrt (∑ r : Fin d, γ r ^ 2 * P r j ^ 2) + ∑ r : Fin d, P r j * β r := by
  rw [mem_closedPeriVelocitySet_iff] at hV
  set S : ℝ := ∑ r : Fin d, γ r ^ 2 * P r j ^ 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun r ↦ (V r j - β r) / γ r) (fun r ↦ γ r * P r j)
  have hprod : ∑ r : Fin d, ((V r j - β r) / γ r) * (γ r * P r j) =
      ∑ r : Fin d, P r j * (V r j - β r) := Finset.sum_congr rfl fun r _ ↦ by field_simp [hγ r]
  have ha2 : ∑ r : Fin d, ((V r j - β r) / γ r) ^ 2 ≤ d := by simpa [div_pow] using hV j
  have hb2 : ∑ r : Fin d, (γ r * P r j) ^ 2 = S := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hprod, hb2] at hcs
  have hsq_le : (∑ r : Fin d, P r j * (V r j - β r)) ^ 2 ≤ (Real.sqrt d * Real.sqrt S) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hcs.trans (mul_le_mul_of_nonneg_right ha2 (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hlin_le : ∑ r : Fin d, P r j * (V r j - β r) ≤ Real.sqrt d * Real.sqrt S := by
    by_cases hneg : ∑ r : Fin d, P r j * (V r j - β r) ≤ 0
    · exact hneg.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · rw [← Real.sqrt_sq (le_of_not_ge hneg), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))]; exact Real.sqrt_le_sqrt hsq_le
  have hsplit : ∑ r : Fin d, P r j * V r j =
      ∑ r : Fin d, P r j * (V r j - β r) + ∑ r : Fin d, P r j * β r := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Closed-form Peri-LN Hamiltonian on `periIndicator γ β` (and `closedPeriIndicator γ β`) for
nonvanishing columns `∀ j, colVec P j ≠ 0`. -/
theorem mfcHamiltonian_periIndicator_eq {d n : ℕ} {γ : Fin d → ℝ}
    (hγ : ∀ r : Fin d, γ r ≠ 0) (β : Fin d → ℝ)
    {P : Matrix (Fin d) (Fin n) ℝ} (hP : ∀ j : Fin n, colVec P j ≠ 0) :
    mfcHamiltonian (periIndicator γ β) P = ((⟪P, periOptMatrix γ β P⟫_ℝ : ℝ) : EReal) ∧
    mfcHamiltonian (closedPeriIndicator γ β) P = ((⟪P, periOptMatrix γ β P⟫_ℝ : ℝ) : EReal) ∧
    mfcHamiltonian (periIndicator γ β) P =
      ((∑ j : Fin n, (Real.sqrt d * Real.sqrt (∑ r : Fin d, γ r ^ 2 * P r j ^ 2) +
        ∑ r : Fin d, P r j * β r) : ℝ) : EReal) := by
  have hmem := periOptMatrix_mem hγ β hP; have hmem_c := periVelocitySet_subset_closed γ β hmem
  have hub_c : ∀ V : Matrix (Fin d) (Fin n) ℝ,
      (⟪V, P⟫_ℝ : EReal) - closedPeriIndicator γ β V ≤
        ((⟪P, periOptMatrix γ β P⟫_ℝ : ℝ) : EReal) := fun V ↦ by
    by_cases hV : V ∈ closedPeriVelocitySet γ β
    · rw [closedPeriIndicator_of_mem hV, sub_zero, EReal.coe_le_coe_iff, real_inner_comm,
        frobenius_inner_periOptMatrix hγ β hP, Matrix.frobenius_real_inner_eq_sum_mul,
        Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ ↦ col_inner_le_ellipsoid hγ β P V hV j
    · rw [closedPeriIndicator_of_notMem hV, EReal.sub_top]; exact bot_le
  have h_closed : mfcHamiltonian (closedPeriIndicator γ β) P =
      ((⟪P, periOptMatrix γ β P⟫_ℝ : ℝ) : EReal) := by
    refine le_antisymm (by rw [mfcHamiltonian_apply]; exact iSup_le hub_c) ?_
    rw [mfcHamiltonian_apply]; refine (le_of_eq ?_).trans (le_iSup _ (periOptMatrix γ β P))
    rw [closedPeriIndicator_of_mem hmem_c, sub_zero, real_inner_comm]
  have h_shell : mfcHamiltonian (periIndicator γ β) P =
      ((⟪P, periOptMatrix γ β P⟫_ℝ : ℝ) : EReal) := by
    refine le_antisymm (by
      rw [mfcHamiltonian_apply]; refine iSup_le fun V ↦ ?_
      by_cases hV : V ∈ periVelocitySet γ β
      · have heq : (⟪V, P⟫_ℝ : EReal) - periIndicator γ β V =
            (⟪V, P⟫_ℝ : EReal) - closedPeriIndicator γ β V := by
          rw [periIndicator_of_mem hV,
            closedPeriIndicator_of_mem (periVelocitySet_subset_closed γ β hV)]
        exact heq.trans_le (hub_c V)
      · rw [periIndicator_of_notMem hV, EReal.sub_top]; exact bot_le) ?_
    rw [mfcHamiltonian_apply]; refine (le_of_eq ?_).trans (le_iSup _ (periOptMatrix γ β P))
    rw [periIndicator_of_mem hmem, sub_zero, real_inner_comm]
  exact ⟨h_shell, h_closed, h_shell.trans (by rw [frobenius_inner_periOptMatrix hγ β hP])⟩

/-- **Uniqueness** of the Peri-LN ellipsoid maximizer `periOptMatrix γ β P` on both
`periVelocitySet γ β` and `closedPeriVelocitySet γ β`. -/
theorem periOptMatrix_unique {d n : ℕ} {γ : Fin d → ℝ} (hγ : ∀ r : Fin d, γ r ≠ 0) (β : Fin d → ℝ)
    {P V : Matrix (Fin d) (Fin n) ℝ} (hP : ∀ j : Fin n, colVec P j ≠ 0)
    (hV : V ∈ closedPeriVelocitySet γ β) (heq : ⟪P, V⟫_ℝ = ⟪P, periOptMatrix γ β P⟫_ℝ) :
    V = periOptMatrix γ β P := by
  have hsum_eq : ∑ j : Fin n, ∑ r : Fin d, P r j * V r j =
      ∑ j : Fin n, (Real.sqrt d * Real.sqrt (∑ r : Fin d, γ r ^ 2 * P r j ^ 2) +
        ∑ r : Fin d, P r j * β r) := by
    rw [← Finset.sum_comm, ← Matrix.frobenius_real_inner_eq_sum_mul, heq,
      frobenius_inner_periOptMatrix hγ β hP]
  have hcol_eq := (Finset.sum_eq_sum_iff_of_le
    (fun j _ ↦ col_inner_le_ellipsoid hγ β P V hV j)).mp hsum_eq
  ext i j
  set S : ℝ := ∑ r : Fin d, γ r ^ 2 * P r j ^ 2; have hS : 0 < S := sum_weighted_sq_pos hγ (hP j)
  have hj := hcol_eq j (Finset.mem_univ j)
  have hdiff_sum : ∑ r : Fin d, P r j * (V r j - β r) = Real.sqrt d * Real.sqrt S := by
    have hsplit : ∑ r : Fin d, P r j * V r j =
        ∑ r : Fin d, P r j * (V r j - β r) + ∑ r : Fin d, P r j * β r := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  let a : Fin d → ℝ := fun r ↦ (V r j - β r) / γ r; let b : Fin d → ℝ := fun r ↦ γ r * P r j
  have ha2 : ∑ r : Fin d, a r ^ 2 ≤ d := by
    simpa [a, div_pow] using (mem_closedPeriVelocitySet_iff.mp hV j)
  have hb2 : ∑ r : Fin d, b r ^ 2 = S := Finset.sum_congr rfl fun _ _ ↦ by simp [b]; ring
  have hab : ∑ r : Fin d, a r * b r = Real.sqrt d * Real.sqrt S := by
    rw [← hdiff_sum]; exact Finset.sum_congr rfl fun r _ ↦ by simp only [a, b]; field_simp [hγ r]
  have hsq_sum_nonpos : ∑ r : Fin d, (Real.sqrt S * a r - Real.sqrt d * b r) ^ 2 ≤ 0 := by
    have h1 : ∀ r : Fin d, (Real.sqrt S * a r) ^ 2 = S * a r ^ 2 := fun r ↦ by
      rw [mul_pow, Real.sq_sqrt hS.le]
    have h2 : ∀ r : Fin d, 2 * (Real.sqrt S * a r) * (Real.sqrt d * b r) =
        2 * Real.sqrt S * Real.sqrt d * (a r * b r) := fun _ ↦ by ring
    have h3 : ∀ r : Fin d, (Real.sqrt d * b r) ^ 2 = (d : ℝ) * b r ^ 2 := fun r ↦ by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ r : Fin d, (Real.sqrt S * a r - Real.sqrt d * b r) ^ 2
        = S * (∑ r : Fin d, a r ^ 2) - 2 * Real.sqrt S * Real.sqrt d * (∑ r : Fin d, a r * b r) +
            (d : ℝ) * (∑ r : Fin d, b r ^ 2) := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3,
            ← Finset.mul_sum]
      _ ≤ S * d - 2 * Real.sqrt S * Real.sqrt d * (Real.sqrt d * Real.sqrt S) + d * S := by
          rw [hab, hb2]; gcongr
      _ = 0 := by
          have hs1 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS.le
          have hd1 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
          nlinarith
  have hzero : (Real.sqrt S * a i - Real.sqrt d * b i) ^ 2 = 0 :=
    le_antisymm ((Finset.single_le_sum (f := fun r ↦ (Real.sqrt S * a r - Real.sqrt d * b r) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsq_sum_nonpos) (sq_nonneg _)
  have heq_i : Real.sqrt S * ((V i j - β i) / γ i) = Real.sqrt d * (γ i * P i j) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hsub : V i j - β i = Real.sqrt d * γ i ^ 2 * P i j / Real.sqrt S := by
    rw [eq_div_iff (Real.sqrt_pos.mpr hS).ne']
    have h1 := congrArg (· * γ i) heq_i; field_simp [hγ i] at h1; linarith
  rw [periOptMatrix_apply]; linarith

/-- Explicit entrywise formula `(eq:optimal_velocity_Peri)` at momentum `-gradΦ`. -/
theorem periOptMatrix_neg_grad_apply {d n : ℕ} (γ β : Fin d → ℝ)
    (gradΦ : Matrix (Fin d) (Fin n) ℝ) (i : Fin d) (j : Fin n) :
    periOptMatrix γ β (-gradΦ) i j =
      -(Real.sqrt d * γ i ^ 2 * gradΦ i j /
        Real.sqrt (∑ r : Fin d, γ r ^ 2 * gradΦ r j ^ 2)) + β i := by
  simp only [periOptMatrix_apply, Matrix.neg_apply, neg_sq, mul_neg, neg_div]

/-- Under `L k = closedPeriIndicator γ β` and `(A1)`--`(A4)`, any Bellman minimizer `vStar`
where `valueFun (k + 1)` has nonzero-column gradient `gradΦ` at `T = X + dt • vStar` equals
`periOptMatrix γ β (-gradΦ)` from `(eq:optimal_velocity_Peri)`. -/
theorem peri_bellman_optimal_velocity {K d n : ℕ} {Y : Type*}
    {γ : Fin d → ℝ} (hγ : ∀ r : Fin d, γ r ≠ 0) (β : Fin d → ℝ)
    {L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal} {G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ}
    {y : Y} {M : ℝ} (hAdm : IsMFCAdmissible L G y M) {dt : ℝ} (hdt : 0 < dt)
    {k : ℕ} (hk : k < K) (hLk : L ⟨k, hk⟩ = closedPeriIndicator γ β)
    (X vStar : Matrix (Fin d) (Fin n) ℝ)
    (hvStar : valueFun G L dt y k X =
      valueFun G L dt y (k + 1) (X + dt • vStar) + (dt : EReal) * L ⟨k, hk⟩ vStar)
    {gradΦ : Matrix (Fin d) (Fin n) ℝ}
    (hgrad : HasFDerivAt (fun Z ↦ (valueFun G L dt y (k + 1) Z).toReal)
      (frobeniusInnerCLM gradΦ) (X + dt • vStar))
    (hgrad_nz : ∀ j : Fin n, colVec gradΦ j ≠ 0) :
    vStar = periOptMatrix γ β (-gradΦ) := by
  obtain ⟨hsub, _, hfy_real, _⟩ := valueFun_hamiltonian_hjb hAdm hdt hk X vStar hvStar hgrad
  rw [hLk] at hsub hfy_real
  have hP : ∀ j : Fin n, colVec (-gradΦ) j ≠ 0 := fun j h0 ↦ hgrad_nz j (by
    ext r; simpa [colVec_apply] using congrFun h0 r)
  have hvStar_mem : vStar ∈ closedPeriVelocitySet γ β := by
    by_contra hnot
    have htop := TauCeti.ne_top_of_mem_subdifferential _ hsub
    rw [closedPeriIndicator_of_notMem hnot] at htop; exact htop rfl
  have hH_eq := (mfcHamiltonian_periIndicator_eq hγ β hP).2.1
  rw [closedPeriIndicator_of_mem hvStar_mem, EReal.toReal_zero, zero_add, hH_eq,
    EReal.toReal_coe] at hfy_real
  exact periOptMatrix_unique hγ β hP hvStar_mem hfy_real.symm

/-- Subdifferential argmax characterization on the shell `periIndicator γ β`: any velocity
`vStar ∈ periVelocitySet γ β` with `-gradΦ ∈ ∂ (periIndicator γ β)(vStar)` and nonvanishing
gradient columns equals `periOptMatrix γ β (-gradΦ)`. -/
theorem periIndicator_subdiff_optimal_velocity {d n : ℕ} {γ : Fin d → ℝ}
    (hγ : ∀ r : Fin d, γ r ≠ 0) (β : Fin d → ℝ) {vStar gradΦ : Matrix (Fin d) (Fin n) ℝ}
    (hvStar_mem : vStar ∈ periVelocitySet γ β)
    (hsub : -gradΦ ∈ TauCeti.subdifferential (frobeniusInnerLM d n) (periIndicator γ β) vStar)
    (hgrad_nz : ∀ j : Fin n, colVec gradΦ j ≠ 0) :
    vStar = periOptMatrix γ β (-gradΦ) := by
  have hP : ∀ j : Fin n, colVec (-gradΦ) j ≠ 0 := fun j h0 ↦ hgrad_nz j (by
    ext r; simpa [colVec_apply] using congrFun h0 r)
  have hfy := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential _ hsub
  change (periIndicator γ β vStar).toReal + (mfcHamiltonian (periIndicator γ β) (-gradΦ)).toReal =
    ⟪vStar, -gradΦ⟫_ℝ at hfy
  rw [periIndicator_of_mem hvStar_mem, EReal.toReal_zero, zero_add,
    (mfcHamiltonian_periIndicator_eq hγ β hP).1, EReal.toReal_coe] at hfy
  have hfy' : ⟪-gradΦ, vStar⟫_ℝ = ⟪-gradΦ, periOptMatrix γ β (-gradΦ)⟫_ℝ :=
    (real_inner_comm _ _).trans hfy.symm
  exact periOptMatrix_unique hγ β hP (periVelocitySet_subset_closed γ β hvStar_mem) hfy'

/-- Layer-dependent closed solid Peri-LN ellipsoid indicator family
`fun i ↦ closedPeriIndicator (γs i) (βs i)` satisfies `(A1)`--`(A4)` (`IsMFCAdmissible`)
whenever `∀ i r, γs i r ≠ 0` and `G` satisfies `(A4)`. -/
theorem closedPeriIndicatorFamily_isMFCAdmissible {K d n : ℕ} {Y : Type*}
    {γs : Fin K → Fin d → ℝ} (hγ : ∀ (i : Fin K) (r : Fin d), γs i r ≠ 0)
    (βs : Fin K → Fin d → ℝ)
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (y : Y) (M : ℝ)
    (hG_cont : Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ G X y))
    (hM_pos : 0 < M) (hG_ge : ∀ X : Matrix (Fin d) (Fin n) ℝ, -M ≤ G X y) :
    IsMFCAdmissible (fun i : Fin K ↦ closedPeriIndicator (γs i) (βs i)) G y M where
  proper i := ⟨ofColVecs (fun _ ↦ βs i), by
    have hmem : ofColVecs (fun _ : Fin n ↦ βs i) ∈ closedPeriVelocitySet (γs i) (βs i) := by
      rw [mem_closedPeriVelocitySet_iff]; intro j; simp [Nat.cast_nonneg]
    simp [closedPeriIndicator_of_mem hmem]⟩
  convex i := by
    have hepi : {p : Matrix (Fin d) (Fin n) ℝ × ℝ |
        closedPeriIndicator (γs i) (βs i) p.1 ≤ (p.2 : EReal)} =
        closedPeriVelocitySet (n := n) (γs i) (βs i) ×ˢ Set.Ici (0 : ℝ) := by
      ext ⟨V, t⟩
      by_cases hV : V ∈ closedPeriVelocitySet (γs i) (βs i) <;>
        simp [hV, closedPeriIndicator_of_mem, closedPeriIndicator_of_notMem]
    exact hepi ▸ (closedPeriVelocitySet_convex n (γs i) (βs i)).prod (convex_Ici 0)
  lsc i := isClosed_indicator_lsc (closedPeriVelocitySet_isClosed n (γs i) (βs i)) _
    (fun _ h ↦ closedPeriIndicator_of_mem h) (fun _ h ↦ closedPeriIndicator_of_notMem h)
  coercive i := by
    obtain ⟨B, _, hB⟩ := closedPeriVelocitySet_norm_bound (n := n) (hγ i) (βs i)
    exact indicator_coercive_of_norm_bound (fun _ h ↦ closedPeriIndicator_of_notMem h) B hB
  nonneg i V := closedPeriIndicator_nonneg (γs i) (βs i) V
  continuous_G := hG_cont; M_pos := hM_pos; G_ge := hG_ge

/-- Layer-dependent Bellman recursion and infimum attainment for
`L i = periIndicator (γs i) (βs i)` (without convexity) when `0 < d`, `∀ i r, γs i r ≠ 0`,
`0 < dt`, and `G` satisfies `(A4)`. -/
theorem periIndicatorFamily_bellman {K d n : ℕ} {Y : Type*} (hd : 0 < d)
    {γs : Fin K → Fin d → ℝ} (hγ : ∀ (i : Fin K) (r : Fin d), γs i r ≠ 0)
    (βs : Fin K → Fin d → ℝ)
    (G : Matrix (Fin d) (Fin n) ℝ → Y → ℝ) (y : Y) {M : ℝ}
    (hG_cont : Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ G X y))
    (hG_ge : ∀ X : Matrix (Fin d) (Fin n) ℝ, -M ≤ G X y) {dt : ℝ} (hdt : 0 < dt) :
    let L : Fin K → Matrix (Fin d) (Fin n) ℝ → EReal := fun i ↦ periIndicator (γs i) (βs i)
    (∀ k ≤ K, ∀ X, -(M : EReal) ≤ valueFun G L dt y k X) ∧
    (∀ k ≤ K, ∀ X, valueFun G L dt y k X ≠ ⊤) ∧
    (∀ k ≤ K, LowerSemicontinuous (valueFun G L dt y k)) ∧
    (∀ (k : ℕ) (hk : k < K) (X : Matrix (Fin d) (Fin n) ℝ),
      valueFun G L dt y k X =
        ⨅ v : Matrix (Fin d) (Fin n) ℝ,
          valueFun G L dt y (k + 1) (X + dt • v) + (dt : EReal) * L ⟨k, hk⟩ v) ∧
    (∀ (k : ℕ) (hk : k < K) (X : Matrix (Fin d) (Fin n) ℝ),
      ∃ v : Matrix (Fin d) (Fin n) ℝ,
        valueFun G L dt y k X =
          valueFun G L dt y (k + 1) (X + dt • v) + (dt : EReal) * L ⟨k, hk⟩ v) := by
  refine bellman_of_backward_aux G (fun i ↦ periIndicator (γs i) (βs i)) hdt y
    (fun i ↦ ?_)
    (fun i ↦ isClosed_indicator_lsc (periVelocitySet_isClosed n (γs i) (βs i)) _
      (fun _ h ↦ periIndicator_of_mem h) (fun _ h ↦ periIndicator_of_notMem h))
    (fun i ↦ ?_)
    (fun i V ↦ periIndicator_nonneg (γs i) (βs i) V) hG_cont hG_ge
  · obtain ⟨V0, hV0⟩ := periVelocitySet_nonempty n hd (hγ i) (βs i)
    exact ⟨V0, by simp [periIndicator_of_mem hV0]⟩
  · obtain ⟨B, _, hB⟩ := closedPeriVelocitySet_norm_bound (n := n) (hγ i) (βs i)
    exact indicator_coercive_of_norm_bound (fun _ h ↦ periIndicator_of_notMem h) B
      fun V hV ↦ hB V (periVelocitySet_subset_closed (γs i) (βs i) hV)

/-- Exact matrix-factorization form of `periOptMatrix γ β P` matching `(eq:fstar_Peri)`:
`√d • (diag(γ²) * P * diag((√(Pᵀ * diag(γ²) * P)_{jj})⁻¹)) + β 1ₙᵀ`. -/
theorem periOptMatrix_eq_matrix_mul {d n : ℕ} (γ β : Fin d → ℝ)
    (P : Matrix (Fin d) (Fin n) ℝ) :
    periOptMatrix γ β P =
      Real.sqrt d •
        (Matrix.diagonal (fun r ↦ γ r ^ 2) * P *
          Matrix.diagonal
            (fun j ↦ (Real.sqrt ((Pᵀ * Matrix.diagonal (fun r ↦ γ r ^ 2) * P) j j))⁻¹)) +
      Matrix.of (fun r _ ↦ β r) := by
  ext i j
  rw [periOptMatrix_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, ite_mul, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum : ∑ x : Fin d, Pᵀ j x * γ x ^ 2 * P x j = ∑ r : Fin d, γ r ^ 2 * P r j ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.transpose_apply]; ring
  rw [hsum, div_eq_mul_inv]
  ring

private lemma hasFDerivAt_frobenius_norm_sq {d n : ℕ} (T : Matrix (Fin d) (Fin n) ℝ) :
    HasFDerivAt (fun Z : Matrix (Fin d) (Fin n) ℝ ↦ ‖Z‖ ^ 2)
      (frobeniusInnerCLM (Matrix.of fun r c ↦ 2 * T r c)) T := by
  refine HasFDerivAt.of_isLittleOTVS ?_
  have hrem : ∀ Z : Matrix (Fin d) (Fin n) ℝ,
      ‖Z‖ ^ 2 - ‖T‖ ^ 2 - (frobeniusInnerCLM (Matrix.of fun r c ↦ 2 * T r c)) (Z - T) =
        ‖Z - T‖ ^ 2 := fun Z ↦ by
    rw [frobeniusInnerCLM_apply, Matrix.frobenius_real_inner_eq_sum_mul,
      frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    simp only [Matrix.of_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  refine Asymptotics.IsLittleOTVS.congr_left ?_ (fun Z ↦ (hrem Z).symm)
  rw [Asymptotics.isLittleOTVS_iff]
  intro U hU
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball (0 : Matrix (Fin d) (Fin n) ℝ) 1, Metric.ball_mem_nhds _ one_pos,
    fun ε hε ↦ ?_⟩
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds T (mul_pos hε_pos hδ_pos)) fun Z hZ ↦ ?_
  have hZT_lt : ‖Z - T‖ < (ε : ℝ) * δ := by simpa [Metric.mem_ball, dist_eq_norm] using hZ
  have hV_le : ‖Z - T‖ₑ ≤ egauge ℝ (Metric.ball (0 : Matrix (Fin d) (Fin n) ℝ) 1) (Z - T) := by
    rw [le_egauge_iff]
    rintro c ⟨W₀, hW₀, hc⟩
    have hW₀_lt : ‖W₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hW₀
    have hnorm_smul : ‖c • W₀‖ = ‖c‖ * ‖W₀‖ := by
      have hsq : ‖c • W₀‖ ^ 2 = (‖c‖ * ‖W₀‖) ^ 2 := by
        rw [mul_pow, frobenius_norm_sq_eq_sum_sq (c • W₀), frobenius_norm_sq_eq_sum_sq W₀,
          Real.norm_eq_abs, sq_abs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (c * W₀ r j) ^ 2 = c ^ 2 * W₀ r j ^ 2
        ring
      exact le_antisymm (le_of_sq_le_sq hsq.le (mul_nonneg (norm_nonneg c) (norm_nonneg W₀)))
        (le_of_sq_le_sq hsq.ge (norm_nonneg _))
    have hle : ‖Z - T‖ ≤ ‖c‖ := by
      rw [← hc, hnorm_smul]
      exact mul_le_of_le_one_right (norm_nonneg c) hW₀_lt.le
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by simpa [coe_nnNorm] using hle))
  by_cases hZT : Z = T
  · subst hZT
    simp [egauge_zero_right _ ⟨0, mem_of_mem_nhds hU⟩]
  · have hZT_pos : 0 < ‖Z - T‖ := norm_sub_pos_iff.mpr hZT
    let a : ℝ := ((ε : ℝ) * ‖Z - T‖)⁻¹
    have ha_ne : a ≠ 0 := inv_ne_zero (mul_pos hε_pos hZT_pos).ne'
    have ha_mem : a • (‖Z - T‖ ^ 2) ∈ U := by
      apply hδ_sub
      rw [Metric.mem_ball, dist_zero_right, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (mul_pos hε_pos hZT_pos).le) (sq_nonneg _))]
      have heq : a * ‖Z - T‖ ^ 2 = ‖Z - T‖ / (ε : ℝ) := by
        dsimp only [a]
        field_simp
      rw [heq, div_lt_iff₀ hε_pos]
      simpa [mul_comm] using hZT_lt
    have hU_le := egauge_le_of_smul_mem_of_ne ha_mem ha_ne
    have hinv_eq : (‖a‖₊⁻¹ : ℝ≥0) = ε * ‖Z - T‖₊ := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_inv, coe_nnNorm, Real.norm_eq_abs, a, abs_inv, inv_inv,
        NNReal.coe_mul]
      rw [abs_of_pos (mul_pos hε_pos hZT_pos)]
    rw [hinv_eq, ENNReal.coe_mul] at hU_le
    exact hU_le.trans (mul_le_mul_of_nonneg_left hV_le (by positivity))

/-- Unconditional non-degenerate joint-hypothesis witness showing that all hypotheses of
`valueFun_hamiltonian_hjb` and `peri_bellman_optimal_velocity` (including `∀ j, colVec gradΦ j ≠ 0`
and `vStar ≠ 0`) are simultaneously satisfied on a genuine `K = 1, d = 2, n = 2, dt = 1` problem
with `γ = ![1, 2]`, `β = ![0, 0]`, `G Z _ = ‖Z‖ ^ 2`, `X = Matrix.of ![![10, 10], ![0, 0]]`, and
`gradΦ = (2 : ℝ) • (X + vStar)`. -/
theorem exists_nondegenerate_peri_bellman_optimal_velocity :
    ∃ (γ β : Fin 2 → ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ → Unit → ℝ)
      (X vStar gradΦ : Matrix (Fin 2) (Fin 2) ℝ),
      let L : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ → EReal := fun _ ↦ closedPeriIndicator γ β
      γ = ![1, 2] ∧
      β = ![0, 0] ∧
      G = (fun Z (_ : Unit) ↦ ‖Z‖ ^ 2) ∧
      X = Matrix.of ![![10, 10], ![0, 0]] ∧
      gradΦ = (2 : ℝ) • (X + vStar) ∧
      (∀ r : Fin 2, γ r ≠ 0) ∧
      IsMFCAdmissible (K := 1) L G () 1 ∧
      valueFun G L 1 () 0 X =
        valueFun G L 1 () 1 (X + (1 : ℝ) • vStar) + ((1 : ℝ) : EReal) * L 0 vStar ∧
      HasFDerivAt (fun Z ↦ (valueFun G L 1 () 1 Z).toReal)
        (frobeniusInnerCLM gradΦ) (X + (1 : ℝ) • vStar) ∧
      (∀ j : Fin 2, colVec gradΦ j ≠ 0) ∧
      vStar = periOptMatrix γ β (-gradΦ) ∧
      vStar ∈ periVelocitySet γ β ∧
      vStar ≠ 0 := by
  let γ : Fin 2 → ℝ := ![1, 2]
  let β : Fin 2 → ℝ := ![0, 0]
  let G : Matrix (Fin 2) (Fin 2) ℝ → Unit → ℝ := fun Z _ ↦ ‖Z‖ ^ 2
  let L : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ → EReal := fun _ ↦ closedPeriIndicator γ β
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![10, 10], ![0, 0]]
  have hγ : ∀ r : Fin 2, γ r ≠ 0 := fun r ↦ by fin_cases r <;> norm_num [γ]
  have hAdm : IsMFCAdmissible (K := 1) L G () 1 :=
    closedPeriIndicator_isMFCAdmissible hγ β G () 1 (continuous_norm.pow 2) one_pos
      fun Z ↦ by linarith [sq_nonneg ‖Z‖]
  obtain ⟨vStar, hvStar⟩ := valueFun_bellman_exists_min hAdm one_pos Nat.zero_lt_one X
  let gradΦ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (X + vStar)
  have hfun_eq : (fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦ (valueFun G L 1 () 1 Z).toReal) =
      fun Z ↦ ‖Z‖ ^ 2 := funext fun Z ↦ by
    rw [valueFun_terminal, EReal.toReal_coe]
  have hgrad_mat : gradΦ = Matrix.of fun r c ↦ 2 * (X + (1 : ℝ) • vStar) r c := by
    ext r c
    simp only [gradΦ, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, one_mul]
  have hgrad : HasFDerivAt (fun Z ↦ (valueFun G L 1 () 1 Z).toReal)
      (frobeniusInnerCLM gradΦ) (X + (1 : ℝ) • vStar) := by
    rw [hfun_eq, hgrad_mat]
    exact hasFDerivAt_frobenius_norm_sq (X + (1 : ℝ) • vStar)
  obtain ⟨hsub, _, _, _⟩ :=
    valueFun_hamiltonian_hjb hAdm one_pos Nat.zero_lt_one X vStar hvStar hgrad
  have hvStar_mem : vStar ∈ closedPeriVelocitySet γ β := by
    by_contra hnot
    have htop := TauCeti.ne_top_of_mem_subdifferential _ hsub
    change L ⟨0, Nat.zero_lt_one⟩ vStar ≠ ⊤ at htop
    simp only [L] at htop
    rw [closedPeriIndicator_of_notMem hnot] at htop
    exact htop rfl
  have hgrad_nz : ∀ j : Fin 2, colVec gradΦ j ≠ 0 := by
    intro j h0
    have hmem_j := (mem_closedPeriVelocitySet_iff.mp hvStar_mem) j
    rw [Fin.sum_univ_two] at hmem_j
    have hβ0 : β 0 = 0 := rfl
    have hγ0 : γ 0 = 1 := rfl
    have hterm1_nonneg : 0 ≤ (vStar 1 j - β 1) ^ 2 / γ 1 ^ 2 :=
      div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hv0_sq : vStar 0 j ^ 2 ≤ 2 := by
      rw [hβ0, hγ0, sub_zero, one_pow, div_one] at hmem_j
      linarith
    have hv0_gt : -2 < vStar 0 j := by
      by_contra hle
      push Not at hle
      nlinarith
    have hX0 : X 0 j = 10 := by fin_cases j <;> norm_num [X]
    have hzero0 : colVec gradΦ j 0 = 0 := congrFun h0 0
    have hcol0 : colVec gradΦ j 0 = 2 * (X 0 j + vStar 0 j) := rfl
    rw [hcol0, hX0] at hzero0
    linarith
  have hvStar_eq : vStar = periOptMatrix γ β (-gradΦ) :=
    peri_bellman_optimal_velocity hγ β hAdm one_pos Nat.zero_lt_one rfl X vStar hvStar
      hgrad hgrad_nz
  have hneg_grad_nz : ∀ j : Fin 2, colVec (-gradΦ) j ≠ 0 := fun j h0 ↦
    hgrad_nz j (by ext r; simpa [colVec_apply] using congrFun h0 r)
  have hvStar_shell : vStar ∈ periVelocitySet γ β :=
    hvStar_eq ▸ periOptMatrix_mem hγ β hneg_grad_nz
  have hvStar_ne : vStar ≠ 0 := by
    intro hv0
    have h0 := (mem_periVelocitySet_iff.mp hvStar_shell) 0
    rw [hv0] at h0
    simp [β] at h0
  exact ⟨γ, β, G, X, vStar, gradΦ, rfl, rfl, rfl, rfl, rfl, hγ, hAdm, hvStar, hgrad,
    hgrad_nz, hvStar_eq, hvStar_shell, hvStar_ne⟩

end PeriLNHamiltonian

end Papers.arxiv_2510_09904
