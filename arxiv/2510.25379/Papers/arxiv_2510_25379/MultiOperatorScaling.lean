module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Weihs, Jingmin Sun, Zecheng Zhang,
   Hayden Schaeffer, "A Deep Learning Framework for Multi-Operator Learning: Architectures and
   Approximation Theory", arXiv:2510.25379 (v1), https://arxiv.org/abs/2510.25379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25379.SingleOperatorScaling

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Set.Card

/-!
# Multi-Operator Quantitative Scaling Laws and Parameter-Budget Rates

This module formalizes Theorem 3.16 (`exists_multiple_operator_scaling_approx`) and Remark 3.17
(`exists_multiple_operator_param_budget_rate`) from Adrien Weihs, Jingmin Sun, Zecheng Zhang, and
Hayden Schaeffer, *"A Deep Learning Framework for Multi-Operator Learning: Architectures and
Approximation Theory"* (`arXiv:2510.25379v1`), under standard Lean axioms. For the low-dimensional
orthonormal-basis rate discussion (`Remark 3.18`), `DeepMNO`/shared-domain variants (`Remark 3.19`,
Tables 3–4), and the Axiom-of-Choice counterexample, see
`Papers.«arxiv-2510.25379».MultiOperatorVariants`.

## Main declarations

- **Multiple-operator scaling laws (`Theorem 3.16`)**:
  `exists_multiple_operator_scaling_approx`.
- **Total parameter budget scaling (`Remark 3.17`)**:
  `exists_multiple_operator_param_budget_rate`.

## Source correspondence (`arXiv:2510.25379v1`)

From `A_Deep_Learning_Framework_for_Multi-Operator_Learning.tex`:

- Theorem 3.16 `\label{thm:main:multipleOperatorApproximation}` (L1236–1291, Proof L1875–1913):
  `exists_multiple_operator_scaling_approx`.
- Remark 3.17 `\label{eq:rem:totalMultiple:PK3}` (L1302–1377):
  `exists_multiple_operator_param_budget_rate`.

## Formalization notes

Three typographical slips in the compiled statement of Theorem 3.16 (`arXiv:2510.25379v1`,
L1236–1291) are corrected in `exists_multiple_operator_scaling_approx`:
1. In L1247, the parameter norm `‖α_1 - α_2‖_{L^{r_G}(Ω_U)}` should be on `Ω_W` (as used in
   Proof L1886).
2. In L1285, `{l_p}_{p=1}^P` and `{α_p}_{p=1}^P` should run to `P^{n_{c_W}}` (matching Eq. (8)
   L1287 and Proof L1898–1903).
3. In L1271, the duplicated factor `[2^{d_V+1}(C √d_V)^{d_V}]^{(d_V+1)(n_{c_U}+1)}` in `κ_2` is
   corrected to the `M_P` contribution `(2 * M_P ^ n_{c_W}) ^ ((d_V + 1) * (n_{c_U} + 1))`
   (alongside `(2 * M_P ^ n_{c_W}) ^ (d_V + 1)` in the denominator of `δ` at L1263).
-/

public section

namespace Papers.arxiv_2510_25379

open Asymptotics Filter NeuralNetwork Set
open scoped Asymptotics Topology

/-! ### Section 1: Private Scaling, Error-Combination, ANN-Scaling, and Lambert-W Helpers -/

private lemma rpow_neg_add_one' {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ε ^ (-a - 1) = (ε⁻¹) ^ (a + 1) := by
  rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]; congr 1; ring

private lemma ceil_max_le' {k : ℕ} (hk2 : k ≤ 2) {A ε : ℝ} (hA : 0 ≤ A)
    (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ((max k ⌈A / ε⌉₊ : ℕ) : ℝ) ≤ (A + 1) * ε⁻¹ := by
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  have hk_le2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
  have hceil : (⌈A / ε⌉₊ : ℝ) ≤ A * ε⁻¹ + 1 := by
    simpa [div_eq_mul_inv] using (Nat.ceil_lt_add_one (by positivity : 0 ≤ A / ε)).le
  push_cast
  exact max_le (le_trans hk_le2 (by nlinarith only [hA, hinv2])) (by linarith only [hceil, hinv2])

private lemma nonempty_cover_pos' {d n_c : ℕ} {γ δ : ℝ} (hγ : 0 ≤ γ)
    {c : Fin n_c → EuclideanSpace ℝ (Fin d)}
    (hcov : ∀ x ∈ hypercube d γ, ∃ m : Fin n_c, x ∈ Metric.ball (c m) δ) : 1 ≤ n_c := by
  obtain ⟨x₀, hx₀⟩ := nonempty_hypercube d hγ; obtain ⟨m₀, _⟩ := hcov x₀ hx₀; exact Fin.pos m₀

private lemma half_eps_func_bounds' {d : ℕ} (hd : 1 ≤ d) {C_L C_K C_κ : ℝ}
    (hCL : 0 ≤ C_L) (hCK : 0 ≤ C_K) {L K : ℕ} {κ ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hL : (L : ℝ) ≤ C_L * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log ((ε / 2)⁻¹)))
    (hK : (K : ℝ) ≤ C_K * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log ((ε / 2)⁻¹)))
    (hκ : κ ≤ C_κ * (d : ℝ) ^ ((d : ℝ) / 2 + 1) * (ε / 2) ^ (-(d : ℝ) - 1)) :
    (L : ℝ) ≤ 2 * C_L * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
    (K : ℝ) ≤ 2 * C_K * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
    κ ≤ C_κ * (d : ℝ) ^ ((d : ℝ) / 2 + 1) * (2 : ℝ) ^ ((d : ℝ) + 1) * ε ^ (-(d : ℝ) - 1) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  have hlog_half : Real.log ((ε / 2)⁻¹) ≤ 2 * Real.log (ε⁻¹) := by
    have hlog2 : Real.log 2 ≤ Real.log (ε⁻¹) := Real.log_le_log (by norm_num) hinv2
    rw [show (ε / 2)⁻¹ = 2 * ε⁻¹ by ring, Real.log_mul (by norm_num) (inv_ne_zero hε.ne')]
    linarith
  have h1 : 0 ≤ (d : ℝ) ^ 2 * Real.log d := mul_nonneg (sq_nonneg _) (Real.log_nonneg hd1)
  have h2 := mul_le_mul_of_nonneg_left hlog_half (sq_nonneg (d : ℝ))
  have hlogS : (d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log ((ε / 2)⁻¹) ≤
      2 * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)) := by linarith
  have hpow : (ε / 2) ^ (-(d : ℝ) - 1) = (2 : ℝ) ^ ((d : ℝ) + 1) * ε ^ (-(d : ℝ) - 1) := by
    rw [rpow_neg_add_one' (half_pos hε), rpow_neg_add_one' hε,
      show (ε / 2)⁻¹ = 2 * ε⁻¹ by ring, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hε.le)]
  refine ⟨hL.trans (by nlinarith [mul_le_mul_of_nonneg_left hlogS hCL]),
    hK.trans (by nlinarith [mul_le_mul_of_nonneg_left hlogS hCK]),
    hκ.trans_eq (by rw [hpow]; ring)⟩

private lemma eps_div_pos' {ε : ℝ} (hε : 0 < ε) {a : ℝ} (ha : 1 ≤ a) :
    0 < ε / (2 * a) := by positivity

private lemma eps_div_le_half' {ε : ℝ} (hε_half : ε ≤ 1 / 2) {a : ℝ} (ha : 1 ≤ a) :
    ε / (2 * a) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)

private lemma eval_input_lip_on_ball {d_U d_V : ℕ} {γ_U γ_V β_U β_V L_V L_calG r_calG : ℝ}
    (hγ_U : 0 < γ_U) (hL_calG : 0 < L_calG) (hr_calG : 1 ≤ r_calG)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G u ∈ V)
    (hG_lip : ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      supCubeDist d_V γ_V (G u₁) (G u₂) ≤ L_calG * lpCubeDist d_U γ_U r_calG u₁ u₂)
    {x : EuclideanSpace ℝ (Fin d_V)} (hx : x ∈ hypercube d_V γ_V) :
    ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      |G u₁ x - G u₂ x| ≤
        (L_calG * ((2 * γ_U) ^ d_U) ^ (1 / r_calG)) * supCubeDist d_U γ_U u₁ u₂ := by
  intro u₁ hu₁ u₂ hu₂
  have hbdd : ∀ y ∈ hypercube d_V γ_V, |G u₁ y - G u₂ y| ≤ 2 * β_V := fun y hy ↦ by
    linarith [abs_sub (G u₁ y) (G u₂ y),
      (isLipschitzBoundedSet_iff.mp hV).2 (G u₁) (hGV u₁ hu₁) y hy,
      (isLipschitzBoundedSet_iff.mp hV).2 (G u₂) (hGV u₂ hu₂) y hy]
  calc |G u₁ x - G u₂ x| ≤ supCubeDist d_V γ_V (G u₁) (G u₂) := le_supCubeDist hbdd hx
    _ ≤ L_calG * lpCubeDist d_U γ_U r_calG u₁ u₂ := hG_lip u₁ hu₁ u₂ hu₂
    _ ≤ L_calG * (((2 * γ_U) ^ d_U) ^ (1 / r_calG) * supCubeDist d_U γ_U u₁ u₂) :=
        mul_le_mul_of_nonneg_left
          (lpCubeDist_le_meas_mul_supCubeDist hγ_U.le hr_calG hu₁ hu₂) hL_calG.le
    _ = _ := by ring

private lemma weighted_sum_approx_err' {M : ℕ} (hM : 1 ≤ M) {target err : ℝ}
    {f g w : Fin M → ℝ} (hw : ∀ i, |w i| ≤ 1)
    (h1 : |target - ∑ i, f i * w i| ≤ err / 2)
    (h2 : ∀ i, |f i - g i| ≤ err / (2 * (M : ℝ))) :
    |target - ∑ i, g i * w i| ≤ err := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hsum : |∑ i, f i * w i - ∑ i, g i * w i| ≤ err / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i, (f i * w i - g i * w i)| ≤ ∑ i, |(f i - g i) * w i| := by
          simpa only [sub_mul] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin M, (err / (2 * (M : ℝ))) * 1 := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (h2 i) (hw i) (abs_nonneg _) (le_trans (abs_nonneg _) (h2 i))
      _ = err / 2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]; field_simp [hM0]
  linarith [h1, abs_sub_le target (∑ i, f i * w i) (∑ i, g i * w i)]

private lemma scalarMul_chain_bounds_aux (r : ℝ) :
    ∀ {m n : ℕ} (c : ANNChain m n) (hn : n = 1),
      ((ANNChain.single (⟨r • (1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩ : AffineLayer 1 1)).comp
        (c.cast rfl hn)).nonzeroParamCount ≤ c.nonzeroParamCount ∧
      ((ANNChain.single (⟨r • (1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩ : AffineLayer 1 1)).comp
        (c.cast rfl hn)).maxAbsParam ≤ max 1 |r| * c.maxAbsParam
  | _, _, ANNChain.single L, rfl => by
    simp only [ANNChain.cast_rfl, ANNChain.comp_single, ANNChain.prependComp_single,
      ANNChain.nonzeroParamCount_single, ANNChain.maxAbsParam_single]
    have hLw := ((L.maxAbsEntry_le_iff L.maxAbsEntry).mp le_rfl).2.1
    have hLb := ((L.maxAbsEntry_le_iff L.maxAbsEntry).mp le_rfl).2.2
    have h1 : 0 ≤ max 1 |r| := le_trans zero_le_one (le_max_left _ _)
    refine ⟨?_, ?_⟩
    · rw [← AffineLayer.nonzeroCount_eq_nonzeroParamCount,
        ← AffineLayer.nonzeroCount_eq_nonzeroParamCount,
        AffineLayer.nonzeroCount_def, AffineLayer.nonzeroCount_def]
      refine add_le_add (Set.ncard_le_ncard (fun ⟨i, j⟩ hij ↦ ?_) (Set.toFinite _))
        (Set.ncard_le_ncard (fun i hi ↦ ?_) (Set.toFinite _))
      · simp only [Set.mem_ofPred_eq, AffineLayer.weight_comp, Matrix.smul_mul, Matrix.one_mul,
          Matrix.smul_apply, smul_eq_mul, ne_eq] at hij ⊢; exact right_ne_zero_of_mul hij
      · simp only [Set.mem_ofPred_eq, AffineLayer.bias_comp, Matrix.smul_mulVec, Matrix.one_mulVec,
          add_zero, Pi.smul_apply, smul_eq_mul, ne_eq] at hi ⊢; exact right_ne_zero_of_mul hi
    · rw [AffineLayer.maxAbsEntry_le_iff]
      refine ⟨mul_nonneg h1 L.zero_le_maxAbsEntry, fun i j ↦ ?_, fun i ↦ ?_⟩
      · rw [AffineLayer.weight_comp, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
          smul_eq_mul, abs_mul]
        exact mul_le_mul (le_max_right 1 |r|) (hLw i j) (abs_nonneg _) h1
      · rw [AffineLayer.bias_comp, Matrix.smul_mulVec, Matrix.one_mulVec, add_zero,
          Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul (le_max_right 1 |r|) (hLb i) (abs_nonneg _) h1
  | _, _, ANNChain.cons head tail, rfl => by
    have ih := scalarMul_chain_bounds_aux r tail rfl
    change ((ANNChain.single (⟨r • (1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩ : AffineLayer 1 1)).comp
        (ANNChain.cons head tail)).nonzeroParamCount ≤ _ ∧
      ((ANNChain.single (⟨r • (1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩ : AffineLayer 1 1)).comp
        (ANNChain.cons head tail)).maxAbsParam ≤ _
    simp only [ANNChain.comp_cons, ANNChain.nonzeroParamCount_cons, ANNChain.maxAbsParam_cons]
    have h1 : 0 ≤ max 1 |r| := le_trans zero_le_one (le_max_left _ _)
    refine ⟨add_le_add le_rfl ih.1, max_le ?_ (le_trans ih.2 (mul_le_mul_of_nonneg_left
      (le_max_right _ _) h1))⟩
    exact (le_mul_of_one_le_left head.zero_le_maxAbsEntry (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)

private lemma matrixANN_chain_cast {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (ANN.matrixANN W).chain.cast (ANN.inDim_matrixANN W) rfl =
      ANNChain.single (⟨W, 0⟩ : AffineLayer n m) := by
  have h : ∀ (Φ : ANN), Φ = ANN.single ⟨W, 0⟩ →
      ∀ (h1 : Φ.inDim = n) (h2 : Φ.outDim = m),
        Φ.chain.cast h1 h2 = ANNChain.single ⟨W, 0⟩ := by
    rintro Φ rfl h1 h2; rfl
  exact h _ ((ANN.matrixANN_def W).trans (ANN.affineANN_def W 0)) _ _

private lemma ann_scalarMul_inScalarReluClass {d L p K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {κ R B c : ℝ} {q : EuclideanSpace ℝ (Fin d) → ℝ} (hc : |c| ≤ B)
    (hq : InScalarReluClass Ω L p K κ R q) :
    InScalarReluClass Ω L p K (max 1 B * κ) (B * R) (fun x ↦ c * q x) := by
  rw [inScalarReluClass_def] at hq ⊢
  obtain ⟨Φ, hin, hout, heval, hlen, hw, hnz, hmax, hbdd⟩ := hq
  let Ψ := ANN.scalarMul c Φ
  have hmax1 : 0 ≤ max 1 B := le_trans zero_le_one (le_max_left _ _)
  refine ⟨Ψ, by simp [Ψ, hin], by simp [Ψ, hout], fun x ↦ ?_, by simp [Ψ, hlen],
    by simpa [Ψ] using hw, ?_, ?_, fun x hx ↦ by
      rw [abs_mul]; exact mul_le_mul hc (hbdd x hx) (abs_nonneg _) (le_trans (abs_nonneg c) hc)⟩
  · have h0 := congrFun (ANN.realizeAt_scalarMul c Φ relu hin hout x.ofLp) 0
    simp only [Ψ, ANN.realizeEuclidScalar_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢
    rw [h0, heval x]; simp [ANN.realizeEuclidScalar_apply]
  · exact (ANN.nonzeroParamCount_scalarMul_le c Φ).trans hnz
  · rcases Φ with ⟨m, n, chain⟩; cases hout; rw [ANN.maxAbsParam_mk] at hmax
    have hmax_eq : Ψ.maxAbsParam =
        ((ANNChain.single (⟨c • (1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩ : AffineLayer 1 1)).comp
          (chain.cast rfl rfl)).maxAbsParam := by
      dsimp only [Ψ]; rw [ANN.scalarMul_def, ANN.maxAbsParam_def]
      change (((ANN.matrixANN (c • 1)).chain.cast _ rfl).comp chain).maxAbsParam = _
      rw [matrixANN_chain_cast]; rfl
    have h2 : Ψ.maxAbsParam ≤ max 1 |c| * chain.maxAbsParam :=
      hmax_eq ▸ (scalarMul_chain_bounds_aux c chain rfl).2
    exact le_trans h2 (le_trans (mul_le_mul_of_nonneg_right (max_le_max le_rfl hc)
      (ANNChain.zero_le_maxAbsParam _)) (mul_le_mul_of_nonneg_left hmax hmax1))

private lemma exp_lambertW_budget_eq' {γ θ B : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) (hB : 1 < B) :
    let ε := Real.exp (-(1 / γ) * Real.lambertW ((γ / θ) * Real.log B))
    let t := Real.log (ε⁻¹)
    0 < ε ∧ 0 < t ∧ Real.exp (θ * t * Real.exp (γ * t)) = B := by
  intro ε t
  have hx : 0 < (γ / θ) * Real.log B := mul_pos (div_pos hγ hθ) (Real.log_pos hB)
  have hW : 0 < Real.lambertW ((γ / θ) * Real.log B) := Real.lambertW_pos hx
  set W := Real.lambertW ((γ / θ) * Real.log B)
  have ht : t = (1 / γ) * W := by dsimp only [t, ε, W]; rw [← Real.exp_neg, Real.log_exp]; ring
  have hexp : Real.exp (γ * t) = ((γ / θ) * Real.log B) / W := by
    rw [show γ * t = W by rw [ht]; field_simp [hγ.ne'],
      ← Real.invMulLog_eq_exp_lambertW hx, Real.invMulLog_apply]
  have hprod : θ * t * Real.exp (γ * t) = Real.log B := by
    rw [hexp, ht]; field_simp [hγ.ne', hθ.ne', hW.ne']
  exact ⟨Real.exp_pos _, by rw [ht]; positivity, by rw [hprod, Real.exp_log (zero_lt_one.trans hB)]⟩

private lemma tendsto_lambertW_budget_eps' {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) :
    let εFn : ℝ → ℝ := fun B ↦ Real.exp (-(1 / γ) * Real.lambertW ((γ / θ) * Real.log B))
    Tendsto (fun B ↦ Real.log ((εFn B)⁻¹)) atTop atTop ∧
      (εFn =Θ[atTop] fun B ↦ (Real.log B / Real.log (Real.log B)) ^ (-1 / γ)) := by
  intro εFn
  have hc : 0 < θ / γ := div_pos hθ hγ
  have hlog_top : Tendsto (fun B ↦ Real.log ((εFn B)⁻¹)) atTop atTop := by
    refine ((Real.tendsto_lambertW_atTop.comp
      (Real.tendsto_log_atTop.const_mul_atTop (div_pos hγ hθ))).const_mul_atTop
      (one_div_pos.mpr hγ)).congr' (Filter.Eventually.of_forall fun B ↦ ?_)
    simp only [εFn, Function.comp_def]; rw [← Real.exp_neg, Real.log_exp]; ring
  let g : ℝ → ℝ := fun B ↦ Real.log B / Real.lambertW (Real.log B / (θ / γ))
  let h : ℝ → ℝ := fun B ↦ Real.log B / Real.log (Real.log B)
  have hpow_lim : Tendsto (fun B ↦ (g B / h B) ^ (-1 / γ)) atTop (𝓝 1) := by
    simpa [g, h, Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).tendsto.comp
        (Real.tendsto_log_div_lambertW_div_log_div_log_log hc)
  have hpow_div : Tendsto (fun B ↦ g B ^ (-1 / γ) / h B ^ (-1 / γ)) atTop (𝓝 1) := by
    refine hpow_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with B hB
    have hlogB : 1 < Real.log B := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hB
    exact Real.div_rpow (div_nonneg (zero_le_one.trans hlogB.le)
      (Real.lambertW_pos (div_pos (zero_lt_one.trans hlogB) hc)).le)
      (div_nonneg (zero_le_one.trans hlogB.le) (Real.log_pos hlogB).le) (-1 / γ)
  have heq_g := (Asymptotics.isEquivalent_of_tendsto_one hpow_div).isTheta
  have heq_eps : εFn =ᶠ[atTop] (fun B ↦ ((θ / γ)⁻¹) ^ (-1 / γ) * g B ^ (-1 / γ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    have hlogB : 0 < Real.log B := Real.log_pos hB
    have hx : 0 < Real.log B / (θ / γ) := div_pos hlogB hc
    have hexp_eq : Real.exp (Real.lambertW (Real.log B / (θ / γ))) = (θ / γ)⁻¹ * g B := by
      rw [← Real.invMulLog_eq_exp_lambertW hx, Real.invMulLog_apply]; dsimp only [g]; ring
    calc εFn B = Real.exp (Real.lambertW (Real.log B / (θ / γ)) * (-1 / γ)) := by
          dsimp only [εFn]; rw [show (γ / θ) * Real.log B = Real.log B / (θ / γ) by
            field_simp [hγ.ne', hθ.ne']]; congr 1; ring
      _ = (Real.exp (Real.lambertW (Real.log B / (θ / γ)))) ^ (-1 / γ) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      _ = ((θ / γ)⁻¹) ^ (-1 / γ) * g B ^ (-1 / γ) := by
          rw [hexp_eq]; exact Real.mul_rpow (inv_pos.mpr hc).le
            (div_nonneg hlogB.le (Real.lambertW_pos hx).le)
  have hmul := heq_g.const_mul_left (Real.rpow_pos_of_pos (inv_pos.mpr hc) (-1 / γ)).ne'
  exact ⟨hlog_top, ⟨hmul.1.congr' heq_eps.symm EventuallyEq.rfl,
    hmul.2.congr' EventuallyEq.rfl heq_eps.symm⟩⟩

private lemma eventually_lambertW_budget_threshold' {γ θ₁ : ℝ} (hγ : 0 < γ) (hθ₁ : 0 < θ₁)
    (C_const C_lin : ℝ) :
    let θ := θ₁ + 1
    let εFn : ℝ → ℝ := fun B ↦ Real.exp (-(1 / γ) * Real.lambertW ((γ / θ) * Real.log B))
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ {B : ℝ}, B₀ ≤ B →
      0 < εFn B ∧ εFn B ≤ 1 / 2 ∧ 1 ≤ Real.log ((εFn B)⁻¹) ∧
      θ₁ * Real.log ((εFn B)⁻¹) * Real.exp (γ * Real.log ((εFn B)⁻¹)) +
        C_const + C_lin * Real.log ((εFn B)⁻¹) + Real.log (Real.log ((εFn B)⁻¹)) ≤
        Real.log B := by
  intro θ εFn
  have hθ : 0 < θ := by dsimp [θ]; linarith
  set K_lin : ℝ := |C_const| + max C_lin 0 + 1
  have hK_lin : 0 < K_lin := by dsimp only [K_lin]; positivity
  set t₀ : ℝ := max 1 (max (Real.log 2) (Real.log K_lin / γ))
  have hev := (eventually_gt_atTop (1 : ℝ)).and
    ((tendsto_lambertW_budget_eps' hγ hθ).1.eventually_ge_atTop t₀)
  obtain ⟨B₁, hB₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 2 B₁, by linarith [le_max_left 2 B₁], fun {B} hB ↦ ?_⟩
  obtain ⟨hB_gt1, ht_ge⟩ := hB₁ B (le_trans (le_max_right 2 B₁) hB)
  obtain ⟨hε_pos, ht_pos, hexp_eq⟩ := exp_lambertW_budget_eq' hγ hθ hB_gt1
  set t : ℝ := Real.log ((εFn B)⁻¹)
  have h1_le_t : 1 ≤ t := le_trans (le_max_left _ _) ht_ge
  have hlog2_le_t : Real.log 2 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_ge
  have hK_le_t : Real.log K_lin / γ ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht_ge
  have hε_half : εFn B ≤ 1 / 2 := by
    have hinv2 : (2 : ℝ) ≤ (εFn B)⁻¹ :=
      (Real.log_le_log_iff (by norm_num) (inv_pos.mpr hε_pos)).mp hlog2_le_t
    linarith [inv_anti₀ (by norm_num) hinv2, inv_inv (εFn B)]
  have hK_exp : K_lin ≤ Real.exp (γ * t) := by
    rw [← Real.exp_log hK_lin]
    exact Real.exp_le_exp.mpr (by linarith only [(div_le_iff₀ hγ).mp hK_le_t])
  have hlin_le : C_const + C_lin * t + Real.log t ≤ t * Real.exp (γ * t) := by
    have hlog_t : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht_pos]
    have h1 : C_const ≤ |C_const| * t :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h1_le_t)
    have h2 : C_lin * t ≤ max C_lin 0 * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht_pos.le
    calc C_const + C_lin * t + Real.log t ≤ K_lin * t := by
          dsimp only [K_lin]; linarith only [h1, h2, hlog_t]
      _ ≤ t * Real.exp (γ * t) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hK_exp ht_pos.le
  refine ⟨hε_pos, hε_half, h1_le_t, ?_⟩
  rw [show Real.log B = θ * t * Real.exp (γ * t) by rw [← hexp_eq, Real.log_exp]]
  dsimp only [θ]; linarith only [hlin_le]

/-! ### Section 2: Multiple Operator Scaling Laws (Theorem 3.16) -/

private lemma eps1_inv_le' {P : ℕ} {M_P ε : ℝ} (hε : 0 < ε) (hP : (P : ℝ) ≤ M_P * ε⁻¹) (n_cW : ℕ) :
    (ε / (2 * (P : ℝ) ^ n_cW))⁻¹ ≤ 2 * M_P ^ n_cW * (ε⁻¹) ^ ((n_cW : ℝ) + 1) := by
  have heq : (ε⁻¹) ^ n_cW * ε⁻¹ = (ε⁻¹) ^ ((n_cW : ℝ) + 1) := by
    rw [← Real.rpow_natCast (ε⁻¹) n_cW, Real.rpow_add (inv_pos.mpr hε) (n_cW : ℝ) 1,
      Real.rpow_one]
  calc (ε / (2 * (P : ℝ) ^ n_cW))⁻¹ = 2 * (P : ℝ) ^ n_cW * ε⁻¹ := by field_simp [hε.ne']
    _ ≤ 2 * (M_P * ε⁻¹) ^ n_cW * ε⁻¹ := by gcongr
    _ = 2 * M_P ^ n_cW * (ε⁻¹) ^ ((n_cW : ℝ) + 1) := by rw [mul_pow, ← heq]; ring

private lemma mno_delta_le {k₀ n_cW d_V P N : ℕ} (hk₀_pos : 1 ≤ k₀) (hk₀ : k₀ ≤ 2)
    {C_V C'' L_fU L_U M_P M_N ε₁ ε₂ δ ε : ℝ}
    (hCV : 0 < C_V) (hC'' : 0 < C'') (hLfU : 0 < L_fU) (hLU : 0 < L_U)
    (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hP_eq : P = max k₀ ⌈2 * C'' * Real.sqrt n_cW / ε⌉₊)
    (hMP_eq : M_P = 2 * C'' * Real.sqrt n_cW + 1) (hMN_eq : M_N = 2 * C_V * Real.sqrt d_V + 1)
    (hN_eq : N = max k₀ ⌈4 * C_V * Real.sqrt d_V * (P : ℝ) ^ n_cW / ε⌉₊)
    (hε₁_eq : ε₁ = ε / (2 * (P : ℝ) ^ n_cW))
    (hε₂_eq : ε₂ = ε / (4 * (P : ℝ) ^ n_cW * (N : ℝ) ^ d_V))
    (hδ_eq : δ = (1 / (4 * L_fU * L_U)) * ε ^ ((d_V + 1) * (n_cW + 1)) /
      (M_N ^ d_V * (2 * M_P ^ n_cW) ^ (d_V + 1))) :
    (P : ℝ) ≤ M_P * ε⁻¹ ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 2 ∧
    (N : ℝ) ≤ M_N * (2 * M_P ^ n_cW) * ε ^ (-(n_cW : ℝ) - 1) ∧ 0 < ε₂ ∧ ε₂ ≤ 1 / 2 ∧
    ε₂⁻¹ ≤ (2 * M_N ^ d_V) * (2 * M_P ^ n_cW) ^ (d_V + 1) * (ε⁻¹) ^ ((d_V + 1) * (n_cW + 1)) ∧
    δ ≤ (1 / (2 * L_fU * L_U)) * ε₂ := by
  have hP_pow1 : (1 : ℝ) ≤ (P : ℝ) ^ n_cW :=
    one_le_pow₀ (by rw [hP_eq]; exact_mod_cast le_trans hk₀_pos (le_max_left k₀ _))
  have hN_pow1 : (1 : ℝ) ≤ (N : ℝ) ^ d_V :=
    one_le_pow₀ (by rw [hN_eq]; exact_mod_cast le_trans hk₀_pos (le_max_left k₀ _))
  have hMN_pos : 0 < M_N := by rw [hMN_eq]; positivity
  have hMP_pos : 0 < M_P := by rw [hMP_eq]; positivity
  have hP_le : (P : ℝ) ≤ M_P * ε⁻¹ := by
    rw [hP_eq, hMP_eq]; simpa using ceil_max_le' hk₀ (by positivity) hε hε_half
  have hε₁_pos : 0 < ε₁ := by rw [hε₁_eq]; exact eps_div_pos' hε hP_pow1
  have hε₁_half : ε₁ ≤ 1 / 2 := by rw [hε₁_eq]; exact eps_div_le_half' hε_half hP_pow1
  have hN_le : (N : ℝ) ≤ M_N * (2 * M_P ^ n_cW) * ε ^ (-(n_cW : ℝ) - 1) := by
    have hN1 : (N : ℝ) ≤ M_N * ε₁⁻¹ := by
      rw [hN_eq, hMN_eq, show 4 * C_V * Real.sqrt d_V * (P : ℝ) ^ n_cW / ε =
        2 * C_V * Real.sqrt d_V / ε₁ by rw [hε₁_eq]; field_simp [hε.ne']; ring]
      simpa using ceil_max_le' hk₀ (by positivity) hε₁_pos hε₁_half
    have hinv : ε₁⁻¹ ≤ 2 * M_P ^ n_cW * (ε⁻¹) ^ ((n_cW : ℝ) + 1) := by
      rw [hε₁_eq]; exact eps1_inv_le' hε hP_le n_cW
    exact (hN1.trans (mul_le_mul_of_nonneg_left hinv hMN_pos.le)).trans_eq
      (by rw [rpow_neg_add_one' hε]; ring)
  have hε₂_eq1 : ε₂ = ε₁ / (2 * (N : ℝ) ^ d_V) := by rw [hε₂_eq, hε₁_eq]; ring
  have hε₂_pos : 0 < ε₂ := by rw [hε₂_eq1]; exact eps_div_pos' hε₁_pos hN_pow1
  have hε₂_half : ε₂ ≤ 1 / 2 := by rw [hε₂_eq1]; exact eps_div_le_half' hε₁_half hN_pow1
  have hε₂_inv : ε₂⁻¹ ≤ (2 * M_N ^ d_V) * (2 * M_P ^ n_cW) ^ (d_V + 1) *
      (ε⁻¹) ^ ((d_V + 1) * (n_cW + 1)) := by
    have hP_pow : (P : ℝ) ^ n_cW ≤ M_P ^ n_cW * (ε⁻¹) ^ n_cW := by
      simpa [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hP_le n_cW
    have hN_pow :
        (N : ℝ) ^ d_V ≤ (M_N * (2 * M_P ^ n_cW)) ^ d_V * (ε⁻¹) ^ (d_V * (n_cW + 1)) := by
      have hN' : (N : ℝ) ≤ M_N * (2 * M_P ^ n_cW) * (ε⁻¹) ^ (n_cW + 1) := hN_le.trans_eq (by
        rw [rpow_neg_add_one' hε, ← Real.rpow_natCast (ε⁻¹) (n_cW + 1)]; push_cast; rfl)
      simpa [mul_pow, ← pow_mul, mul_comm d_V] using pow_le_pow_left₀ (Nat.cast_nonneg _) hN' d_V
    have hexp : (ε⁻¹) ^ n_cW * (ε⁻¹) ^ (d_V * (n_cW + 1)) * ε⁻¹ =
        (ε⁻¹) ^ ((d_V + 1) * (n_cW + 1)) := by rw [← pow_add, ← pow_succ]; congr 1; ring
    calc ε₂⁻¹ = 4 * (P : ℝ) ^ n_cW * (N : ℝ) ^ d_V * ε⁻¹ := by rw [hε₂_eq]; field_simp [hε.ne']
      _ ≤ 4 * (M_P ^ n_cW * (ε⁻¹) ^ n_cW) *
            ((M_N * (2 * M_P ^ n_cW)) ^ d_V * (ε⁻¹) ^ (d_V * (n_cW + 1))) * ε⁻¹ := by gcongr
      _ = (2 * M_N ^ d_V) * (2 * M_P ^ n_cW) ^ (d_V + 1) *
            (ε⁻¹) ^ ((d_V + 1) * (n_cW + 1)) := by rw [← hexp, mul_pow, pow_succ']; ring
  have hδ_le : δ ≤ (1 / (2 * L_fU * L_U)) * ε₂ := by
    have hpow :
        ε ^ ((d_V + 1) * (n_cW + 1)) / ((2 * M_N ^ d_V) * (2 * M_P ^ n_cW) ^ (d_V + 1)) ≤ ε₂ :=
      (inv_le_inv₀ hε₂_pos (by positivity)).mp
        (hε₂_inv.trans_eq (by rw [inv_div, div_eq_mul_inv, ← inv_pow]))
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq' (by rw [hδ_eq]; ring)
  exact ⟨hP_le, hε₁_pos, hε₁_half, hN_le, hε₂_pos, hε₂_half, hε₂_inv, hδ_le⟩

private lemma mno_compose_eps_bounds {k₀ n_cW n_cU d_V P N H : ℕ}
    (hk₀_pos : 1 ≤ k₀) (hk₀ : k₀ ≤ 2) (hn_cU : 1 ≤ n_cU) (hd_V : 1 ≤ d_V)
    {C_V C_L1 C_K1 C_κ1 C' C_L2 C_K2 C_κ2 C'' L_fU L_U s₂ M_P M_N ε₁ ε₂ δ ε : ℝ}
    (hCV : 0 < C_V) (hCL1 : 0 < C_L1) (hCK1 : 0 < C_K1) (hCκ1 : 0 < C_κ1)
    (hC' : 0 < C') (hCL2 : 0 < C_L2) (hCK2 : 0 < C_K2) (hCκ2 : 0 < C_κ2)
    (hC'' : 0 < C'') (hLfU : 0 < L_fU) (hLU : 0 < L_U) (hs₂ : 1 ≤ s₂)
    (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hP_eq : P = max k₀ ⌈2 * C'' * Real.sqrt n_cW / ε⌉₊)
    (hMP_eq : M_P = 2 * C'' * Real.sqrt n_cW + 1) (hMN_eq : M_N = 2 * C_V * Real.sqrt d_V + 1)
    (hN_eq : N = max k₀ ⌈4 * C_V * Real.sqrt d_V * (P : ℝ) ^ n_cW / ε⌉₊)
    (hH_eq : H = max k₀ ⌈4 * C' * Real.sqrt n_cU * (P : ℝ) ^ n_cW * (N : ℝ) ^ d_V / ε⌉₊)
    (hε₁_eq : ε₁ = ε / (2 * (P : ℝ) ^ n_cW))
    (hε₂_eq : ε₂ = ε / (4 * (P : ℝ) ^ n_cW * (N : ℝ) ^ d_V))
    (hδ_eq : δ = (1 / (4 * L_fU * L_U)) * ε ^ ((d_V + 1) * (n_cW + 1)) /
      (M_N ^ d_V * (2 * M_P ^ n_cW) ^ (d_V + 1)))
    {L_1 K_1 L_2 K_2 : ℕ} {κ_1 κ_2 : ℝ}
    (hL1 : (L_1 : ℝ) ≤ C_L1 * ((d_V : ℝ) ^ 2 * Real.log d_V +
      (d_V : ℝ) ^ 2 * Real.log ((ε₁ / 2)⁻¹)))
    (hK1 : (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V +
      (d_V : ℝ) ^ 2 * Real.log ((ε₁ / 2)⁻¹)))
    (hκ1 : κ_1 ≤ C_κ1 * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) * (ε₁ / 2) ^ (-(d_V : ℝ) - 1))
    (hL2 : (L_2 : ℝ) ≤ C_L2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU + (n_cU : ℝ) ^ 2 * Real.log (ε₂⁻¹)))
    (hK2 : (K_2 : ℝ) ≤ C_K2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU + (n_cU : ℝ) ^ 2 * Real.log (ε₂⁻¹)))
    (hκ2 : κ_2 ≤ C_κ2 * (n_cU : ℝ) ^ ((n_cU : ℝ) / 2 + 1) * (ε₂ / s₂) ^ (-(n_cU : ℝ) - 1)) :
    (P : ℝ) ≤ M_P * ε⁻¹ ∧ (N : ℝ) ≤ M_N * (2 * M_P ^ n_cW) * ε ^ (-(n_cW : ℝ) - 1) ∧
    (L_1 : ℝ) ≤ 2 * C_L1 * ((d_V : ℝ) ^ 2 * Real.log d_V +
      (d_V : ℝ) ^ 2 * ((n_cW : ℝ) + 1) * Real.log (ε⁻¹) +
      (d_V : ℝ) ^ 2 * Real.log (2 * M_P ^ n_cW)) ∧
    (K_1 : ℝ) ≤ 2 * C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V +
      (d_V : ℝ) ^ 2 * ((n_cW : ℝ) + 1) * Real.log (ε⁻¹) +
      (d_V : ℝ) ^ 2 * Real.log (2 * M_P ^ n_cW)) ∧
    κ_1 ≤ (2 ^ ((d_V : ℝ) + 1) * C_κ1) * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) *
      (2 * M_P ^ n_cW) ^ ((d_V : ℝ) + 1) * ε ^ (-((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)) ∧
    (H : ℝ) ≤ (2 * C' * M_N ^ d_V * (2 * M_P ^ n_cW) ^ (d_V + 1) + 1) *
      Real.sqrt n_cU * ε ^ (-((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)) ∧
    (L_2 : ℝ) ≤ C_L2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU +
      (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) * Real.log (ε⁻¹) +
      (n_cU : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V) +
      (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (2 * M_P ^ n_cW)) ∧
    (K_2 : ℝ) ≤ C_K2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU +
      (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) * Real.log (ε⁻¹) +
      (n_cU : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V) +
      (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (2 * M_P ^ n_cW)) ∧
    κ_2 ≤ C_κ2 * (n_cU : ℝ) ^ ((n_cU : ℝ) / 2 + 1) * (2 * s₂ * M_N ^ d_V) ^ ((n_cU : ℝ) + 1) *
      (2 * M_P ^ n_cW) ^ (((d_V : ℝ) + 1) * ((n_cU : ℝ) + 1)) *
      ε ^ (-((d_V : ℝ) + 1) * ((n_cU : ℝ) + 1) * ((n_cW : ℝ) + 1)) := by
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  have hMP1 : 1 ≤ M_P := by rw [hMP_eq]; linarith [mul_nonneg hC''.le (Real.sqrt_nonneg n_cW)]
  have hMN1 : 1 ≤ M_N := by rw [hMN_eq]; linarith [mul_nonneg hCV.le (Real.sqrt_nonneg d_V)]
  obtain ⟨hP_le, hε₁_pos, hε₁_half, hN_le, hε₂_pos, _, hε₂_inv_le, _⟩ :=
    mno_delta_le hk₀_pos hk₀ hCV hC'' hLfU hLU hε hε_half
      hP_eq hMP_eq hMN_eq hN_eq hε₁_eq hε₂_eq hδ_eq
  have hε₁_inv : ε₁⁻¹ ≤ 2 * M_P ^ n_cW * (ε⁻¹) ^ ((n_cW : ℝ) + 1) := by
    rw [hε₁_eq]; exact eps1_inv_le' hε hP_le n_cW
  have hlog_ε₁ : Real.log (ε₁⁻¹) ≤
      ((n_cW : ℝ) + 1) * Real.log (ε⁻¹) + Real.log (2 * M_P ^ n_cW) := by
    have h1 := Real.log_le_log (inv_pos.mpr hε₁_pos) hε₁_inv
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (inv_pos.mpr hε) _).ne',
      Real.log_rpow (inv_pos.mpr hε)] at h1; linarith
  obtain ⟨hL1_0, hK1_0, hκ1_0⟩ :=
    half_eps_func_bounds' hd_V hCL1.le hCK1.le hε₁_pos hε₁_half hL1 hK1 hκ1
  have hLK1 : ∀ {M : ℕ} {C : ℝ}, 0 ≤ C →
      (M : ℝ) ≤ 2 * C * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε₁⁻¹)) →
      (M : ℝ) ≤ 2 * C * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * ((n_cW : ℝ) + 1) *
        Real.log (ε⁻¹) + (d_V : ℝ) ^ 2 * Real.log (2 * M_P ^ n_cW)) := fun hC hM ↦
    hM.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hlog_ε₁ (sq_nonneg _))) (by positivity)).trans_eq (by ring))
  have hκ1' : κ_1 ≤ (2 ^ ((d_V : ℝ) + 1) * C_κ1) * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) *
      (2 * M_P ^ n_cW) ^ ((d_V : ℝ) + 1) * ε ^ (-((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)) := by
    have hrpow :=
      Real.rpow_le_rpow (inv_pos.mpr hε₁_pos).le hε₁_inv (by positivity : (0 : ℝ) ≤ d_V + 1)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (inv_nonneg.mpr hε.le) _),
      ← Real.rpow_mul (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le,
      ← Real.rpow_neg hε.le] at hrpow
    rw [rpow_neg_add_one' hε₁_pos] at hκ1_0
    have hexp_eq : -(((n_cW : ℝ) + 1) * ((d_V : ℝ) + 1)) = -((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) := by
      ring
    exact (hκ1_0.trans (mul_le_mul_of_nonneg_left (hrpow.trans_eq (by rw [hexp_eq]))
      (by positivity))).trans_eq (by ring)
  have hH_le : (H : ℝ) ≤ (2 * C' * M_N ^ d_V * (2 * M_P ^ n_cW) ^ (d_V + 1) + 1) *
      Real.sqrt n_cU * ε ^ (-((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt n_cU :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn_cU)
    have hpow2 : (2 : ℝ) ≤ (ε⁻¹) ^ ((d_V + 1) * (n_cW + 1)) := calc
      (2 : ℝ) ≤ ε⁻¹ := hinv2
      _ = (ε⁻¹) ^ 1 := (pow_one _).symm
      _ ≤ (ε⁻¹) ^ ((d_V + 1) * (n_cW + 1)) := pow_le_pow_right₀ (by linarith only [hinv2])
          (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos d_V) (Nat.succ_pos n_cW)))
    have hsum2 : 2 ≤ Real.sqrt n_cU * (ε⁻¹) ^ ((d_V + 1) * (n_cW + 1)) := by
      nlinarith only [h1, hpow2]
    have hceil : (⌈4 * C' * Real.sqrt n_cU * (P : ℝ) ^ n_cW * (N : ℝ) ^ d_V / ε⌉₊ : ℝ) ≤
        C' * Real.sqrt n_cU * ε₂⁻¹ + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans_eq (by rw [hε₂_eq]; field_simp [hε.ne'])
    have hmul := mul_le_mul_of_nonneg_left hε₂_inv_le (by positivity : 0 ≤ C' * Real.sqrt n_cU)
    have hpow_eq : (ε⁻¹) ^ ((d_V + 1) * (n_cW + 1)) =
        ε ^ (-((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)) := by
      rw [← Real.rpow_natCast (ε⁻¹), Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
      congr 1; push_cast; ring
    have hk_le2 : (k₀ : ℝ) ≤ 2 := by exact_mod_cast hk₀
    rw [hH_eq]; push_cast; rw [← hpow_eq]
    exact max_le (by nlinarith only [hk_le2, hsum2, (show 0 ≤ 2 * C' * M_N ^ d_V *
      (2 * M_P ^ n_cW) ^ (d_V + 1) by positivity)]) (by linarith only [hceil, hmul, hsum2])
  have hlog_ε₂ : Real.log (ε₂⁻¹) ≤ ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) * Real.log (ε⁻¹) +
      Real.log (2 * M_N ^ d_V) + ((d_V : ℝ) + 1) * Real.log (2 * M_P ^ n_cW) := by
    have h1 := Real.log_le_log (inv_pos.mpr hε₂_pos) hε₂_inv_le
    rw [Real.log_mul (by positivity) (by positivity : (0 : ℝ) < (ε⁻¹) ^ _).ne',
      Real.log_mul (by positivity) (by positivity : (0 : ℝ) < (2 * M_P ^ n_cW) ^ _).ne',
      Real.log_pow, Real.log_pow] at h1
    exact h1.trans_eq (by push_cast; ring)
  have hLK2 : ∀ {M : ℕ} {C : ℝ}, 0 ≤ C →
      (M : ℝ) ≤ C * ((n_cU : ℝ) ^ 2 * Real.log n_cU + (n_cU : ℝ) ^ 2 * Real.log (ε₂⁻¹)) →
      (M : ℝ) ≤ C * ((n_cU : ℝ) ^ 2 * Real.log n_cU + (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) *
        ((n_cW : ℝ) + 1) * Real.log (ε⁻¹) + (n_cU : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V) +
        (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (2 * M_P ^ n_cW)) := fun hC hM ↦
    hM.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hlog_ε₂ (sq_nonneg _))) hC).trans_eq (by ring))
  have hκ2' : κ_2 ≤ C_κ2 * (n_cU : ℝ) ^ ((n_cU : ℝ) / 2 + 1) *
      (2 * s₂ * M_N ^ d_V) ^ ((n_cU : ℝ) + 1) *
      (2 * M_P ^ n_cW) ^ (((d_V : ℝ) + 1) * ((n_cU : ℝ) + 1)) *
      ε ^ (-((d_V : ℝ) + 1) * ((n_cU : ℝ) + 1) * ((n_cW : ℝ) + 1)) := by
    have hε₂s_pos : 0 < ε₂ / s₂ := div_pos hε₂_pos (by linarith)
    have hε₂s_inv : (ε₂ / s₂)⁻¹ ≤ (2 * s₂ * M_N ^ d_V) * (2 * M_P ^ n_cW) ^ (d_V + 1) *
        (ε⁻¹) ^ ((d_V + 1) * (n_cW + 1)) := by
      rw [inv_div, div_eq_mul_inv, mul_comm s₂]
      exact (mul_le_mul_of_nonneg_right hε₂_inv_le (by linarith)).trans_eq (by ring)
    have h1 :=
      Real.rpow_le_rpow (inv_pos.mpr hε₂s_pos).le hε₂s_inv (by positivity : (0 : ℝ) ≤ n_cU + 1)
    have h1' : ((ε₂ / s₂)⁻¹) ^ ((n_cU : ℝ) + 1) ≤ (2 * s₂ * M_N ^ d_V) ^ ((n_cU : ℝ) + 1) *
        (2 * M_P ^ n_cW) ^ (((d_V : ℝ) + 1) * ((n_cU : ℝ) + 1)) *
        ε ^ (-((d_V : ℝ) + 1) * ((n_cU : ℝ) + 1) * ((n_cW : ℝ) + 1)) := by
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 * M_P ^ n_cW) (d_V + 1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (ε⁻¹) ((d_V + 1) * (n_cW + 1)), ← Real.rpow_mul (inv_nonneg.mpr hε.le),
        Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
      rw [show (((d_V + 1 : ℕ) : ℝ) * ((n_cU : ℝ) + 1)) = ((d_V : ℝ) + 1) * ((n_cU : ℝ) + 1) by
          push_cast; ring,
        show -((((d_V + 1) * (n_cW + 1) : ℕ) : ℝ) * ((n_cU : ℝ) + 1)) =
          -((d_V : ℝ) + 1) * ((n_cU : ℝ) + 1) * ((n_cW : ℝ) + 1) by push_cast; ring]
    rw [rpow_neg_add_one' hε₂s_pos] at hκ2
    exact (hκ2.trans (mul_le_mul_of_nonneg_left h1' (by positivity))).trans_eq (by ring)
  exact ⟨hP_le, hN_le, hLK1 hCL1.le hL1_0, hLK1 hCK1.le hK1_0, hκ1',
    hH_le, hLK2 hCL2.le hL2, hLK2 hCK2.le hK2, hκ2'⟩

private lemma mno_triple_combine {d_W d_U d_V n_cW n_cU P P' N N' H H' : ℕ}
    {γ_W γ_U γ_V β_W β_U β_V L_U L_V L_G L_calG r_G r_calG ε : ℝ}
    (hγ_W : 0 < γ_W) (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V) (hL_U : 0 ≤ L_U)
    (hL_G : 0 < L_G) (hL_calG : 0 < L_calG) (hr_G : 1 ≤ r_G) (hr_calG : 1 ≤ r_calG)
    (hP1 : 1 ≤ P) (hN1 : 1 ≤ N) (hPP' : P = P') (hNN' : N = N') (hHH' : H = H')
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_W) → ℝ) → (EuclideanSpace ℝ (Fin d_U) → ℝ) →
      (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hG_range : ∀ α ∈ BoundedCubeBall d_W γ_W β_W,
      (∀ u ∈ BoundedCubeBall d_U γ_U β_U, G α u ∈ V) ∧
      ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V (G α u₁) (G α u₂) ≤ L_calG * lpCubeDist d_U γ_U r_calG u₁ u₂)
    (hG_lip : ∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W, ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W,
      ∀ u ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V (G α₁ u) (G α₂ u) ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂)
    (y : Fin n_cW → EuclideanSpace ℝ (Fin d_W)) (c : Fin n_cU → EuclideanSpace ℝ (Fin d_U))
    (l' : Fin (P' ^ n_cW) → (EuclideanSpace ℝ (Fin n_cW) → ℝ))
    (α_p' : Fin (P' ^ n_cW) → (EuclideanSpace ℝ (Fin d_W) → ℝ))
    (τ' : Fin (N' ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
    (b' : Fin (H' ^ n_cU) → (EuclideanSpace ℝ (Fin n_cU) → ℝ))
    (u_k' : Fin (H' ^ n_cU) → (EuclideanSpace ℝ (Fin d_U) → ℝ))
    (hαp' : ∀ p', α_p' p' ∈ BoundedCubeBall d_W γ_W β_W)
    (hl_abs' : ∀ p', ∀ α ∈ W, |l' p' (sampleAtCenters y α)| ≤ 1)
    (hfW_appr' : ∀ f : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ,
      (∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W, ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W,
        |f α₁ - f α₂| ≤ (L_G * ((2 * γ_W) ^ d_W) ^ (1 / r_G)) * supCubeDist d_W γ_W α₁ α₂) →
      ∀ α ∈ W, |f α - ∑ p', f (α_p' p') * l' p' (sampleAtCenters y α)| ≤ ε / 2)
    (hτ_abs' : ∀ ℓ', ∀ x ∈ hypercube d_V γ_V, |τ' ℓ' x| ≤ 1)
    (hτ_appr' : ∀ v ∈ V, ∀ x ∈ hypercube d_V γ_V,
      |v x - ∑ ℓ', v (uniformGridPoint d_V γ_V N' ℓ') * τ' ℓ' x| ≤ (ε / (2 * (P : ℝ) ^ n_cW)) / 2)
    (hfU_appr' : ∀ f : (EuclideanSpace ℝ (Fin d_U) → ℝ) → ℝ,
      (∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
        |f u₁ - f u₂| ≤ (L_calG * ((2 * γ_U) ^ d_U) ^ (1 / r_calG)) * supCubeDist d_U γ_U u₁ u₂) →
      ∀ u ∈ U, |f u - ∑ k', f (u_k' k') * b' k' (sampleAtCenters c u)| ≤
        (ε / (2 * (P : ℝ) ^ n_cW)) / (2 * (N : ℝ) ^ d_V)) :
    let eP : Fin (P ^ n_cW) ≃ Fin (P' ^ n_cW) := Fin.castOrderIso (congrArg (· ^ n_cW) hPP')
    let eN : Fin (N ^ d_V) ≃ Fin (N' ^ d_V) := Fin.castOrderIso (congrArg (· ^ d_V) hNN')
    let eH : Fin (H ^ n_cU) ≃ Fin (H' ^ n_cU) := Fin.castOrderIso (congrArg (· ^ n_cU) hHH')
    ∀ α ∈ W, ∀ u ∈ U, ∀ x ∈ hypercube d_V γ_V,
      |G α u x - ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
        G (α_p' (eP p)) (u_k' (eH k)) (uniformGridPoint d_V γ_V N ℓ) *
          l' (eP p) (sampleAtCenters y α) * b' (eH k) (sampleAtCenters c u) * τ' (eN ℓ) x| ≤ ε := by
  intro eP eN eH α hα u hu x hx
  have hu_ball : u ∈ BoundedCubeBall d_U γ_U β_U :=
    subset_boundedCubeBall_of_isLipschitzBoundedSet hL_U hU hu
  have hstep1 : |G α u x - ∑ p : Fin (P ^ n_cW),
      G (α_p' (eP p)) u x * l' (eP p) (sampleAtCenters y α)| ≤ ε / 2 := by
    rw [Equiv.sum_comp eP fun p' ↦ G (α_p' p') u x * l' p' (sampleAtCenters y α)]
    exact hfW_appr' (fun α' ↦ G α' u x)
      (eval_input_lip_on_ball hγ_W hL_G hr_G hV (fun α' hα' ↦ (hG_range α' hα').1 u hu_ball)
        (fun α₁ h₁ α₂ h₂ ↦ hG_lip α₁ h₁ α₂ h₂ u hu_ball) hx) α hα
  have hstep2 : ∀ p : Fin (P ^ n_cW),
      |G (α_p' (eP p)) u x - ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
        G (α_p' (eP p)) (u_k' (eH k)) (uniformGridPoint d_V γ_V N ℓ) *
          b' (eH k) (sampleAtCenters c u) * τ' (eN ℓ) x| ≤
        ε / (2 * ((P ^ n_cW : ℕ) : ℝ)) := fun p ↦ by
    rw [Nat.cast_pow]; have hαp_ball := hαp' (eP p)
    have hV_step : |G (α_p' (eP p)) u x - ∑ ℓ : Fin (N ^ d_V),
        G (α_p' (eP p)) u (uniformGridPoint d_V γ_V N ℓ) * τ' (eN ℓ) x| ≤
        (ε / (2 * (P : ℝ) ^ n_cW)) / 2 := by
      have hsumN : ∀ (M : ℕ) (hM : N' = M) (e : Fin (M ^ d_V) ≃ Fin (N' ^ d_V)),
          (∀ ℓ, (e ℓ : ℕ) = (ℓ : ℕ)) →
          (∑ ℓ : Fin (M ^ d_V),
            G (α_p' (eP p)) u (uniformGridPoint d_V γ_V M ℓ) * τ' (e ℓ) x) =
          (∑ ℓ : Fin (N' ^ d_V),
            G (α_p' (eP p)) u (uniformGridPoint d_V γ_V N' ℓ) * τ' ℓ x) := by
        intro M hM e he; subst hM
        simp [show e = Equiv.refl _ from Equiv.ext fun k ↦ Fin.ext (he k)]
      rw [hsumN N hNN'.symm eN fun _ ↦ rfl]
      exact hτ_appr' (G (α_p' (eP p)) u) ((hG_range (α_p' (eP p)) hαp_ball).1 u hu_ball) x hx
    have hU_step : ∀ ℓ : Fin (N ^ d_V),
        |G (α_p' (eP p)) u (uniformGridPoint d_V γ_V N ℓ) -
          ∑ k : Fin (H ^ n_cU), G (α_p' (eP p)) (u_k' (eH k)) (uniformGridPoint d_V γ_V N ℓ) *
            b' (eH k) (sampleAtCenters c u)| ≤
          (ε / (2 * (P : ℝ) ^ n_cW)) / (2 * ((N ^ d_V : ℕ) : ℝ)) := fun ℓ ↦ by
      rw [Nat.cast_pow, Equiv.sum_comp eH fun k' ↦
        G (α_p' (eP p)) (u_k' k') (uniformGridPoint d_V γ_V N ℓ) * b' k' (sampleAtCenters c u)]
      exact hfU_appr' (fun w ↦ G (α_p' (eP p)) w (uniformGridPoint d_V γ_V N ℓ))
        (eval_input_lip_on_ball hγ_U hL_calG hr_calG hV
          (hG_range (α_p' (eP p)) hαp_ball).1 (hG_range (α_p' (eP p)) hαp_ball).2
          (uniformGridPoint_mem_hypercube hγ_V.le ℓ)) u hu
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    exact weighted_sum_approx_err' (Nat.one_le_pow d_V N hN1)
      (fun ℓ ↦ hτ_abs' (eN ℓ) x hx) hV_step hU_step
  have hsum_eq :
      (∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
        G (α_p' (eP p)) (u_k' (eH k)) (uniformGridPoint d_V γ_V N ℓ) *
          l' (eP p) (sampleAtCenters y α) * b' (eH k) (sampleAtCenters c u) * τ' (eN ℓ) x) =
      ∑ p : Fin (P ^ n_cW), (∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
        G (α_p' (eP p)) (u_k' (eH k)) (uniformGridPoint d_V γ_V N ℓ) *
          b' (eH k) (sampleAtCenters c u) * τ' (eN ℓ) x) * l' (eP p) (sampleAtCenters y α) :=
    Finset.sum_congr rfl fun p _ ↦ by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hsum_eq]; exact weighted_sum_approx_err' (Nat.one_le_pow n_cW P hP1)
    (fun p ↦ hl_abs' (eP p) α hα) hstep1 hstep2

/-- Quantitative multiple-operator ReLU scaling law (`Theorem 3.16`, unconditional linear widths
`2 * d_V`, `2 * n_{c_U}`, `2 * n_{c_W}`, under standard Lean axioms) for `0 < ε ≤ 1 / 2`. -/
theorem exists_multiple_operator_scaling_approx {d_W d_U d_V : ℕ} (hd_V : 1 ≤ d_V)
    {γ_W γ_U γ_V β_W β_U β_V L_W L_U L_V L_G L_calG r_G r_calG : ℝ}
    (hγ_W : 0 < γ_W) (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V)
    (hβ_W : 0 < β_W) (hβ_U : 0 < β_U)
    (hL_W : 0 < L_W) (hL_U : 0 < L_U) (hL_V : 0 < L_V)
    (hL_G : 0 < L_G) (hL_calG : 0 < L_calG) (hr_G : 1 ≤ r_G) (hr_calG : 1 ≤ r_calG)
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)}
    (hW : IsLipschitzBoundedSet d_W γ_W L_W β_W W)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_W) → ℝ) → (EuclideanSpace ℝ (Fin d_U) → ℝ) →
      (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hG_range : ∀ α ∈ BoundedCubeBall d_W γ_W β_W,
      (∀ u ∈ BoundedCubeBall d_U γ_U β_U, G α u ∈ V) ∧
      ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V (G α u₁) (G α u₂) ≤ L_calG * lpCubeDist d_U γ_U r_calG u₁ u₂)
    (hG_lip : ∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W, ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W,
      ∀ u ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V (G α₁ u) (G α₂ u) ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂) :
    ∃ C_V C_δ C' C_ζ C'' C_L1 C_K1 C_κ1 C_L2 C_K2 C_κ2 C_L3 C_K3 C_κ3 : ℝ,
      0 < C_V ∧ 0 < C_δ ∧ 0 < C' ∧ 0 < C_ζ ∧ 0 < C'' ∧
      0 < C_L1 ∧ 0 < C_K1 ∧ 0 < C_κ1 ∧
      0 < C_L2 ∧ 0 < C_K2 ∧ 0 < C_κ2 ∧
      0 < C_L3 ∧ 0 < C_K3 ∧ 0 < C_κ3 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let ζ := C_ζ * ε
        ∀ {n_cW : ℕ} (y : Fin n_cW → EuclideanSpace ℝ (Fin d_W)),
          (∀ m, y m ∈ hypercube d_W γ_W) →
          (∀ α_x ∈ hypercube d_W γ_W, ∃ m : Fin n_cW, α_x ∈ Metric.ball (y m) ζ) →
          let P := max 2 ⌈2 * C'' * Real.sqrt n_cW / ε⌉₊
          let M_P := 2 * C'' * Real.sqrt n_cW + 1
          let M_N := 2 * C_V * Real.sqrt d_V + 1
          let N := max 2 ⌈4 * C_V * Real.sqrt d_V * (P : ℝ) ^ n_cW / ε⌉₊
          let δ := C_δ * ε ^ ((d_V + 1) * (n_cW + 1)) /
            (M_N ^ d_V * (2 * M_P ^ n_cW) ^ (d_V + 1))
          ∀ {n_cU : ℕ} (c : Fin n_cU → EuclideanSpace ℝ (Fin d_U)),
            (∀ m, c m ∈ hypercube d_U γ_U) →
            (∀ u_x ∈ hypercube d_U γ_U, ∃ m : Fin n_cU, u_x ∈ Metric.ball (c m) δ) →
            let H := max 2 ⌈4 * C' * Real.sqrt n_cU * (P : ℝ) ^ n_cW * (N : ℝ) ^ d_V / ε⌉₊
            ∃ (L_1 K_1 : ℕ) (κ_1 : ℝ)
              (τ : Fin (N ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
              (L_2 K_2 : ℕ) (κ_2 : ℝ)
              (b : Fin (H ^ n_cU) → (EuclideanSpace ℝ (Fin n_cU) → ℝ))
              (u_k : Fin (H ^ n_cU) → (EuclideanSpace ℝ (Fin d_U) → ℝ))
              (L_3 K_3 : ℕ) (κ_3 : ℝ)
              (l : Fin (P ^ n_cW) → (EuclideanSpace ℝ (Fin n_cW) → ℝ))
              (α_p : Fin (P ^ n_cW) → (EuclideanSpace ℝ (Fin d_W) → ℝ)),
              (P : ℝ) ≤ M_P * ε⁻¹ ∧
              (L_3 : ℝ) ≤ C_L3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
                (n_cW : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
              (K_3 : ℝ) ≤ C_K3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
                (n_cW : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
              κ_3 ≤ C_κ3 * (n_cW : ℝ) ^ ((n_cW : ℝ) / 2 + 1) * ε ^ (-(n_cW : ℝ) - 1) ∧
              InReluClass (hypercube n_cW β_W) L_3 (2 * n_cW) K_3 κ_3 1 l ∧
              (∀ p z, 0 ≤ l p z ∧ l p z ≤ 1) ∧
              (∀ z ∈ hypercube n_cW β_W, (∑ p : Fin (P ^ n_cW), l p z) = 1) ∧
              (∀ p, α_p p ∈ BoundedCubeBall d_W γ_W β_W) ∧
              (N : ℝ) ≤ M_N * (2 * M_P ^ n_cW) * ε ^ (-(n_cW : ℝ) - 1) ∧
              (L_1 : ℝ) ≤ C_L1 * ((d_V : ℝ) ^ 2 * Real.log d_V +
                (d_V : ℝ) ^ 2 * ((n_cW : ℝ) + 1) * Real.log (ε⁻¹) +
                (d_V : ℝ) ^ 2 * Real.log (2 * M_P ^ n_cW)) ∧
              (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V +
                (d_V : ℝ) ^ 2 * ((n_cW : ℝ) + 1) * Real.log (ε⁻¹) +
                (d_V : ℝ) ^ 2 * Real.log (2 * M_P ^ n_cW)) ∧
              κ_1 ≤ C_κ1 * (d_V : ℝ) ^ ((d_V : ℝ) / 2 + 1) *
                (2 * M_P ^ n_cW) ^ ((d_V : ℝ) + 1) *
                ε ^ (-((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)) ∧
              InReluClass (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ ∧
              (∀ ℓ x, 0 ≤ τ ℓ x ∧ τ ℓ x ≤ 1) ∧
              (∀ x ∈ hypercube d_V γ_V, (∑ ℓ : Fin (N ^ d_V), τ ℓ x) = 1) ∧
              (H : ℝ) ≤ (2 * C' * M_N ^ d_V * (2 * M_P ^ n_cW) ^ (d_V + 1) + 1) *
                Real.sqrt n_cU * ε ^ (-((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)) ∧
              (L_2 : ℝ) ≤ C_L2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU +
                (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) * Real.log (ε⁻¹) +
                (n_cU : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V) +
                (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (2 * M_P ^ n_cW)) ∧
              (K_2 : ℝ) ≤ C_K2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU +
                (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) * Real.log (ε⁻¹) +
                (n_cU : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V) +
                (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (2 * M_P ^ n_cW)) ∧
              κ_2 ≤ C_κ2 * (n_cU : ℝ) ^ ((n_cU : ℝ) / 2 + 1) *
                (2 * M_N ^ d_V) ^ ((n_cU : ℝ) + 1) *
                (2 * M_P ^ n_cW) ^ (((d_V : ℝ) + 1) * ((n_cU : ℝ) + 1)) *
                ε ^ (-((d_V : ℝ) + 1) * ((n_cU : ℝ) + 1) * ((n_cW : ℝ) + 1)) ∧
              InReluClass (hypercube n_cU β_U) L_2 (2 * n_cU) K_2 κ_2 1 b ∧
              (∀ k z, 0 ≤ b k z ∧ b k z ≤ 1) ∧
              (∀ z ∈ hypercube n_cU β_U, (∑ k : Fin (H ^ n_cU), b k z) = 1) ∧
              (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U β_U) ∧
              (∀ α ∈ W, ∀ u ∈ U,
                supCubeDist d_V γ_V (G α u)
                  (fun x ↦ ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
                    G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                      l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x) ≤ ε ∧
                ∀ x ∈ hypercube d_V γ_V,
                  |G α u x - ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
                    G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                      l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x| ≤ ε) ∧
              sSup (Set.range fun q : W × U × hypercube d_V γ_V ↦
                |G q.1.1 q.2.1.1 q.2.2.1 -
                  ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
                    G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                      l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters c q.2.1.1) *
                      τ ℓ q.2.2.1|) ≤ ε := by
  obtain ⟨C_V, C_L1_0, C_K1_0, C_κ1_0, hCV, hCL1, hCK1, hCκ1, hV_approx⟩ :=
    exists_function_scaling_approx hγ_V hL_V
  set L_fU : ℝ := L_calG * ((2 * γ_U) ^ d_U) ^ (1 / r_calG)
  set L_fW : ℝ := L_G * ((2 * γ_W) ^ d_W) ^ (1 / r_G)
  have hLfU : 0 < L_fU := by positivity
  have hLfW : 0 < L_fW := by positivity
  obtain ⟨C', C_L2_0, C_K2_0, C_κ2_0, hC', hCL2, hCK2, hCκ2, hU_approx⟩ :=
    exists_functional_scaling_approx hβ_U hLfU
  obtain ⟨C''_2, C_L3_0, C_K3_0, C_κ3_0, hC''2, hCL3, hCK3, hCκ3, hW_approx⟩ :=
    exists_functional_scaling_approx hβ_W (mul_pos two_pos hLfW)
  set C'' : ℝ := C''_2 / 2
  have hC'' : 0 < C'' := by dsimp [C'']; positivity
  set C_δ : ℝ := 1 / (4 * L_fU * L_U)
  set C_ζ : ℝ := 1 / (4 * L_fW * L_W)
  refine ⟨C_V, C_δ, C', C_ζ, C'', 2 * C_L1_0, 2 * C_K1_0, 2 ^ ((d_V : ℝ) + 1) * C_κ1_0,
    C_L2_0, C_K2_0, C_κ2_0, C_L3_0, C_K3_0, C_κ3_0,
    hCV, by positivity, hC', by positivity, hC'', by positivity, by positivity, by positivity,
    hCL2, hCK2, hCκ2, hCL3, hCK3, hCκ3, ?_⟩
  intro ε hε hε_half ζ n_cW y hy_mem hy_cov P M_P M_N N δ n_cU c hc_mem hc_cov H
  have hn_cU : 1 ≤ n_cU := nonempty_cover_pos' hγ_U.le hc_cov
  have hP1 : 1 ≤ P := le_trans (by decide) (le_max_left 2 _)
  have hN1 : 1 ≤ N := le_trans (by decide) (le_max_left 2 _)
  have hP_pow1 : (1 : ℝ) ≤ (P : ℝ) ^ n_cW := one_le_pow₀ (by exact_mod_cast hP1)
  have hζ_eq : (1 / (2 * (2 * L_fW) * L_W)) * ε = ζ := by dsimp only [ζ, C_ζ]; ring
  have hy_cov' : ∀ α_x ∈ hypercube d_W γ_W,
      ∃ m : Fin n_cW, α_x ∈ Metric.ball (y m) ((1 / (2 * (2 * L_fW) * L_W)) * ε) :=
    fun α_x hα ↦ by simpa only [hζ_eq] using hy_cov α_x hα
  let P' := max 2 ⌈C''_2 * Real.sqrt n_cW / ε⌉₊
  have hPP' : P = P' := by
    dsimp only [P, P', C'']; rw [show 2 * (C''_2 / 2) * Real.sqrt n_cW / ε =
      C''_2 * Real.sqrt n_cW / ε by ring]
  obtain ⟨L_3, K_3, κ_3, l', α_p', hL3', hK3', hκ3', hl_class', hl_bdd', hl_sum', hαp',
    hfW_appr'⟩ := hW_approx hγ_W hL_W hε hε_half y hy_mem hy_cov'
  set ε₁ : ℝ := ε / (2 * (P : ℝ) ^ n_cW)
  have hε₁_pos : 0 < ε₁ := eps_div_pos' hε hP_pow1
  let N' := max 2 ⌈C_V * Real.sqrt d_V / (ε₁ / 2)⌉₊
  have hNN' : N = N' := by
    dsimp only [N, N', ε₁]
    rw [show C_V * Real.sqrt d_V / (ε / (2 * (P : ℝ) ^ n_cW) / 2) =
      4 * C_V * Real.sqrt d_V * (P : ℝ) ^ n_cW / ε by field_simp [hε.ne']; ring]
  obtain ⟨L_1, K_1, κ_1, τ', hL1, hK1, hκ1, hτ_class', hτ_bdd', hτ_sum', hτ_appr'⟩ :=
    hV_approx hd_V (half_pos hε₁_pos) (by linarith [eps_div_le_half' hε_half hP_pow1])
  set ε₂ : ℝ := ε / (4 * (P : ℝ) ^ n_cW * (N : ℝ) ^ d_V)
  obtain ⟨_, _, _, _, hε₂_pos, hε₂_half, _, hδ_le_aux⟩ :=
    mno_delta_le (by decide) le_rfl hCV hC'' hLfU hL_U hε hε_half
      rfl rfl rfl rfl rfl rfl rfl
  have hc_cov' : ∀ u_x ∈ hypercube d_U γ_U,
      ∃ m : Fin n_cU, u_x ∈ Metric.ball (c m) ((1 / (2 * L_fU * L_U)) * ε₂) := fun u_x hu_x ↦
    let ⟨m, hm⟩ := hc_cov u_x hu_x; ⟨m, Metric.ball_subset_ball hδ_le_aux hm⟩
  let H' := max 2 ⌈C' * Real.sqrt n_cU / ε₂⌉₊
  have hHH' : H = H' := by
    dsimp only [H, H', ε₂]
    rw [show C' * Real.sqrt n_cU / (ε / (4 * (P : ℝ) ^ n_cW * (N : ℝ) ^ d_V)) =
      4 * C' * Real.sqrt n_cU * (P : ℝ) ^ n_cW * (N : ℝ) ^ d_V / ε by field_simp [hε.ne']]
  obtain ⟨L_2, K_2, κ_2, b', u_k', hL2, hK2, hκ2, hb_class', hb_bdd', hb_sum', huk', hfU_appr'⟩ :=
    hU_approx hγ_U hL_U hε₂_pos hε₂_half c hc_mem hc_cov'
  obtain ⟨hP_le, hN_le, hL1', hK1', hκ1', hH_le, hL2', hK2', hκ2'⟩ :=
    mno_compose_eps_bounds (by decide) le_rfl hn_cU hd_V hCV hCL1 hCK1 hCκ1 hC' hCL2 hCK2
      hCκ2 hC'' hLfU hL_U le_rfl hε hε_half rfl rfl rfl rfl rfl rfl rfl rfl
      hL1 hK1 hκ1 hL2 hK2 (by simpa using hκ2)
  let eP : Fin (P ^ n_cW) ≃ Fin (P' ^ n_cW) := Fin.castOrderIso (congrArg (· ^ n_cW) hPP')
  let eN : Fin (N ^ d_V) ≃ Fin (N' ^ d_V) := Fin.castOrderIso (congrArg (· ^ d_V) hNN')
  let eH : Fin (H ^ n_cU) ≃ Fin (H' ^ n_cU) := Fin.castOrderIso (congrArg (· ^ n_cU) hHH')
  have hG_err := mno_triple_combine hγ_W hγ_U hγ_V hL_U.le hL_G hL_calG hr_G hr_calG hP1 hN1
    hPP' hNN' hHH' hU hV hG_range hG_lip y c l' α_p' τ' b' u_k' hαp'
    (fun p' α _ ↦ abs_le.mpr ⟨by linarith [(hl_bdd' p' (sampleAtCenters y α)).1],
      (hl_bdd' p' (sampleAtCenters y α)).2⟩)
    (fun f hf α hα ↦ by
      have h2 := hfW_appr' hW (fun w ↦ 2 * f w) (fun w₁ hw₁ w₂ hw₂ ↦ by
        rw [← mul_sub, abs_mul, abs_of_pos two_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hf w₁ hw₁ w₂ hw₂) zero_le_two) α hα
      have hpull : 2 * f α - ∑ p', 2 * f (α_p' p') * l' p' (sampleAtCenters y α) =
          2 * (f α - ∑ p', f (α_p' p') * l' p' (sampleAtCenters y α)) := by
        rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, abs_mul, abs_of_pos two_pos] at h2; linarith)
    (fun ℓ' x _ ↦ abs_le.mpr ⟨by linarith [(hτ_bdd' ℓ' x).1], (hτ_bdd' ℓ' x).2⟩)
    (fun v hv x hx ↦ (hτ_appr' hV v hv).2 x hx)
    (fun f hf u hu ↦ (hfU_appr' hU f hf u hu).trans_eq (by ring))
  refine ⟨L_1, K_1, κ_1, fun ℓ ↦ τ' (eN ℓ), L_2, K_2, κ_2, fun k ↦ b' (eH k),
    fun k ↦ u_k' (eH k), L_3, K_3, κ_3, fun p ↦ l' (eP p), fun p ↦ α_p' (eP p),
    hP_le, hL3', hK3', hκ3', ?_, fun p z ↦ hl_bdd' (eP p) z,
    fun z hz ↦ (Equiv.sum_comp eP fun p' ↦ l' p' z).trans (hl_sum' z hz),
    fun p ↦ hαp' (eP p), hN_le, hL1', hK1', hκ1', ?_, fun ℓ x ↦ hτ_bdd' (eN ℓ) x,
    fun x hx ↦ (Equiv.sum_comp eN fun ℓ' ↦ τ' ℓ' x).trans (hτ_sum' x hx),
    hH_le, hL2', hK2', ?_, ?_, fun k z ↦ hb_bdd' (eH k) z,
    fun z hz ↦ (Equiv.sum_comp eH fun k' ↦ b' k' z).trans (hb_sum' z hz),
    fun k ↦ huk' (eH k),
    fun α hα u hu ↦ ⟨supCubeDist_le hγ_V.le (hG_err α hα u hu), hG_err α hα u hu⟩,
    Real.sSup_le ?_ hε.le⟩
  · rw [inReluClass_iff] at hl_class' ⊢; exact fun p ↦ hl_class' (eP p)
  · rw [inReluClass_iff] at hτ_class' ⊢; exact fun ℓ ↦ hτ_class' (eN ℓ)
  · simpa using hκ2'
  · rw [inReluClass_iff] at hb_class' ⊢; exact fun k ↦ hb_class' (eH k)
  · rintro _ ⟨⟨α, u, x⟩, rfl⟩; exact hG_err α.1 α.2 u.1 u.2 x.1 x.2

/-! ### Section 3: Total Parameter Budget Scaling Rate (Remark 3.17) -/

private lemma mul_exp_le_exp' {A Y : ℝ} : A * Real.exp Y ≤ Real.exp (Y + A) := by
  rw [add_comm, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp A]) (Real.exp_pos Y).le

private lemma prod_E_pow_le_exp' {A E : ℝ} (hA : 0 ≤ A) (hE : 1 ≤ E) {k : ℕ} :
    A * E ^ k ≤ Real.exp ((A + k) * E) := by
  have hEexp : E ≤ Real.exp E := by linarith [Real.add_one_le_exp E]
  have hEk : E ^ k ≤ Real.exp ((k : ℝ) * E) :=
    (pow_le_pow_left₀ (by linarith only [hE]) hEexp k).trans_eq (by rw [← Real.exp_nat_mul])
  exact ((mul_le_mul_of_nonneg_left hEk hA).trans mul_exp_le_exp').trans
    (Real.exp_le_exp.mpr (by nlinarith only [hA, hE]))

private lemma exp_pow_E_le' {x c E : ℝ} {n : ℕ} (hx : 0 ≤ x) (h : x ≤ Real.exp (c * E)) :
    x ^ n ≤ Real.exp ((n : ℝ) * c * E) :=
  (pow_le_pow_left₀ hx h n).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)

private lemma three_mul_exp_exp_le' {X : ℝ} (hX : 0 ≤ X) :
    3 * Real.exp (Real.exp X) ≤ Real.exp (Real.exp (X + 2)) := by
  have h1 : 1 ≤ Real.exp X := Real.one_le_exp hX
  have hlog3 : Real.log 3 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hexp2 : 4 ≤ Real.exp 2 := by
    have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  calc 3 * Real.exp (Real.exp X) = Real.exp (Real.exp X + Real.log 3) := by
        rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm]
    _ ≤ Real.exp (Real.exp (X + 2)) := Real.exp_le_exp.mpr (by rw [Real.exp_add]; nlinarith)

private lemma mno_budget_exp_core {d_W d_U d_V : ℕ}
    {γ_W γ_U C_V C_δ C' C_ζ C'' C_K1 C_K2 C_K3 : ℝ}
    (hγ_W : 0 < γ_W) (hγ_U : 0 < γ_U) (hCV : 0 < C_V) (hCδ : 0 < C_δ) (hC' : 0 < C')
    (hCζ : 0 < C_ζ) (hC'' : 0 < C'') (hCK1 : 0 < C_K1) (hCK2 : 0 < C_K2) (hCK3 : 0 < C_K3) :
    ∃ θ₁ C_const : ℝ, 0 < θ₁ ∧ 0 ≤ C_const ∧
      ∀ {n_cW P N n_cU H K_1 K_2 K_3 : ℕ} {M_P M_N δ ε : ℝ},
        0 < ε → ε ≤ 1 / 2 → 1 ≤ Real.log (ε⁻¹) → 1 ≤ n_cW → 1 ≤ n_cU →
        M_P = 2 * C'' * Real.sqrt n_cW + 1 → M_N = 2 * C_V * Real.sqrt d_V + 1 →
        δ = C_δ * ε ^ ((d_V + 1) * (n_cW + 1)) / (M_N ^ d_V * (2 * M_P ^ n_cW) ^ (d_V + 1)) →
        (n_cW : ℝ) ≤ (2 * γ_W * Real.sqrt d_W / (C_ζ * ε) + 1) ^ d_W →
        (n_cU : ℝ) ≤ (2 * γ_U * Real.sqrt d_U / δ + 1) ^ d_U →
        (P : ℝ) ≤ M_P * ε⁻¹ → (N : ℝ) ≤ M_N * (2 * M_P ^ n_cW) * ε ^ (-(n_cW : ℝ) - 1) →
        (H : ℝ) ≤ (2 * C' * M_N ^ d_V * (2 * M_P ^ n_cW) ^ (d_V + 1) + 1) *
          Real.sqrt n_cU * ε ^ (-((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)) →
        (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * ((n_cW : ℝ) + 1) *
          Real.log (ε⁻¹) + (d_V : ℝ) ^ 2 * Real.log (2 * M_P ^ n_cW)) →
        (K_2 : ℝ) ≤ C_K2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU + (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) *
          ((n_cW : ℝ) + 1) * Real.log (ε⁻¹) + (n_cU : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V) +
          (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (2 * M_P ^ n_cW)) →
        (K_3 : ℝ) ≤ C_K3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW + (n_cW : ℝ) ^ 2 * Real.log (ε⁻¹)) →
        (P : ℝ) ^ n_cW * (K_3 : ℝ) + (N : ℝ) ^ d_V * (K_1 : ℝ) + (H : ℝ) ^ n_cU * (K_2 : ℝ) ≤
          Real.exp (Real.exp (θ₁ * Real.log (ε⁻¹) * Real.exp ((d_W : ℝ) * Real.log (ε⁻¹)) +
            C_const)) := by
  let A_W := 2 * γ_W * Real.sqrt d_W / C_ζ + 1
  let C_W0 := A_W ^ d_W
  let c_P1 := (2 * C'' + 1) * C_W0
  let c_MP := 2 + C_W0 * (c_P1 + d_W)
  let M_N0 := 2 * C_V * Real.sqrt d_V + 1
  let c_δ := 1 / C_δ + ((d_V : ℝ) + 1) * (C_W0 + 1) + M_N0 ^ d_V + ((d_V : ℝ) + 1) * c_MP
  let C_U0 := (2 * γ_U * Real.sqrt d_U + 1) ^ d_U
  let θ_U := (d_U : ℝ) * c_δ
  let c_H := (2 * C' * M_N0 ^ d_V + 1) + ((d_V : ℝ) + 1) * c_MP + C_U0 + θ_U +
    ((d_V : ℝ) + 1) * (C_W0 + 1)
  let c_PK3 := C_W0 * (c_P1 + d_W + 1) + C_K3 * (C_W0 ^ 3 + C_W0 ^ 2) + 3
  let c_NK1 := (d_V : ℝ) * (M_N0 + c_MP + C_W0 + 1) +
    C_K1 * ((d_V : ℝ) ^ 3 + (d_V : ℝ) ^ 2 * (C_W0 + 1) + (d_V : ℝ) ^ 2 * c_MP) + 1
  let A_in := C_U0 + ((d_V : ℝ) + 1) * (C_W0 + 1) + 2 * M_N0 ^ d_V + ((d_V : ℝ) + 1) * c_MP
  let θ_U1 := max θ_U 1
  let A_K2 := C_K2 * C_U0 ^ 2 * A_in
  let c_HK2 := C_U0 * c_H + 3 * θ_U1 + A_K2
  let θ₁ := max 3 (3 * θ_U1)
  let A_max := max 1 (max c_PK3 (max c_NK1 c_HK2))
  refine ⟨θ₁, A_max + 2, by positivity, by positivity, ?_⟩
  intro n_cW P N n_cU H K_1 K_2 K_3 M_P M_N δ ε hε hε_half ht1 hncW1 hncU1 hMP_eq hMN_eq hδ_eq
    hncW_cov hncU_cov hP hN hH hK1 hK2 hK3
  set t := Real.log (ε⁻¹); set E := t * Real.exp ((d_W : ℝ) * t)
  have hε_inv : ε⁻¹ = Real.exp t := (Real.exp_log (inv_pos.mpr hε)).symm
  have hexp_dWt : 1 ≤ Real.exp ((d_W : ℝ) * t) := Real.one_le_exp (by positivity)
  have ht_le_E : t ≤ E := le_mul_of_one_le_right (by positivity) hexp_dWt
  have hexp_le_E : Real.exp ((d_W : ℝ) * t) ≤ E := le_mul_of_one_le_left (by positivity) ht1
  have h1_E : 1 ≤ E := le_trans ht1 ht_le_E
  have hCW0_1 : 1 ≤ C_W0 :=
    one_le_pow₀ (by dsimp [A_W]; linarith [show 0 ≤ 2 * γ_W * Real.sqrt d_W / C_ζ by positivity])
  have hMN1 : 1 ≤ M_N := by rw [hMN_eq]; linarith [show 0 ≤ 2 * C_V * Real.sqrt d_V by positivity]
  have hMP1 : 1 ≤ M_P := by rw [hMP_eq]; linarith [show 0 ≤ 2 * C'' * Real.sqrt n_cW by positivity]
  have hncW_1 : (1 : ℝ) ≤ (n_cW : ℝ) := by exact_mod_cast hncW1
  have hncU_1 : (1 : ℝ) ≤ (n_cU : ℝ) := by exact_mod_cast hncU1
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hncW_le : (n_cW : ℝ) ≤ C_W0 * Real.exp ((d_W : ℝ) * t) := by
    have h2inv : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
    have hbase : 2 * γ_W * Real.sqrt d_W / (C_ζ * ε) + 1 ≤ A_W * ε⁻¹ := by
      dsimp [A_W]; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      nlinarith only [h2inv, (show 0 ≤ 2 * γ_W * Real.sqrt d_W * C_ζ⁻¹ by positivity)]
    exact (hncW_cov.trans (pow_le_pow_left₀ (by positivity) hbase _)).trans_eq
      (by rw [mul_pow, hε_inv, ← Real.exp_nat_mul])
  have hncW_t_E : (n_cW : ℝ) * t ≤ C_W0 * E :=
    (mul_le_mul_of_nonneg_right hncW_le (by positivity)).trans_eq (by dsimp [E]; ring)
  have hncW_E : (n_cW : ℝ) ≤ C_W0 * E :=
    hncW_le.trans (mul_le_mul_of_nonneg_left hexp_le_E (by positivity))
  have hncW1_E : ((n_cW : ℝ) + 1) * t ≤ (C_W0 + 1) * E :=
    (mul_le_mul_of_nonneg_right (add_le_add hncW_le hexp_dWt) (by positivity)).trans_eq
      (by dsimp [E]; ring)
  have hMP_le : M_P ≤ Real.exp ((c_P1 + d_W) * t) := by
    have hsq : Real.sqrt n_cW ≤ n_cW :=
      by nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n_cW), hncW_1, Real.sqrt_nonneg n_cW]
    have h1 : M_P ≤ c_P1 * Real.exp ((d_W : ℝ) * t) := by
      rw [hMP_eq]; dsimp [c_P1]
      nlinarith only [hsq.trans hncW_le, one_le_mul_of_one_le_of_one_le hCW0_1 hexp_dWt, hC'']
    exact (h1.trans mul_exp_le_exp').trans
      (Real.exp_le_exp.mpr (by nlinarith only [ht1, h1_E, (show 0 ≤ c_P1 by positivity)]))
  have h2MP_le : 2 * M_P ^ n_cW ≤ Real.exp (c_MP * E) := by
    have hpow : M_P ^ n_cW ≤ Real.exp (C_W0 * (c_P1 + d_W) * E) :=
      (exp_pow_E_le' (by positivity) hMP_le).trans (Real.exp_le_exp.mpr (by
        rw [show (n_cW : ℝ) * (c_P1 + d_W) * t = ((n_cW : ℝ) * t) * (c_P1 + d_W) by ring]
        exact (mul_le_mul_of_nonneg_right hncW_t_E (by positivity)).trans_eq (by ring)))
    exact ((mul_le_mul_of_nonneg_left hpow (by norm_num)).trans mul_exp_le_exp').trans
      (Real.exp_le_exp.mpr (by dsimp [c_MP]; nlinarith only [h1_E]))
  have hlog_2MP : Real.log (2 * M_P ^ n_cW) ≤ c_MP * E := by
    simpa [Real.log_exp] using Real.log_le_log (by positivity : 0 < 2 * M_P ^ n_cW) h2MP_le
  have hrpow_eps : ε ^ (-(n_cW : ℝ) - 1) ≤ Real.exp ((C_W0 + 1) * E) := by
    rw [rpow_neg_add_one' hε, hε_inv, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hncW1_E)
  have hδ_inv_le : δ⁻¹ ≤ Real.exp (c_δ * E) := by
    have hinv_eq : δ⁻¹ = (1 / C_δ) * (ε⁻¹) ^ ((d_V + 1) * (n_cW + 1)) * M_N ^ d_V *
        (2 * M_P ^ n_cW) ^ (d_V + 1) := by
      rw [hδ_eq, inv_div, inv_pow]; field_simp [hε.ne', hCδ.ne']
    have f1 : 1 / C_δ ≤ Real.exp ((1 / C_δ) * E) := by
      simpa using prod_E_pow_le_exp' (k := 0) (show 0 ≤ 1 / C_δ by positivity) h1_E
    have f2 : (ε⁻¹) ^ ((d_V + 1) * (n_cW + 1)) ≤ Real.exp (((d_V : ℝ) + 1) * (C_W0 + 1) * E) := by
      rw [hε_inv, ← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      push_cast; rw [mul_assoc ((d_V : ℝ) + 1)]
      exact (mul_le_mul_of_nonneg_left hncW1_E (by positivity)).trans_eq (by ring)
    have f3 : M_N ^ d_V ≤ Real.exp (M_N ^ d_V * E) := by
      simpa using prod_E_pow_le_exp' (k := 0) (show 0 ≤ M_N ^ d_V by positivity) h1_E
    have f4 := exp_pow_E_le' (n := d_V + 1) (by positivity) h2MP_le
    rw [hinv_eq]
    exact (mul_le_mul (mul_le_mul (mul_le_mul f1 f2 (by positivity) (by positivity))
      f3 (by positivity) (by positivity)) f4 (by positivity) (by positivity)).trans_eq
      (by simp only [← Real.exp_add]; dsimp [c_δ, M_N0]; rw [hMN_eq]; push_cast; ring_nf)
  have hncU_le : (n_cU : ℝ) ≤ C_U0 * Real.exp (θ_U * E) := by
    have h1_exp : 1 ≤ Real.exp (c_δ * E) := Real.one_le_exp (by positivity)
    have hbase : 2 * γ_U * Real.sqrt d_U / δ + 1 ≤
        (2 * γ_U * Real.sqrt d_U + 1) * Real.exp (c_δ * E) := by
      rw [div_eq_mul_inv]; nlinarith only [hδ_inv_le, h1_exp,
        (show 0 ≤ 2 * γ_U * Real.sqrt d_U by positivity)]
    exact (hncU_cov.trans (pow_le_pow_left₀ (by positivity) hbase _)).trans_eq
      (by rw [mul_pow, ← Real.exp_nat_mul]; dsimp [C_U0, θ_U]; ring_nf)
  have hE_le_θ1 : E ≤ Real.exp (θ₁ * E) := by
    have hθ : 1 ≤ θ₁ := le_trans (by norm_num) (le_max_left 3 _)
    have hE1 : E ≤ θ₁ * E := le_mul_of_one_le_left (by positivity) hθ
    exact hE1.trans (le_trans (by linarith only) (Real.add_one_le_exp (θ₁ * E)))
  have hAmax_le : ∀ {c : ℝ}, c ≤ A_max → Real.exp (c * E) ≤ Real.exp (A_max * Real.exp (θ₁ * E)) :=
    fun hc ↦ Real.exp_le_exp.mpr (mul_le_mul hc hE_le_θ1 (by positivity) (by positivity))
  have hPK3 : (P : ℝ) ^ n_cW * (K_3 : ℝ) ≤ Real.exp (A_max * Real.exp (θ₁ * E)) := by
    have hP_pow : (P : ℝ) ^ n_cW ≤ Real.exp (C_W0 * (c_P1 + d_W + 1) * E) := by
      have hP_exp : (P : ℝ) ≤ Real.exp ((c_P1 + d_W + 1) * t) :=
        ((hP.trans_eq (by rw [hε_inv])).trans (mul_le_mul_of_nonneg_right hMP_le
          (Real.exp_pos t).le)).trans_eq (by rw [← Real.exp_add]; ring_nf)
      refine (exp_pow_E_le' (Nat.cast_nonneg _) hP_exp).trans (Real.exp_le_exp.mpr ?_)
      rw [show (n_cW : ℝ) * (c_P1 + d_W + 1) * t = ((n_cW : ℝ) * t) * (c_P1 + d_W + 1) by ring]
      exact (mul_le_mul_of_nonneg_right hncW_t_E (by positivity)).trans_eq (by ring)
    have hlog_n : Real.log n_cW ≤ n_cW :=
      by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n_cW)]
    have hK3_1 : (K_3 : ℝ) ≤ C_K3 * (C_W0 ^ 3 + C_W0 ^ 2) * E ^ 3 :=
      hK3.trans ((mul_le_mul_of_nonneg_left (add_le_add
        ((by nlinarith only [hlog_n, sq_nonneg (n_cW : ℝ)] :
          (n_cW : ℝ) ^ 2 * Real.log n_cW ≤ (n_cW : ℝ) ^ 3).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hncW_E 3))
        ((mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hncW_E 2) ht_le_E
          (by positivity) (by positivity)).trans_eq
          (by ring : (C_W0 * E) ^ 2 * E = C_W0 ^ 2 * E ^ 3))) hCK3.le).trans_eq
        (by ring : C_K3 * ((C_W0 * E) ^ 3 + C_W0 ^ 2 * E ^ 3) =
          C_K3 * (C_W0 ^ 3 + C_W0 ^ 2) * E ^ 3))
    exact ((mul_le_mul hP_pow (hK3_1.trans (prod_E_pow_le_exp' (k := 3) (by positivity) h1_E))
      (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.exp_add]; dsimp [c_PK3]; ring_nf)).trans
      (hAmax_le (le_trans (le_max_left _ _) (le_max_right 1 _)))
  have hNK1 : (N : ℝ) ^ d_V * (K_1 : ℝ) ≤ Real.exp (A_max * Real.exp (θ₁ * E)) := by
    have f1 : M_N ≤ Real.exp (M_N * E) := by
      simpa using prod_E_pow_le_exp' (k := 0) (le_trans zero_le_one hMN1) h1_E
    have hN_pow : (N : ℝ) ^ d_V ≤ Real.exp ((d_V : ℝ) * (M_N0 + c_MP + C_W0 + 1) * E) :=
      exp_pow_E_le' (c := M_N0 + c_MP + C_W0 + 1) (n := d_V) (Nat.cast_nonneg _)
        ((hN.trans (mul_le_mul (mul_le_mul f1 h2MP_le (by positivity) (by positivity))
          hrpow_eps (by positivity) (by positivity))).trans_eq
          (by simp only [← Real.exp_add]; rw [hMN_eq]; dsimp [M_N0]; ring_nf))
    have hlog_d : Real.log d_V ≤ d_V := by
      rcases Nat.eq_zero_or_pos d_V with rfl | hdV
      · simp
      · linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hdV)]
    have hK1_le : (K_1 : ℝ) ≤ Real.exp ((C_K1 * ((d_V : ℝ) ^ 3 + (d_V : ℝ) ^ 2 * (C_W0 + 1) +
        (d_V : ℝ) ^ 2 * c_MP) + 1) * E) := by
      have h1a : (d_V : ℝ) ^ 2 * Real.log d_V ≤ (d_V : ℝ) ^ 3 * E :=
        (by nlinarith only [hlog_d, sq_nonneg (d_V : ℝ)] :
          (d_V : ℝ) ^ 2 * Real.log d_V ≤ (d_V : ℝ) ^ 3).trans
          (le_mul_of_one_le_right (by positivity) h1_E)
      have h1b : (d_V : ℝ) ^ 2 * ((n_cW : ℝ) + 1) * t ≤ (d_V : ℝ) ^ 2 * (C_W0 + 1) * E := by
        rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hncW1_E (sq_nonneg (d_V : ℝ))
      have h1c : (d_V : ℝ) ^ 2 * Real.log (2 * M_P ^ n_cW) ≤ (d_V : ℝ) ^ 2 * c_MP * E := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog_2MP (sq_nonneg (d_V : ℝ))
      have hK1_poly : (K_1 : ℝ) ≤
          C_K1 * ((d_V : ℝ) ^ 3 + (d_V : ℝ) ^ 2 * (C_W0 + 1) + (d_V : ℝ) ^ 2 * c_MP) * E ^ 1 :=
        (hK1.trans (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add h1a h1b) h1c) hCK1.le)).trans_eq (by rw [pow_one]; ring)
      exact (hK1_poly.trans (prod_E_pow_le_exp' (k := 1) (by positivity) h1_E)).trans_eq
        (by push_cast; ring_nf)
    exact ((mul_le_mul hN_pow hK1_le (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.exp_add]; dsimp [c_NK1]; ring_nf)).trans
      (hAmax_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right 1 _))))
  have hHK2 : (H : ℝ) ^ n_cU * (K_2 : ℝ) ≤ Real.exp (A_max * Real.exp (θ₁ * E)) := by
    have h2MP1 : 1 ≤ 2 * M_P ^ n_cW := by linarith [one_le_pow₀ (n := n_cW) hMP1]
    have hH_exp : (H : ℝ) ≤ Real.exp (c_H * E) := by
      have f1a : 2 * C' * M_N ^ d_V * (2 * M_P ^ n_cW) ^ (d_V + 1) + 1 ≤
          (2 * C' * M_N ^ d_V + 1) * (2 * M_P ^ n_cW) ^ (d_V + 1) := by
        have h2mp := one_le_pow₀ (n := d_V + 1) h2MP1
        nlinarith only [h2mp, (show 0 ≤ 2 * C' * M_N ^ d_V by positivity)]
      have f1b : 2 * C' * M_N ^ d_V + 1 ≤ Real.exp ((2 * C' * M_N ^ d_V + 1) * E) := by
        simpa using prod_E_pow_le_exp' (k := 0) (show 0 ≤ 2 * C' * M_N ^ d_V + 1 by positivity) h1_E
      have f1c : (2 * M_P ^ n_cW) ^ (d_V + 1) ≤ Real.exp (((d_V : ℝ) + 1) * c_MP * E) :=
        (exp_pow_E_le' (by positivity) h2MP_le).trans_eq (by push_cast; ring_nf)
      have f2 : Real.sqrt n_cU ≤ Real.exp ((C_U0 + θ_U) * E) := by
        have hsq : Real.sqrt n_cU ≤ n_cU :=
          by nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n_cU), hncU_1, Real.sqrt_nonneg n_cU]
        exact ((hsq.trans hncU_le).trans mul_exp_le_exp').trans
          (Real.exp_le_exp.mpr (by nlinarith only [h1_E, (show 0 ≤ C_U0 by positivity)]))
      have f3 : ε ^ (-((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1)) ≤
          Real.exp (((d_V : ℝ) + 1) * (C_W0 + 1) * E) := by
        rw [show -((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) =
          (-(n_cW : ℝ) - 1) * ((d_V : ℝ) + 1) by ring, Real.rpow_mul hε.le]
        exact (Real.rpow_le_rpow (by positivity) hrpow_eps
          (by positivity : (0 : ℝ) ≤ d_V + 1)).trans_eq
          (by rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring)
      exact (hH.trans (mul_le_mul (mul_le_mul (f1a.trans (mul_le_mul f1b f1c (by positivity)
        (by positivity))) f2 (by positivity) (by positivity)) f3 (by positivity)
        (by positivity))).trans_eq
        (by simp only [← Real.exp_add]; rw [hMN_eq]; dsimp [c_H, M_N0]; ring_nf)
    have hE_mul : E * Real.exp (θ_U * E) ≤ Real.exp (θ₁ * E) := by
      have hθu : θ_U + 1 ≤ θ₁ := by
        have := le_max_left θ_U (1 : ℝ); have := le_max_right θ_U (1 : ℝ)
        have := le_max_right (3 : ℝ) (3 * θ_U1); dsimp only [θ₁, θ_U1] at *; linarith
      exact ((mul_le_mul_of_nonneg_right (show E ≤ Real.exp E by linarith [Real.add_one_le_exp E])
        (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; ring_nf)).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθu (by positivity)))
    have hH_pow : (H : ℝ) ^ n_cU ≤ Real.exp ((C_U0 * c_H) * Real.exp (θ₁ * E)) :=
      (exp_pow_E_le' (Nat.cast_nonneg _) hH_exp).trans (Real.exp_le_exp.mpr (by
        have h1 : (n_cU : ℝ) * c_H * E ≤ C_U0 * c_H * (E * Real.exp (θ_U * E)) := by
          have := mul_le_mul_of_nonneg_right hncU_le (mul_nonneg (show 0 ≤ c_H by positivity)
            (by positivity : 0 ≤ E)); nlinarith only [this]
        exact h1.trans (mul_le_mul_of_nonneg_left hE_mul (by positivity))))
    have hE_θU1 : E ≤ Real.exp (θ_U1 * E) :=
      (show E ≤ Real.exp E by linarith [Real.add_one_le_exp E]).trans
        (Real.exp_le_exp.mpr (le_mul_of_one_le_left (by positivity) (le_max_right θ_U 1)))
    have hU_θU1 : (n_cU : ℝ) ≤ C_U0 * Real.exp (θ_U1 * E) :=
      hncU_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (le_max_left θ_U 1) (by positivity))) (by positivity))
    have hK2_le : (K_2 : ℝ) ≤ Real.exp ((3 * θ_U1 + A_K2) * Real.exp (θ₁ * E)) := by
      have hlog_U : Real.log n_cU ≤ n_cU :=
        by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n_cU)]
      have hlog_MN : Real.log (2 * M_N ^ d_V) ≤ 2 * M_N ^ d_V :=
        by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * M_N ^ d_V)]
      have hsum_in : Real.log n_cU + ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) * t +
          Real.log (2 * M_N ^ d_V) + ((d_V : ℝ) + 1) * Real.log (2 * M_P ^ n_cW) ≤
          A_in * Real.exp (θ_U1 * E) := by
        have p1 := hlog_U.trans hU_θU1
        have p2 : ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) * t ≤
            ((d_V : ℝ) + 1) * (C_W0 + 1) * Real.exp (θ_U1 * E) := by
          rw [mul_assoc ((d_V : ℝ) + 1), mul_assoc ((d_V : ℝ) + 1)]
          exact mul_le_mul_of_nonneg_left (hncW1_E.trans (mul_le_mul_of_nonneg_left hE_θU1
            (by positivity))) (by positivity)
        have p3 : Real.log (2 * M_N ^ d_V) ≤ 2 * M_N ^ d_V * Real.exp (θ_U1 * E) :=
          hlog_MN.trans (le_mul_of_one_le_right (by positivity)
            (Real.one_le_exp (by positivity : 0 ≤ θ_U1 * E)))
        have p4 := mul_le_mul_of_nonneg_left (hlog_2MP.trans (mul_le_mul_of_nonneg_left hE_θU1
          (by positivity))) (show 0 ≤ (d_V : ℝ) + 1 by positivity)
        rw [hMN_eq] at p3 ⊢; dsimp [A_in, M_N0]; linarith only [p1, p2, p3, p4]
      have hU2 : (n_cU : ℝ) ^ 2 ≤ C_U0 ^ 2 * Real.exp (2 * θ_U1 * E) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hU_θU1 2).trans_eq
          (by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf)
      have hlog0 : 0 ≤ Real.log n_cU + ((d_V : ℝ) + 1) * ((n_cW : ℝ) + 1) * t +
          Real.log (2 * M_N ^ d_V) + ((d_V : ℝ) + 1) * Real.log (2 * M_P ^ n_cW) := by
        have l1 := Real.log_nonneg hncU_1
        have hMN_ge1 : (1 : ℝ) ≤ 2 * M_N ^ d_V := by linarith [one_le_pow₀ (n := d_V) hMN1]
        have hMP_ge1 : (1 : ℝ) ≤ 2 * M_P ^ n_cW := by linarith [one_le_pow₀ (n := n_cW) hMP1]
        have l2 := Real.log_nonneg hMN_ge1
        have l3 := Real.log_nonneg hMP_ge1
        positivity
      have hK2_prod : (K_2 : ℝ) ≤ A_K2 * Real.exp (3 * θ_U1 * E) :=
        ((hK2.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul hU2 hsum_in hlog0 (by positivity)) hCK2.le)).trans_eq
          (by rw [show C_K2 * (C_U0 ^ 2 * Real.exp (2 * θ_U1 * E) * (A_in * Real.exp (θ_U1 * E))) =
            A_K2 * (Real.exp (2 * θ_U1 * E) * Real.exp (θ_U1 * E)) by dsimp [A_K2]; ring,
            ← Real.exp_add]; ring_nf)
      exact (hK2_prod.trans mul_exp_le_exp').trans (Real.exp_le_exp.mpr (by
        have h3E : 3 * θ_U1 * E ≤ 3 * θ_U1 * Real.exp (θ₁ * E) :=
          mul_le_mul_of_nonneg_left hE_le_θ1 (by positivity)
        have h1_exp : 1 ≤ Real.exp (θ₁ * E) := Real.one_le_exp (by positivity)
        nlinarith only [h3E, h1_exp, (show 0 ≤ A_K2 by positivity)]))
    have hcHK2 : c_HK2 ≤ A_max :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right 1 _))
    exact ((mul_le_mul hH_pow hK2_le (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.exp_add]; dsimp [c_HK2]; ring_nf)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcHK2 (Real.exp_pos _).le))
  have hsum : (P : ℝ) ^ n_cW * (K_3 : ℝ) + (N : ℝ) ^ d_V * (K_1 : ℝ) + (H : ℝ) ^ n_cU * (K_2 : ℝ) ≤
      3 * Real.exp (A_max * Real.exp (θ₁ * E)) := by linarith only [hPK3, hNK1, hHK2]
  exact hsum.trans (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr mul_exp_le_exp')
    (by norm_num)) ((three_mul_exp_exp_le' (by positivity)).trans_eq (by dsimp [E]; ring_nf)))

/-- Total parameter-budget scaling law (`Remark 3.17`, `\label{eq:rem:totalMultiple:PK3}`):
combining Theorem 3.16 with hypercube open-ball coverings yields `B₀ > e` and an error rate
`εFn B =Θ[atTop] (log (log B) / log (log (log B))) ^ (-1 / d_W)` with parameter budget
`P^{n_{c_W}} * K_3 + N^{d_V} * K_1 + H^{n_{c_U}} * K_2 ≤ B`. -/
theorem exists_multiple_operator_param_budget_rate {d_W d_U d_V : ℕ}
    (hd_W : 1 ≤ d_W) (hd_U : 1 ≤ d_U) (hd_V : 1 ≤ d_V)
    {γ_W γ_U γ_V β_W β_U β_V L_W L_U L_V L_G L_calG r_G r_calG : ℝ}
    (hγ_W : 0 < γ_W) (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V) (hβ_W : 0 < β_W) (hβ_U : 0 < β_U)
    (hL_W : 0 < L_W) (hL_U : 0 < L_U) (hL_V : 0 < L_V)
    (hL_G : 0 < L_G) (hL_calG : 0 < L_calG) (hr_G : 1 ≤ r_G) (hr_calG : 1 ≤ r_calG)
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)} (hW : IsLipschitzBoundedSet d_W γ_W L_W β_W W)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_W) → ℝ) → (EuclideanSpace ℝ (Fin d_U) → ℝ) →
      (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hG_range : ∀ α ∈ BoundedCubeBall d_W γ_W β_W,
      (∀ u ∈ BoundedCubeBall d_U γ_U β_U, G α u ∈ V) ∧
      ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V (G α u₁) (G α u₂) ≤ L_calG * lpCubeDist d_U γ_U r_calG u₁ u₂)
    (hG_lip : ∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W, ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W,
      ∀ u ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V (G α₁ u) (G α₂ u) ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂) :
    ∃ B₀ : ℝ, Real.exp 1 < B₀ ∧ ∃ εFn : ℝ → ℝ,
      (εFn =Θ[atTop] fun B ↦
        (Real.log (Real.log B) / Real.log (Real.log (Real.log B))) ^ (-1 / (d_W : ℝ))) ∧
      ∀ {B : ℝ}, B₀ ≤ B → 0 < εFn B ∧ εFn B ≤ 1 / 2 ∧
        ∃ (n_cW n_cU P N H L_1 K_1 L_2 K_2 L_3 K_3 : ℕ) (κ_1 κ_2 κ_3 : ℝ)
          (y : Fin n_cW → EuclideanSpace ℝ (Fin d_W)) (c : Fin n_cU → EuclideanSpace ℝ (Fin d_U))
          (τ : Fin (N ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
          (b : Fin (H ^ n_cU) → (EuclideanSpace ℝ (Fin n_cU) → ℝ))
          (u_k : Fin (H ^ n_cU) → (EuclideanSpace ℝ (Fin d_U) → ℝ))
          (l : Fin (P ^ n_cW) → (EuclideanSpace ℝ (Fin n_cW) → ℝ))
          (α_p : Fin (P ^ n_cW) → (EuclideanSpace ℝ (Fin d_W) → ℝ)),
          InReluClass (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ ∧
          InReluClass (hypercube n_cU β_U) L_2 (2 * n_cU) K_2 κ_2 1 b ∧
          InReluClass (hypercube n_cW β_W) L_3 (2 * n_cW) K_3 κ_3 1 l ∧
          (∀ m, y m ∈ hypercube d_W γ_W) ∧ (∀ m, c m ∈ hypercube d_U γ_U) ∧
          (∀ p, α_p p ∈ BoundedCubeBall d_W γ_W β_W) ∧
          (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U β_U) ∧
          ((P : ℝ) ^ n_cW * (K_3 : ℝ) + (N : ℝ) ^ d_V * (K_1 : ℝ) +
            (H : ℝ) ^ n_cU * (K_2 : ℝ) ≤ B) ∧
          (∀ α ∈ W, ∀ u ∈ U, supCubeDist d_V γ_V (G α u)
              (fun x ↦ ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
                G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                  l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x) ≤ εFn B ∧
            ∀ x ∈ hypercube d_V γ_V,
              |G α u x - ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
                G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                  l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x| ≤ εFn B) ∧
          sSup (Set.range fun q : W × U × hypercube d_V γ_V ↦
            |G q.1.1 q.2.1.1 q.2.2.1 - ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU),
              ∑ ℓ : Fin (N ^ d_V), G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters c q.2.1.1) *
                τ ℓ q.2.2.1|) ≤ εFn B := by
  obtain ⟨C_V, C_δ, C', C_ζ, C'', _, C_K1, _, _, C_K2, _, _, C_K3, _,
    hCV, hCδ, hC', hCζ, hC'', _, hCK1, _, _, hCK2, _, _, hCK3, _, hMNO⟩ :=
    exists_multiple_operator_scaling_approx hd_V hγ_W hγ_U hγ_V hβ_W hβ_U
      hL_W hL_U hL_V hL_G hL_calG hr_G hr_calG hW hU hV hG_range hG_lip
  obtain ⟨θ₁, C_const, hθ₁, _, hbudget⟩ :=
    mno_budget_exp_core hγ_W hγ_U hCV hCδ hC' hCζ hC'' hCK1 hCK2 hCK3
  have hdW_pos : (0 : ℝ) < (d_W : ℝ) := by exact_mod_cast hd_W
  let θ := θ₁ + 1
  let εFn : ℝ → ℝ := fun B ↦
    Real.exp (-(1 / (d_W : ℝ)) * Real.lambertW (((d_W : ℝ) / θ) * Real.log (Real.log B)))
  have hθ_rate : εFn =Θ[atTop] fun B ↦
      (Real.log (Real.log B) / Real.log (Real.log (Real.log B))) ^ (-1 / (d_W : ℝ)) :=
    (tendsto_lambertW_budget_eps' hdW_pos (by dsimp [θ]; linarith)).2.comp_tendsto
      Real.tendsto_log_atTop
  obtain ⟨u₀, hu₀_gt1, hu₀⟩ := eventually_lambertW_budget_threshold' hdW_pos hθ₁ C_const 0
  refine ⟨max (Real.exp 2) (Real.exp u₀),
    lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 2)) (le_max_left _ _),
    εFn, hθ_rate, fun {B} hB ↦ ?_⟩
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 2) (le_trans (le_max_left _ _) hB)
  have hu_ge : u₀ ≤ Real.log B :=
    (Real.le_log_iff_exp_le hB_pos).mpr (le_trans (le_max_right _ _) hB)
  obtain ⟨hε_pos, hε_half, ht1, hthresh⟩ := hu₀ hu_ge
  set ε := εFn B; set ζ := C_ζ * ε
  have hcovW := exists_ball_cover_hypercube hd_W hγ_W (by positivity : 0 < ζ)
  let M_W := Nat.floor (2 * γ_W * Real.sqrt d_W / ζ) + 1; let n_cW := M_W ^ d_W
  let y : Fin n_cW → EuclideanSpace ℝ (Fin d_W) := fun m ↦ uniformGridPoint d_W γ_W M_W m
  let P := max 2 ⌈2 * C'' * Real.sqrt n_cW / ε⌉₊
  let M_P := 2 * C'' * Real.sqrt n_cW + 1; let M_N := 2 * C_V * Real.sqrt d_V + 1
  let N := max 2 ⌈4 * C_V * Real.sqrt d_V * (P : ℝ) ^ n_cW / ε⌉₊
  let δ := C_δ * ε ^ ((d_V + 1) * (n_cW + 1)) / (M_N ^ d_V * (2 * M_P ^ n_cW) ^ (d_V + 1))
  have hcovU := exists_ball_cover_hypercube hd_U hγ_U (by positivity : 0 < δ)
  let M_U := Nat.floor (2 * γ_U * Real.sqrt d_U / δ) + 1; let n_cU := M_U ^ d_U
  let c : Fin n_cU → EuclideanSpace ℝ (Fin d_U) := fun m ↦ uniformGridPoint d_U γ_U M_U m
  let H := max 2 ⌈4 * C' * Real.sqrt n_cU * (P : ℝ) ^ n_cW * (N : ℝ) ^ d_V / ε⌉₊
  obtain ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, L_3, K_3, κ_3, l, α_p,
    hP, _, hK3, _, hl_class, _, _, hαp, hN, _, hK1, _, hτ_class, _, _, hH, _, hK2, _, hb_class,
    _, _, huk, happr, hsup⟩ := hMNO hε_pos hε_half y hcovW.1 hcovW.2.1 c hcovU.1 hcovU.2.1
  have hB_exp : Real.exp (Real.exp (θ₁ * Real.log (ε⁻¹) *
      Real.exp ((d_W : ℝ) * Real.log (ε⁻¹)) + C_const)) ≤ B := by
    have hlog_t0 : 0 ≤ Real.log (Real.log (ε⁻¹)) := Real.log_nonneg ht1
    have hlogB_gt1 : 1 < Real.log B := lt_of_lt_of_le hu₀_gt1 hu_ge
    have h1 : θ₁ * Real.log (ε⁻¹) * Real.exp ((d_W : ℝ) * Real.log (ε⁻¹)) + C_const ≤
        Real.log (Real.log B) := by
      have h0 : 0 * Real.log (ε⁻¹) = 0 := zero_mul _; linarith [hthresh]
    calc Real.exp (Real.exp (θ₁ * Real.log (ε⁻¹) *
          Real.exp ((d_W : ℝ) * Real.log (ε⁻¹)) + C_const))
        ≤ Real.exp (Real.exp (Real.log (Real.log B))) :=
          Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h1)
      _ = B := by rw [Real.exp_log (zero_lt_one.trans hlogB_gt1), Real.exp_log hB_pos]
  exact ⟨hε_pos, hε_half, n_cW, n_cU, P, N, H, L_1, K_1, L_2, K_2, L_3, K_3, κ_1, κ_2, κ_3,
    y, c, τ, b, u_k, l, α_p, hτ_class, hb_class, hl_class, hcovW.1, hcovU.1, hαp, huk,
    (hbudget hε_pos hε_half ht1 (Nat.one_le_pow d_W _ (Nat.succ_pos _))
      (Nat.one_le_pow d_U _ (Nat.succ_pos _)) rfl rfl rfl
      (by dsimp only [n_cW, M_W, ζ]; exact hcovW.2.2) (by dsimp only [n_cU, M_U]; exact hcovU.2.2)
      hP hN hH hK1 hK2 hK3).trans hB_exp, happr, hsup⟩

end Papers.arxiv_2510_25379
