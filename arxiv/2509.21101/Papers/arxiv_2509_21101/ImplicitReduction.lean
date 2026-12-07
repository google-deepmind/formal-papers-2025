module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritwik Prabin Kalita, Anshul Prajapati,
   Punit Sharma, "On structured condition number of rational matrix functions",
   arXiv:2509.21101, https://arxiv.org/abs/2509.21101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21101.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Implicit Perturbed-Eigenvalue Reduction (Equations (2.5)–(2.7))

This module proves the first-order implicit-function reduction between the Definition 2.2
perturbed-eigenvalue limit (`scond`, Equation `(2.5)`) and the normalized variational formula
(`scondVar`, Equation `(2.7)`) for every real cone $\mathbb{S}$ of perturbations at a simple
eigenvalue $\lambda$ with normalized eigentriplet $(\lambda, x, y)$, together with Theorem 2.3
(`ucond_eq`).
-/

public section

namespace Papers.arxiv_2509_21101

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace NNReal
open Complex

section ImplicitReduction

variable {d m n : ℕ}

private theorem abs_entry_le_l2OpNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖M i j‖ ≤ ‖M‖ := by
  let ei : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Pi.single i 1)
  let ej : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Pi.single j 1)
  have hunit (k : Fin n) :
      ‖(WithLp.toLp 2 (Pi.single k (1 : ℂ)) : EuclideanSpace ℂ (Fin n))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ r : Fin n,
        ‖(WithLp.toLp 2 (Pi.single k (1 : ℂ)) : EuclideanSpace ℂ (Fin n)) r‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk; simp [hrk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum, Real.sqrt_one]
  have hei : ‖ei‖ = 1 := hunit i
  have hej : ‖ej‖ = 1 := hunit j
  have hinner : ⟪ei, M.toEuclideanLin ej⟫_ℂ = M i j := by
    simp [ei, ej, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
      dotProduct, Pi.single_apply]
  rw [← hinner]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) ei (M.toEuclideanLin ej)
  have hop : ‖M.toEuclideanLin ej‖ ≤ ‖M‖ * ‖ej‖ := Matrix.l2_opNorm_mulVec M ej
  rw [hei, one_mul] at hcs
  rw [hej, mul_one] at hop
  exact hcs.trans hop

private theorem prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {C : ℝ}
    (hC : 1 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) (hg : ∀ i ∈ s, ‖g i‖ ≤ C) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ (∑ i ∈ s, ‖f i - g i‖) * C ^ s.card := by
  classical
  have hcomb : ∀ s : Finset ι, (∀ i ∈ s, ‖f i‖ ≤ C) → (∀ i ∈ s, ‖g i‖ ≤ C) →
      ‖∏ i ∈ s, f i‖ ≤ C ^ s.card ∧
      ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ (∑ i ∈ s, ‖f i - g i‖) * C ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | insert a s ha ih =>
      intro hf' hg'
      obtain ⟨hP, hsub⟩ := ih (fun i hi ↦ hf' i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg' i (Finset.mem_insert_of_mem hi))
      have hC0 : 0 ≤ C := by linarith
      have hfa : ‖f a‖ ≤ C := hf' a (Finset.mem_insert_self a s)
      have hga : ‖g a‖ ≤ C := hg' a (Finset.mem_insert_self a s)
      have hCpow : C ^ s.card ≤ C ^ (s.card + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hC0 _) hC
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
        Finset.card_insert_of_notMem ha]
      refine ⟨?_, ?_⟩
      · rw [norm_mul, pow_succ']
        exact mul_le_mul hfa hP (norm_nonneg _) hC0
      · calc ‖f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i‖
            = ‖(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖ := by ring_nf
          _ ≤ ‖f a - g a‖ * ‖∏ i ∈ s, f i‖ + ‖g a‖ * ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ := by
              rw [← norm_mul (f a - g a), ← norm_mul (g a)]
              exact norm_add_le _ _
          _ ≤ ‖f a - g a‖ * C ^ s.card + C * ((∑ i ∈ s, ‖f i - g i‖) * C ^ s.card) :=
              add_le_add (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
                (mul_le_mul hga hsub (norm_nonneg _) hC0)
          _ ≤ ‖f a - g a‖ * C ^ (s.card + 1) + (∑ i ∈ s, ‖f i - g i‖) * C ^ (s.card + 1) := by
              refine add_le_add (mul_le_mul_of_nonneg_left hCpow (norm_nonneg _)) ?_
              rw [pow_succ]
              nlinarith [Finset.sum_nonneg (fun i (_ : i ∈ s) ↦ norm_nonneg (f i - g i)),
                pow_nonneg hC0 s.card]
          _ = (‖f a - g a‖ + ∑ i ∈ s, ‖f i - g i‖) * C ^ (s.card + 1) := by ring
  exact (hcomb s hf hg).2

private theorem det_sub_det_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ 1) :
    ‖(A + B).det - A.det‖ ≤ (n.factorial : ℝ) * (n : ℝ) * (R + 1) ^ n * ‖B‖ := by
  have h1 : (1 : ℝ) ≤ R + 1 := by linarith
  have hAB : ‖A + B‖ ≤ R + 1 := (norm_add_le A B).trans (add_le_add hA hB)
  have hA1 : ‖A‖ ≤ R + 1 := by linarith
  have hdet : (A + B).det - A.det =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
        (∏ i : Fin n, (A + B) (σ i) i - ∏ i : Fin n, A (σ i) i) := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [hdet]
  calc ‖∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
          (∏ i : Fin n, (A + B) (σ i) i - ∏ i : Fin n, A (σ i) i)‖
      ≤ ∑ σ : Equiv.Perm (Fin n), ‖(Equiv.Perm.sign σ : ℂ) *
          (∏ i : Fin n, (A + B) (σ i) i - ∏ i : Fin n, A (σ i) i)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ((n : ℝ) * ‖B‖) * (R + 1) ^ n := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
          cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
          | inl h => simp [h]
          | inr h => simp [h]
        rw [norm_mul, hsign, one_mul]
        have hprod := prod_sub_prod_le Finset.univ
          (fun i ↦ (A + B) (σ i) i) (fun i ↦ A (σ i) i) h1
          (fun i _ ↦ (abs_entry_le_l2OpNorm (A + B) (σ i) i).trans hAB)
          (fun i _ ↦ (abs_entry_le_l2OpNorm A (σ i) i).trans hA1)
        simp only [Finset.card_univ, Fintype.card_fin] at hprod
        have hsumB : ∑ i : Fin n, ‖(A + B) (σ i) i - A (σ i) i‖ ≤ (n : ℝ) * ‖B‖ := by
          calc ∑ i : Fin n, ‖(A + B) (σ i) i - A (σ i) i‖
              = ∑ i : Fin n, ‖B (σ i) i‖ := Finset.sum_congr rfl fun i _ ↦ by simp
            _ ≤ ∑ _i : Fin n, ‖B‖ := Finset.sum_le_sum fun i _ ↦ abs_entry_le_l2OpNorm B (σ i) i
            _ = (n : ℝ) * ‖B‖ := by simp
        exact hprod.trans (mul_le_mul_of_nonneg_right hsumB (pow_nonneg (by linarith) n))
    _ = (n.factorial : ℝ) * (n : ℝ) * (R + 1) ^ n * ‖B‖ := by
        simp [Fintype.card_perm, Fintype.card_fin]; ring

private theorem hasDerivAt_eval_matrix (G : RationalMatrixFunction d m n) {z : ℂ}
    (hz : ¬ G.IsPole z) : HasDerivAt G.eval (G.derivEval z) z := by
  have hden : ∀ j : Fin m, Polynomial.eval z (G.denPoly j) ≠ 0 := fun j h ↦ hz ⟨j, h⟩
  have hpoly : HasDerivAt (fun w ↦ MatrixPolynomial.eval G.polyCoeff w)
      (∑ k : Fin d, ((k.1 + 1 : ℂ) * z ^ k.1) • G.polyCoeff k.succ) z := by
    have hfun : (fun w ↦ MatrixPolynomial.eval G.polyCoeff w) =
        fun w ↦ G.polyCoeff 0 + ∑ k : Fin d, w ^ k.succ.1 • G.polyCoeff k.succ := by
      ext w r c
      simp only [MatrixPolynomial.eval_def, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_succ]; simp
    rw [hfun]
    have h0 : HasDerivAt (fun _ : ℂ ↦ G.polyCoeff 0) 0 z := hasDerivAt_const z _
    have hrest : HasDerivAt
        (fun w : ℂ ↦ ∑ k : Fin d, w ^ k.succ.1 • G.polyCoeff k.succ)
        (∑ k : Fin d, ((k.1 + 1 : ℂ) * z ^ k.1) • G.polyCoeff k.succ) z := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hp : HasDerivAt (fun w : ℂ ↦ w ^ (k.1 + 1))
          (((k.1 + 1 : ℕ) : ℂ) * z ^ k.1) z := by simpa using hasDerivAt_pow (k.1 + 1) z
      simpa [Nat.cast_add, Nat.cast_one] using hp.smul_const (G.polyCoeff k.succ)
    simpa [Pi.add_def] using h0.add hrest
  have hrat : HasDerivAt (fun w ↦ ∑ j : Fin m, G.weight j w • G.ratCoeff j)
      (∑ j : Fin m, G.weightDeriv j z • G.ratCoeff j) z :=
    HasDerivAt.fun_sum fun j _ ↦ (G.hasDerivAt_weight j (hden j)).smul_const (G.ratCoeff j)
  have hev : G.eval = fun w ↦ MatrixPolynomial.eval G.polyCoeff w +
      ∑ j : Fin m, G.weight j w • G.ratCoeff j := by ext w r c; rfl
  rw [hev]
  exact hpoly.add hrat

private noncomputable def weightSecondDeriv (G : RationalMatrixFunction d m n)
    (j : Fin m) (z : ℂ) : ℂ :=
  let p := Polynomial.derivative (G.numPoly j) * G.denPoly j -
    G.numPoly j * Polynomial.derivative (G.denPoly j)
  let q := G.denPoly j ^ 2
  (Polynomial.eval z (Polynomial.derivative p) * Polynomial.eval z q -
    Polynomial.eval z p * Polynomial.eval z (Polynomial.derivative q)) / (Polynomial.eval z q) ^ 2

private theorem hasDerivAt_weightDeriv (G : RationalMatrixFunction d m n) (j : Fin m) {z : ℂ}
    (hz : Polynomial.eval z (G.denPoly j) ≠ 0) :
    HasDerivAt (G.weightDeriv j) (weightSecondDeriv G j z) z := by
  let p := Polynomial.derivative (G.numPoly j) * G.denPoly j -
    G.numPoly j * Polynomial.derivative (G.denPoly j)
  let q := G.denPoly j ^ 2
  have hfun : G.weightDeriv j = fun w ↦ Polynomial.eval w p / Polynomial.eval w q := by
    ext w; simp [RationalMatrixFunction.weightDeriv_def, p, q]
  rw [hfun]
  have hq0 : Polynomial.eval z q ≠ 0 := by simp [q, hz]
  exact (p.hasDerivAt z).div (q.hasDerivAt z) hq0

private theorem continuousAt_poly (p : Polynomial ℂ) (z : ℂ) :
    ContinuousAt (fun w ↦ Polynomial.eval w p) z :=
  (p.hasDerivAt z).continuousAt

private theorem continuousAt_weightSecondDeriv (G : RationalMatrixFunction d m n) (j : Fin m)
    {z : ℂ} (hz : Polynomial.eval z (G.denPoly j) ≠ 0) :
    ContinuousAt (weightSecondDeriv G j) z := by
  let p := Polynomial.derivative (G.numPoly j) * G.denPoly j -
    G.numPoly j * Polynomial.derivative (G.denPoly j)
  let q := G.denPoly j ^ 2
  have hq0 : Polynomial.eval z q ≠ 0 := by simp [q, hz]
  have hnum : ContinuousAt (fun w ↦
      Polynomial.eval w (Polynomial.derivative p) * Polynomial.eval w q -
      Polynomial.eval w p * Polynomial.eval w (Polynomial.derivative q)) z :=
    ((continuousAt_poly (Polynomial.derivative p) z).mul (continuousAt_poly q z)).sub
      ((continuousAt_poly p z).mul (continuousAt_poly (Polynomial.derivative q) z))
  exact hnum.div ((continuousAt_poly q z).pow 2) (pow_ne_zero 2 hq0)

private noncomputable def secondDerivEval (G : RationalMatrixFunction d m n) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (∑ k : Fin d, ((k.1 + 1 : ℂ) * (k.1 : ℂ) * z ^ (k.1 - 1)) • G.polyCoeff k.succ) +
    ∑ j : Fin m, weightSecondDeriv G j z • G.ratCoeff j

private theorem hasDerivAt_derivEval_matrix (G : RationalMatrixFunction d m n) {z : ℂ}
    (hz : ¬ G.IsPole z) : HasDerivAt G.derivEval (secondDerivEval G z) z := by
  have hden : ∀ j : Fin m, Polynomial.eval z (G.denPoly j) ≠ 0 := fun j h ↦ hz ⟨j, h⟩
  have hpoly : HasDerivAt
      (fun w ↦ ∑ k : Fin d, ((k.1 + 1 : ℂ) * w ^ k.1) • G.polyCoeff k.succ)
      (∑ k : Fin d, ((k.1 + 1 : ℂ) * (k.1 : ℂ) * z ^ (k.1 - 1)) • G.polyCoeff k.succ) z := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hp : HasDerivAt (fun w : ℂ ↦ (k.1 + 1 : ℂ) * w ^ k.1)
        ((k.1 + 1 : ℂ) * ((k.1 : ℂ) * z ^ (k.1 - 1))) z :=
      (hasDerivAt_pow k.1 z).const_mul _
    simpa [mul_assoc] using hp.smul_const (G.polyCoeff k.succ)
  have hrat : HasDerivAt (fun w ↦ ∑ j : Fin m, G.weightDeriv j w • G.ratCoeff j)
      (∑ j : Fin m, weightSecondDeriv G j z • G.ratCoeff j) z :=
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_weightDeriv G j (hden j)).smul_const (G.ratCoeff j)
  have hfun : G.derivEval = fun w ↦
      (∑ k : Fin d, ((k.1 + 1 : ℂ) * w ^ k.1) • G.polyCoeff k.succ) +
        ∑ j : Fin m, G.weightDeriv j w • G.ratCoeff j := by ext w r c; rfl
  rw [hfun]
  exact hpoly.add hrat

private theorem continuousAt_sum' {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    (f : ι → ℂ → E) {z : ℂ} (hf : ∀ i ∈ s, ContinuousAt (f i) z) :
    ContinuousAt (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    have hf' : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w := by
      ext w; exact Finset.sum_insert ha
    rw [hf']
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousAt_secondDerivEval (G : RationalMatrixFunction d m n) {z : ℂ}
    (hz : ¬ G.IsPole z) : ContinuousAt (secondDerivEval G) z := by
  have hden : ∀ j : Fin m, Polynomial.eval z (G.denPoly j) ≠ 0 := fun j h ↦ hz ⟨j, h⟩
  have hpoly : ContinuousAt
      (fun w ↦ ∑ k : Fin d, ((k.1 + 1 : ℂ) * (k.1 : ℂ) * w ^ (k.1 - 1)) • G.polyCoeff k.succ) z :=
    continuousAt_sum' Finset.univ _ fun k _ ↦
      ((continuous_const.mul (continuous_pow (k.1 - 1))).smul continuous_const).continuousAt
  have hrat : ContinuousAt (fun w ↦ ∑ j : Fin m, weightSecondDeriv G j w • G.ratCoeff j) z :=
    continuousAt_sum' Finset.univ _ fun j _ ↦
      (continuousAt_weightSecondDeriv G j (hden j)).smul continuousAt_const
  exact hpoly.add hrat

private theorem toEuclideanLin_add (A B : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  apply WithLp.ofLp_injective 2; ext i; simp [Matrix.toLpLin_apply]

private theorem toEuclideanLin_sub (A B : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
  apply WithLp.ofLp_injective 2; ext i; simp [Matrix.toLpLin_apply]

private theorem toEuclideanLin_smul (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by
  apply WithLp.ofLp_injective 2; ext i; simp [Matrix.toLpLin_apply]

private theorem det_lower_bound_near_simple_eigenvalue (G : RationalMatrixFunction d m n)
    {lam : ℂ} (hsimple : G.IsSimpleEigenvalue lam) :
    ∃ r : ℝ, 0 < r ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ h : ℂ, ‖h‖ ≤ r → c₁ * ‖h‖ ≤ ‖(G.eval (lam + h)).det‖ := by
  have ⟨_, hpole, hord⟩ := hsimple
  have hopen : IsOpen {z : ℂ | ¬ G.IsPole z} := by
    have heq : {z : ℂ | ¬ G.IsPole z} =
        ⋂ j : Fin m, {z : ℂ | Polynomial.eval z (G.denPoly j) ≠ 0} := by
      ext z; simp [RationalMatrixFunction.isPole_iff]
    rw [heq]
    refine isOpen_iInter_of_finite fun j ↦
      (continuous_iff_continuousAt.mpr fun z ↦ continuousAt_poly (G.denPoly j) z).isOpen_preimage
        _ isOpen_ne
  have hdiff : DifferentiableOn ℂ (fun z ↦ (G.eval z).det) {z : ℂ | ¬ G.IsPole z} := by
    intro z hz
    have hentry : ∀ r c : Fin n, DifferentiableAt ℂ (fun w ↦ G.eval w r c) z :=
      fun r c ↦ (G.hasDerivAt_eval_apply hz r c).differentiableAt
    have hdet_fun : (fun w ↦ (G.eval w).det) =
        fun w ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
          ∏ i : Fin n, G.eval w (σ i) i := by
      ext w; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    have hd : DifferentiableAt ℂ (fun w ↦ (G.eval w).det) z := by
      rw [hdet_fun]
      refine DifferentiableAt.fun_sum fun σ _ ↦ (DifferentiableAt.const_mul ?_ _)
      clear hdet_fun
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp [differentiableAt_const]
      | insert a s ha ih =>
        have hf : (fun w ↦ ∏ i ∈ insert a s, G.eval w (σ i) i) =
            fun w ↦ G.eval w (σ a) a * ∏ i ∈ s, G.eval w (σ i) i := by
          ext w; rw [Finset.prod_insert ha]
        rw [hf]
        exact (hentry (σ a) a).mul ih
    exact hd.differentiableWithinAt
  have hana : AnalyticAt ℂ (fun z ↦ (G.eval z).det) lam :=
    DifferentiableOn.analyticAt hdiff (hopen.mem_nhds hpole)
  have hdet0 : (G.eval lam).det = 0 := by
    by_contra hne
    rw [hana.analyticOrderAt_eq_zero.mpr hne] at hord
    exact absurd hord (by decide)
  have hderiv_ne : deriv (fun z ↦ (G.eval z).det) lam ≠ 0 := by
    intro hd0
    have h1le : (1 : ℕ∞) ≤ analyticOrderAt (deriv fun z ↦ (G.eval z).det) lam :=
      Order.one_le_iff_ne_zero.mpr (hana.deriv.analyticOrderAt_ne_zero.mpr hd0)
    have hge2 : (2 : ℕ∞) ≤ analyticOrderAt (fun z ↦ (G.eval z).det) lam :=
      (analyticOrderAt_deriv_ge_iff hana hdet0 (n := 1)).mp h1le
    rw [hord] at hge2
    exact absurd hge2 (by decide)
  have htend : Filter.Tendsto (fun z ↦ (z - lam)⁻¹ * (G.eval z).det)
      (nhdsWithin lam {lam}ᶜ) (nhds (deriv (fun z ↦ (G.eval z).det) lam)) := by
    have hd := (hana.differentiableAt.hasDerivAt).tendsto_slope
    refine hd.congr' (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [slope_def_module, hdet0, smul_eq_mul]
  have hc1_pos : 0 < ‖deriv (fun z ↦ (G.eval z).det) lam‖ / 2 :=
    half_pos (norm_pos_iff.mpr hderiv_ne)
  have hev := htend.norm.eventually (Ici_mem_nhds (by linarith :
    ‖deriv (fun z ↦ (G.eval z).det) lam‖ / 2 < ‖deriv (fun z ↦ (G.eval z).det) lam‖))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₀, hr₀, hr₀_spec⟩ := hev
  refine ⟨r₀ / 2, half_pos hr₀, ‖deriv (fun z ↦ (G.eval z).det) lam‖ / 2, hc1_pos, ?_⟩
  intro h hh
  by_cases hh0 : h = 0
  · subst hh0; simp [hdet0]
  · have hmem : lam + h ∈ Metric.ball lam r₀ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
    have hbd := hr₀_spec hmem (by simp [hh0])
    rw [add_sub_cancel_left, norm_mul, norm_inv, inv_mul_eq_div,
      le_div_iff₀ (norm_pos_iff.mpr hh0)] at hbd
    exact hbd

private theorem exists_orth_lower_bound (G : RationalMatrixFunction d m n)
    {lam : ℂ} {x y : EuclideanSpace ℂ (Fin n)}
    (hsimple : G.IsSimpleEigenvalue lam) (htrip : G.IsEigenTriplet lam x y) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ w : EuclideanSpace ℂ (Fin n),
      ⟪x, w⟫_ℂ = 0 → σ * ‖w‖ ≤ ‖(G.eval lam).toEuclideanLin w‖ := by
  let K : Set (EuclideanSpace ℂ (Fin n)) := {u | ‖u‖ = 1 ∧ ⟪x, u⟫_ℂ = 0}
  by_cases hK : K.Nonempty
  · have hK_compact : IsCompact K := by
      have h1 : K = Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∩ {u | ⟪x, u⟫_ℂ = 0} := by
        ext u; simp [K]
      rw [h1]
      exact (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).inter_right
        (isClosed_eq ((innerSL ℂ x).continuous) continuous_const)
    have hcont : ContinuousOn (fun u : EuclideanSpace ℂ (Fin n) ↦
        ‖(G.eval lam).toEuclideanLin u‖) K :=
      ((LinearMap.continuous_of_finiteDimensional (G.eval lam).toEuclideanLin).norm).continuousOn
    obtain ⟨u₀, hu₀, hmin⟩ := hK_compact.exists_isMinOn hK hcont
    have hu₀_ne : (G.eval lam).toEuclideanLin u₀ ≠ 0 := by
      intro h0
      obtain ⟨α, hα⟩ := G.ker_eq_span_of_isSimpleEigenvalue hsimple htrip u₀ h0
      have hxnorm : ⟪x, x⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, htrip.2.1]
      have hα0 : α = 0 := by
        have h1 := hu₀.2; rwa [hα, inner_smul_right, hxnorm, mul_one] at h1
      have h1 := hu₀.1
      rw [show u₀ = 0 from by rw [hα, hα0, zero_smul], norm_zero] at h1
      norm_num at h1
    refine ⟨‖(G.eval lam).toEuclideanLin u₀‖, norm_pos_iff.mpr hu₀_ne, fun w hw ↦ ?_⟩
    by_cases hw0 : w = 0
    · subst hw0; simp
    · let u : EuclideanSpace ℂ (Fin n) := (‖w‖⁻¹ : ℂ) • w
      have hu_mem : u ∈ K := by
        refine ⟨?_, by rw [inner_smul_right, hw, mul_zero]⟩
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      have hle := hmin hu_mem
      change ‖(G.eval lam).toEuclideanLin u₀‖ ≤ ‖(G.eval lam).toEuclideanLin u‖ at hle
      have hlin : (G.eval lam).toEuclideanLin u = (‖w‖⁻¹ : ℂ) • (G.eval lam).toEuclideanLin w := by
        simp [u]
      rw [hlin, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg w), inv_mul_eq_div,
        le_div_iff₀ (norm_pos_iff.mpr hw0)] at hle
      exact hle
  · refine ⟨1, zero_lt_one, fun w hw ↦ ?_⟩
    by_cases hw0 : w = 0
    · subst hw0; simp
    · exfalso
      apply hK
      refine ⟨(‖w‖⁻¹ : ℂ) • w, ?_, by rw [inner_smul_right, hw, mul_zero]⟩
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]

private theorem exists_local_analytic_bounds (G : RationalMatrixFunction d m n)
    {lam : ℂ} (hpole : ¬ G.IsPole lam) :
    ∃ r₁ > 0,
      (∀ z ∈ Metric.closedBall lam r₁, ¬ G.IsPole z) ∧
      ∃ R_G L_G C₂ C_G C_G' : ℝ,
        0 ≤ R_G ∧ 0 ≤ L_G ∧ 0 ≤ C₂ ∧ 0 ≤ C_G ∧ 0 ≤ C_G' ∧
        (∀ z ∈ Metric.closedBall lam r₁, ‖G.eval z‖ ≤ R_G) ∧
        (∀ z ∈ Metric.closedBall lam r₁, ‖G.derivEval z‖ ≤ L_G) ∧
        (∀ z₁ ∈ Metric.closedBall lam r₁, ∀ z₂ ∈ Metric.closedBall lam r₁,
          ‖G.eval z₁ - G.eval z₂‖ ≤ L_G * ‖z₁ - z₂‖) ∧
        (∀ z₁ ∈ Metric.closedBall lam r₁, ∀ z₂ ∈ Metric.closedBall lam r₁,
          ‖G.derivEval z₁ - G.derivEval z₂‖ ≤ C₂ * ‖z₁ - z₂‖) ∧
        (∀ (r : ℝ), 0 ≤ r → r ≤ r₁ →
          ∀ z₁ ∈ Metric.closedBall lam r, ∀ z₂ ∈ Metric.closedBall lam r,
            ‖(G.eval z₁ - z₁ • G.derivEval lam) - (G.eval z₂ - z₂ • G.derivEval lam)‖ ≤
              (C₂ * r) * ‖z₁ - z₂‖) ∧
        (∀ (ε : ℝ) (dG : PerturbationTuple d m n), 0 ≤ ε → dG.InBall ε →
          ∀ z ∈ Metric.closedBall lam r₁, ‖dG.evalAt G z‖ ≤ C_G * ε) ∧
        (∀ (ε : ℝ) (dG : PerturbationTuple d m n), 0 ≤ ε → dG.InBall ε →
          ∀ z₁ ∈ Metric.closedBall lam r₁, ∀ z₂ ∈ Metric.closedBall lam r₁,
            ‖dG.evalAt G z₁ - dG.evalAt G z₂‖ ≤ C_G' * ε * ‖z₁ - z₂‖) := by
  have hopen : IsOpen {z : ℂ | ¬ G.IsPole z} := by
    have heq : {z : ℂ | ¬ G.IsPole z} =
        ⋂ j : Fin m, {z : ℂ | Polynomial.eval z (G.denPoly j) ≠ 0} := by
      ext z; simp [RationalMatrixFunction.isPole_iff]
    rw [heq]
    refine isOpen_iInter_of_finite fun j ↦
      (continuous_iff_continuousAt.mpr fun z ↦ continuousAt_poly (G.denPoly j) z).isOpen_preimage
        _ isOpen_ne
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen lam hpole
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₀
  have hr₁_sub : ∀ z ∈ Metric.closedBall lam r₁, ¬ G.IsPole z := fun z hz ↦
    hr₀_sub (Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by dsimp [r₁]; linarith)))
  have hcomp : IsCompact (Metric.closedBall lam r₁) := isCompact_closedBall lam r₁
  have hne : (Metric.closedBall lam r₁).Nonempty := Metric.nonempty_closedBall.mpr hr₁_pos.le
  -- Bound on G.eval, G.derivEval, secondDerivEval
  have hcont_eval : ContinuousOn G.eval (Metric.closedBall lam r₁) := fun z hz ↦
    (hasDerivAt_eval_matrix G (hr₁_sub z hz)).continuousAt.continuousWithinAt
  obtain ⟨z_R, _, hz_R⟩ := hcomp.exists_isMaxOn hne hcont_eval.norm
  let R_G : ℝ := ‖G.eval z_R‖
  have hcont_deriv : ContinuousOn G.derivEval (Metric.closedBall lam r₁) := fun z hz ↦
    (hasDerivAt_derivEval_matrix G (hr₁_sub z hz)).continuousAt.continuousWithinAt
  obtain ⟨z_L, _, hz_L⟩ := hcomp.exists_isMaxOn hne hcont_deriv.norm
  let L_G : ℝ := ‖G.derivEval z_L‖
  have hcont_sec : ContinuousOn (secondDerivEval G) (Metric.closedBall lam r₁) := fun z hz ↦
    (continuousAt_secondDerivEval G (hr₁_sub z hz)).continuousWithinAt
  obtain ⟨z_C2, _, hz_C2⟩ := hcomp.exists_isMaxOn hne hcont_sec.norm
  let C₂ : ℝ := ‖secondDerivEval G z_C2‖
  let M_poly : Fin (d + 1) → ℝ := fun k ↦ (‖lam‖ + r₁) ^ k.1
  let L_poly : Fin (d + 1) → ℝ := fun k ↦ (k.1 : ℝ) * (‖lam‖ + r₁) ^ (k.1 - 1)
  have hM_rat_ex : ∀ j : Fin m, ∃ Mj : ℝ, 0 ≤ Mj ∧
      ∀ z ∈ Metric.closedBall lam r₁, ‖G.weight j z‖ ≤ Mj := fun j ↦ by
    obtain ⟨zj, _, hzj⟩ := hcomp.exists_isMaxOn hne fun z hz ↦
      (G.hasDerivAt_weight j (fun h ↦ hr₁_sub z hz ⟨j, h⟩)).continuousAt.continuousWithinAt.norm
    exact ⟨‖G.weight j zj‖, norm_nonneg _, fun z hz ↦ hzj hz⟩
  have hL_rat_ex : ∀ j : Fin m, ∃ Lj : ℝ, 0 ≤ Lj ∧
      ∀ z ∈ Metric.closedBall lam r₁, ‖G.weightDeriv j z‖ ≤ Lj := fun j ↦ by
    obtain ⟨zj, _, hzj⟩ := hcomp.exists_isMaxOn hne fun z hz ↦
      (hasDerivAt_weightDeriv G j
        (fun h ↦ hr₁_sub z hz ⟨j, h⟩)).continuousAt.continuousWithinAt.norm
    exact ⟨‖G.weightDeriv j zj‖, norm_nonneg _, fun z hz ↦ hzj hz⟩
  choose M_rat hM_rat_nonneg hM_rat_le using hM_rat_ex
  choose L_rat hL_rat_nonneg hL_rat_le using hL_rat_ex
  let C_G : ℝ := (∑ k : Fin (d + 1), M_poly k) + ∑ j : Fin m, M_rat j
  let C_G' : ℝ := (∑ k : Fin (d + 1), L_poly k) + ∑ j : Fin m, L_rat j
  have hz_norm_bd : ∀ z ∈ Metric.closedBall lam r₁, ‖z‖ ≤ ‖lam‖ + r₁ := fun z hz ↦ by
    have hd : ‖z - lam‖ ≤ r₁ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    calc ‖z‖ = ‖(z - lam) + lam‖ := by ring_nf
      _ ≤ ‖z - lam‖ + ‖lam‖ := norm_add_le _ _
      _ ≤ ‖lam‖ + r₁ := by linarith
  refine ⟨r₁, hr₁_pos, hr₁_sub, R_G, L_G, C₂, C_G, C_G', norm_nonneg _, norm_nonneg _,
    norm_nonneg _, ?_, ?_, fun _ hz ↦ hz_R hz, fun _ hz ↦ hz_L hz, ?_, ?_, ?_, ?_, ?_⟩
  · exact add_nonneg (Finset.sum_nonneg fun k _ ↦ pow_nonneg (by linarith [norm_nonneg lam]) _)
      (Finset.sum_nonneg fun j _ ↦ hM_rat_nonneg j)
  · exact add_nonneg (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [norm_nonneg lam]) _))
      (Finset.sum_nonneg fun j _ ↦ hL_rat_nonneg j)
  · intro z₁ hz₁ z₂ hz₂
    simpa [dist_eq_norm] using (convex_closedBall lam r₁).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hasDerivAt_eval_matrix G (hr₁_sub z hz)).differentiableAt)
      (fun z hz ↦ by rw [(hasDerivAt_eval_matrix G (hr₁_sub z hz)).deriv]; exact hz_L hz)
      hz₂ hz₁
  · intro z₁ hz₁ z₂ hz₂
    simpa [dist_eq_norm] using (convex_closedBall lam r₁).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hasDerivAt_derivEval_matrix G (hr₁_sub z hz)).differentiableAt)
      (fun z hz ↦ by rw [(hasDerivAt_derivEval_matrix G (hr₁_sub z hz)).deriv]; exact hz_C2 hz)
      hz₂ hz₁
  · intro r hr0 hrr₁ z₁ hz₁ z₂ hz₂
    have hsub_ball : Metric.closedBall lam r ⊆ Metric.closedBall lam r₁ :=
      Metric.closedBall_subset_closedBall hrr₁
    have hlam_mem : lam ∈ Metric.closedBall lam r := Metric.mem_closedBall_self hr0
    have hmv := (convex_closedBall lam r).norm_image_sub_le_of_norm_deriv_le
      (f := fun z ↦ G.eval z - z • G.derivEval lam)
      (fun z hz ↦ ((hasDerivAt_eval_matrix G (hr₁_sub z (hsub_ball hz))).sub
        ((hasDerivAt_id z).smul_const (G.derivEval lam))).differentiableAt)
      (fun z hz ↦ by
        have hd : HasDerivAt (fun w ↦ G.eval w - w • G.derivEval lam)
            (G.derivEval z - (1 : ℂ) • G.derivEval lam) z :=
          (hasDerivAt_eval_matrix G (hr₁_sub z (hsub_ball hz))).sub
            ((hasDerivAt_id z).smul_const (G.derivEval lam))
        rw [hd.deriv, one_smul]
        have hlip := (convex_closedBall lam r₁).norm_image_sub_le_of_norm_deriv_le
          (fun w hw ↦ (hasDerivAt_derivEval_matrix G (hr₁_sub w hw)).differentiableAt)
          (fun w hw ↦ by rw [(hasDerivAt_derivEval_matrix G (hr₁_sub w hw)).deriv]; exact hz_C2 hw)
          (hsub_ball hlam_mem) (hsub_ball hz)
        have hdist : ‖z - lam‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
        exact hlip.trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _)))
      hz₂ hz₁
    simpa [dist_eq_norm] using hmv
  · intro ε dG hε hdG z hz
    have hev : dG.evalAt G z = MatrixPolynomial.eval dG.dPoly z +
        ∑ j : Fin m, G.weight j z • dG.dRat j := rfl
    rw [hev]
    calc ‖MatrixPolynomial.eval dG.dPoly z + ∑ j : Fin m, G.weight j z • dG.dRat j‖
        ≤ ‖∑ k : Fin (d + 1), z ^ k.1 • dG.dPoly k‖ +
            ‖∑ j : Fin m, G.weight j z • dG.dRat j‖ := norm_add_le _ _
      _ ≤ (∑ k : Fin (d + 1), ‖z ^ k.1 • dG.dPoly k‖) +
            (∑ j : Fin m, ‖G.weight j z • dG.dRat j‖) :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ (∑ k : Fin (d + 1), M_poly k * ε) + (∑ j : Fin m, M_rat j * ε) := by
          refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
          · rw [norm_smul, norm_pow]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) (hz_norm_bd z hz) k.1)
              (hdG.1 k) (norm_nonneg _) (pow_nonneg (by linarith [norm_nonneg lam]) _)
          · rw [norm_smul]
            exact mul_le_mul (hM_rat_le j z hz) (hdG.2 j) (norm_nonneg _) (hM_rat_nonneg j)
      _ = C_G * ε := by simp only [C_G, ← Finset.sum_mul]; ring
  · intro ε dG hε hdG z₁ hz₁ z₂ hz₂
    have hev : dG.evalAt G z₁ - dG.evalAt G z₂ =
        (∑ k : Fin (d + 1), (z₁ ^ k.1 - z₂ ^ k.1) • dG.dPoly k) +
        (∑ j : Fin m, (G.weight j z₁ - G.weight j z₂) • dG.dRat j) := by
      simp only [PerturbationTuple.evalAt_def, MatrixPolynomial.eval_def, sub_smul,
        Finset.sum_sub_distrib]
      abel
    rw [hev]
    have hpoly : ‖∑ k : Fin (d + 1), (z₁ ^ k.1 - z₂ ^ k.1) • dG.dPoly k‖ ≤
        (∑ k : Fin (d + 1), L_poly k) * ε * ‖z₁ - z₂‖ := by
      calc ‖∑ k : Fin (d + 1), (z₁ ^ k.1 - z₂ ^ k.1) • dG.dPoly k‖
          ≤ ∑ k : Fin (d + 1), ‖(z₁ ^ k.1 - z₂ ^ k.1) • dG.dPoly k‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin (d + 1), (L_poly k * ‖z₁ - z₂‖) * ε := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_smul]
            have hpow_lip : ‖z₁ ^ k.1 - z₂ ^ k.1‖ ≤ L_poly k * ‖z₁ - z₂‖ := by
              have hcv := (convex_closedBall lam r₁).norm_image_sub_le_of_norm_deriv_le
                (f := fun z : ℂ ↦ z ^ k.1) (fun z _ ↦ (hasDerivAt_pow k.1 z).differentiableAt)
                (fun z hz ↦ by
                  rw [(hasDerivAt_pow k.1 z).deriv, norm_mul, Complex.norm_natCast, norm_pow]
                  exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg z) (hz_norm_bd z hz) (k.1 - 1))
                    (Nat.cast_nonneg _))
                hz₂ hz₁
              simpa [dist_eq_norm] using hcv
            exact mul_le_mul hpow_lip (hdG.1 k) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                (pow_nonneg (by linarith [norm_nonneg lam]) _)) (norm_nonneg _))
        _ = (∑ k : Fin (d + 1), L_poly k) * ε * ‖z₁ - z₂‖ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    have hrat : ‖∑ j : Fin m, (G.weight j z₁ - G.weight j z₂) • dG.dRat j‖ ≤
        (∑ j : Fin m, L_rat j) * ε * ‖z₁ - z₂‖ := by
      calc ‖∑ j : Fin m, (G.weight j z₁ - G.weight j z₂) • dG.dRat j‖
          ≤ ∑ j : Fin m, ‖(G.weight j z₁ - G.weight j z₂) • dG.dRat j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin m, (L_rat j * ‖z₁ - z₂‖) * ε := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_smul]
            have hw_lip : ‖G.weight j z₁ - G.weight j z₂‖ ≤ L_rat j * ‖z₁ - z₂‖ := by
              have hcv := (convex_closedBall lam r₁).norm_image_sub_le_of_norm_deriv_le
                (fun z hz ↦ (G.hasDerivAt_weight j (fun h ↦ hr₁_sub z hz ⟨j, h⟩)).differentiableAt)
                (fun z hz ↦ by
                  rw [(G.hasDerivAt_weight j (fun h ↦ hr₁_sub z hz ⟨j, h⟩)).deriv]
                  exact hL_rat_le j z hz)
                hz₂ hz₁
              simpa [dist_eq_norm] using hcv
            exact mul_le_mul hw_lip (hdG.2 j) (norm_nonneg _)
              (mul_nonneg (hL_rat_nonneg j) (norm_nonneg _))
        _ = (∑ j : Fin m, L_rat j) * ε * ‖z₁ - z₂‖ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    calc ‖(∑ k : Fin (d + 1), (z₁ ^ k.1 - z₂ ^ k.1) • dG.dPoly k) +
            (∑ j : Fin m, (G.weight j z₁ - G.weight j z₂) • dG.dRat j)‖
        ≤ ‖∑ k : Fin (d + 1), (z₁ ^ k.1 - z₂ ^ k.1) • dG.dPoly k‖ +
            ‖∑ j : Fin m, (G.weight j z₁ - G.weight j z₂) • dG.dRat j‖ := norm_add_le _ _
      _ ≤ C_G' * ε * ‖z₁ - z₂‖ := by dsimp only [C_G']; linarith

private theorem exists_bordered_inv (G : RationalMatrixFunction d m n)
    {lam : ℂ} {x y : EuclideanSpace ℂ (Fin n)}
    (hsimple : G.IsSimpleEigenvalue lam) (htrip : G.IsEigenTriplet lam x y) :
    ∃ L : (ℂ × EuclideanSpace ℂ (Fin n)) ≃L[ℂ] (EuclideanSpace ℂ (Fin n) × ℂ),
      ∀ s u, L (s, u) =
        (s • (G.derivEval lam).toEuclideanLin x + (G.eval lam).toEuclideanLin u, ⟪x, u⟫_ℂ) := by
  let f : (ℂ × EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] (EuclideanSpace ℂ (Fin n) × ℂ) :=
    { toFun := fun p ↦
        (p.1 • (G.derivEval lam).toEuclideanLin x + (G.eval lam).toEuclideanLin p.2, ⟪x, p.2⟫_ℂ)
      map_add' := fun p q ↦ by
        ext <;> simp [add_smul, map_add, inner_add_right]; abel
      map_smul' := fun c p ↦ by
        ext <;> simp [smul_smul, map_smul, inner_smul_right] }
  have hfin : Module.finrank ℂ (ℂ × EuclideanSpace ℂ (Fin n)) =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin n) × ℂ) := by
    rw [Module.finrank_prod, Module.finrank_prod, add_comm]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro ⟨s, u⟩ hp
    have hp1 : s • (G.derivEval lam).toEuclideanLin x + (G.eval lam).toEuclideanLin u = 0 :=
      congrArg Prod.fst hp
    have hp2 : ⟪x, u⟫_ℂ = 0 := congrArg Prod.snd hp
    have hinner_eq : s * ⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ = 0 := by
      have h0 := congrArg (fun v ↦ ⟪y, v⟫_ℂ) hp1
      have hGu : ⟪y, (G.eval lam).toEuclideanLin u⟫_ℂ = 0 := by
        have hadj : (G.eval lam).toEuclideanLin.adjoint = (G.eval lam)ᴴ.toEuclideanLin :=
          (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (G.eval lam)).symm
        rw [← LinearMap.adjoint_inner_left, hadj, htrip.2.2.2.2, inner_zero_left]
      simpa [inner_add_right, inner_smul_right, hGu] using h0
    have hs0 : s = 0 :=
      (mul_eq_zero.mp hinner_eq).resolve_right
        (G.inner_derivEval_ne_zero_of_isSimpleEigenvalue hsimple htrip)
    rw [hs0, zero_smul, zero_add] at hp1
    obtain ⟨α, hα⟩ := G.ker_eq_span_of_isSimpleEigenvalue hsimple htrip u hp1
    have hxnorm : ⟪x, x⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, htrip.2.1]
    have hα0 : α = 0 := by
      have h1 := hp2; rwa [hα, inner_smul_right, hxnorm, mul_one] at h1
    ext <;> [exact hs0; exact (by simp [hα, hα0])]
  let e : (ℂ × EuclideanSpace ℂ (Fin n)) ≃ₗ[ℂ] (EuclideanSpace ℂ (Fin n) × ℂ) :=
    LinearEquiv.ofInjectiveOfFinrankEq f hinj hfin
  refine ⟨e.toContinuousLinearEquiv, fun s u ↦ rfl⟩

private noncomputable def evalRem (G : RationalMatrixFunction d m n) (lam s : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  G.eval (lam + s) - G.eval lam - s • G.derivEval lam

private noncomputable def implicitPhi (G : RationalMatrixFunction d m n) (lam : ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (ε : ℝ) (dG : PerturbationTuple d m n)
    (p : ℂ × EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  -(p.1 • (G.derivEval lam).toEuclideanLin p.2 +
    (evalRem G lam p.1).toEuclideanLin (x + p.2) +
    ((ε • dG).evalAt G (lam + p.1)).toEuclideanLin (x + p.2))

private theorem phi_lip_aux (G : RationalMatrixFunction d m n) (lam : ℂ)
    {x : EuclideanSpace ℂ (Fin n)} (hx1 : ‖x‖ = 1)
    {r r₁ ε C₂ C_G C_G' : ℝ} (hr_pos : 0 < r) (hr_r₁ : r ≤ r₁) (hr_one : r ≤ 1)
    (hε_pos : 0 < ε) (hC₂0 : 0 ≤ C₂) (hCG0 : 0 ≤ C_G) (hCG'0 : 0 ≤ C_G')
    (hTaylor : ∀ (r' : ℝ), 0 ≤ r' → r' ≤ r₁ →
      ∀ z₁ ∈ Metric.closedBall lam r', ∀ z₂ ∈ Metric.closedBall lam r',
        ‖(G.eval z₁ - z₁ • G.derivEval lam) - (G.eval z₂ - z₂ • G.derivEval lam)‖ ≤
          (C₂ * r') * ‖z₁ - z₂‖)
    (hdG_bd : ∀ (ε' : ℝ) (dG' : PerturbationTuple d m n), 0 ≤ ε' → dG'.InBall ε' →
      ∀ z ∈ Metric.closedBall lam r₁, ‖dG'.evalAt G z‖ ≤ C_G * ε')
    (hdG_lip : ∀ (ε' : ℝ) (dG' : PerturbationTuple d m n), 0 ≤ ε' → dG'.InBall ε' →
      ∀ z₁ ∈ Metric.closedBall lam r₁, ∀ z₂ ∈ Metric.closedBall lam r₁,
        ‖dG'.evalAt G z₁ - dG'.evalAt G z₂‖ ≤ C_G' * ε' * ‖z₁ - z₂‖)
    (dG : PerturbationTuple d m n) (hdG_ball : (ε • dG).InBall ε)
    {p₁ p₂ : ℂ × EuclideanSpace ℂ (Fin n)}
    (hp₁ : p₁ ∈ Metric.closedBall (0 : ℂ × EuclideanSpace ℂ (Fin n)) r)
    (hp₂ : p₂ ∈ Metric.closedBall (0 : ℂ × EuclideanSpace ℂ (Fin n)) r) :
    ‖implicitPhi G lam x ε dG p₁ - implicitPhi G lam x ε dG p₂‖ ≤
      (2 * ‖G.derivEval lam‖ * r + 3 * C₂ * r + (2 * C_G' + C_G) * ε) * ‖p₁ - p₂‖ := by
  rcases p₁ with ⟨s₁, u₁⟩
  rcases p₂ with ⟨s₂, u₂⟩
  have hs₁_r : ‖s₁‖ ≤ r :=
    (le_max_left ‖s₁‖ ‖u₁‖).trans (by simpa [Metric.mem_closedBall, Prod.norm_def] using hp₁)
  have hu₁_r : ‖u₁‖ ≤ r :=
    (le_max_right ‖s₁‖ ‖u₁‖).trans (by simpa [Metric.mem_closedBall, Prod.norm_def] using hp₁)
  have hs₂_r : ‖s₂‖ ≤ r :=
    (le_max_left ‖s₂‖ ‖u₂‖).trans (by simpa [Metric.mem_closedBall, Prod.norm_def] using hp₂)
  have hu₂_r : ‖u₂‖ ≤ r :=
    (le_max_right ‖s₂‖ ‖u₂‖).trans (by simpa [Metric.mem_closedBall, Prod.norm_def] using hp₂)
  have hs_diff : ‖s₁ - s₂‖ ≤ ‖(s₁, u₁) - (s₂, u₂)‖ := le_max_left _ _
  have hu_diff : ‖u₁ - u₂‖ ≤ ‖(s₁, u₁) - (s₂, u₂)‖ := le_max_right _ _
  have hs₁_ball : lam + s₁ ∈ Metric.closedBall lam r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hs₁_r
  have hs₂_ball : lam + s₂ ∈ Metric.closedBall lam r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hs₂_r
  have hs₁_r₁ : lam + s₁ ∈ Metric.closedBall lam r₁ :=
    Metric.closedBall_subset_closedBall hr_r₁ hs₁_ball
  have hs₂_r₁ : lam + s₂ ∈ Metric.closedBall lam r₁ :=
    Metric.closedBall_subset_closedBall hr_r₁ hs₂_ball
  have hxu₁ : ‖x + u₁‖ ≤ 2 := by
    calc ‖x + u₁‖ ≤ ‖x‖ + ‖u₁‖ := norm_add_le x u₁
      _ ≤ 1 + 1 := add_le_add hx1.le (hu₁_r.trans hr_one)
      _ = 2 := by norm_num
  have hA : ‖s₁ • (G.derivEval lam).toEuclideanLin u₁ -
      s₂ • (G.derivEval lam).toEuclideanLin u₂‖ ≤
      2 * ‖G.derivEval lam‖ * r * ‖(s₁, u₁) - (s₂, u₂)‖ := by
    have hsp : s₁ • (G.derivEval lam).toEuclideanLin u₁ -
        s₂ • (G.derivEval lam).toEuclideanLin u₂ =
        (s₁ - s₂) • (G.derivEval lam).toEuclideanLin u₁ +
          s₂ • (G.derivEval lam).toEuclideanLin (u₁ - u₂) := by
      rw [sub_smul, map_sub, smul_sub]; abel
    rw [hsp]
    have hop1 := Matrix.l2_opNorm_mulVec (G.derivEval lam) u₁
    have hop2 := Matrix.l2_opNorm_mulVec (G.derivEval lam) (u₁ - u₂)
    have h1 : ‖(s₁ - s₂) • (G.derivEval lam).toEuclideanLin u₁‖ ≤
        ‖(s₁, u₁) - (s₂, u₂)‖ * (‖G.derivEval lam‖ * r) := by
      rw [norm_smul]
      exact mul_le_mul hs_diff (hop1.trans (mul_le_mul_of_nonneg_left hu₁_r (norm_nonneg _)))
        (norm_nonneg _) (norm_nonneg _)
    have h2 : ‖s₂ • (G.derivEval lam).toEuclideanLin (u₁ - u₂)‖ ≤
        r * (‖G.derivEval lam‖ * ‖(s₁, u₁) - (s₂, u₂)‖) := by
      rw [norm_smul]
      exact mul_le_mul hs₂_r (hop2.trans (mul_le_mul_of_nonneg_left hu_diff (norm_nonneg _)))
        (norm_nonneg _) hr_pos.le
    calc _ ≤ ‖(s₁ - s₂) • (G.derivEval lam).toEuclideanLin u₁‖ +
            ‖s₂ • (G.derivEval lam).toEuclideanLin (u₁ - u₂)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = 2 * ‖G.derivEval lam‖ * r * ‖(s₁, u₁) - (s₂, u₂)‖ := by ring
  have hR₁_lip : ‖evalRem G lam s₁ - evalRem G lam s₂‖ ≤ C₂ * r * ‖s₁ - s₂‖ := by
    have hsub : evalRem G lam s₁ - evalRem G lam s₂ =
        (G.eval (lam + s₁) - (lam + s₁) • G.derivEval lam) -
        (G.eval (lam + s₂) - (lam + s₂) • G.derivEval lam) := by
      dsimp [evalRem]; rw [add_smul, add_smul]; abel
    rw [hsub]
    have ht := hTaylor r hr_pos.le hr_r₁ (lam + s₁) hs₁_ball (lam + s₂) hs₂_ball
    simpa [add_sub_add_left_eq_sub] using ht
  have hR₁_s₂ : ‖evalRem G lam s₂‖ ≤ C₂ * r ^ 2 := by
    have hsub : evalRem G lam s₂ = evalRem G lam s₂ - evalRem G lam 0 := by simp [evalRem]
    rw [hsub]
    have hR₁_0 : ‖evalRem G lam s₂ - evalRem G lam 0‖ ≤ C₂ * r * ‖s₂‖ := by
      have hsub' : evalRem G lam s₂ - evalRem G lam 0 =
          (G.eval (lam + s₂) - (lam + s₂) • G.derivEval lam) -
          (G.eval lam - lam • G.derivEval lam) := by
        simp only [evalRem, add_zero, zero_smul, add_smul]; abel
      rw [hsub']
      have ht := hTaylor r hr_pos.le hr_r₁ (lam + s₂) hs₂_ball lam
        (Metric.mem_closedBall_self hr_pos.le)
      simpa [add_sub_cancel_left] using ht
    calc ‖evalRem G lam s₂ - evalRem G lam 0‖ ≤ C₂ * r * ‖s₂‖ := hR₁_0
      _ ≤ C₂ * r * r := mul_le_mul_of_nonneg_left hs₂_r (mul_nonneg hC₂0 hr_pos.le)
      _ = C₂ * r ^ 2 := by ring
  have hB_term : ‖(evalRem G lam s₁).toEuclideanLin (x + u₁) -
      (evalRem G lam s₂).toEuclideanLin (x + u₂)‖ ≤
      3 * C₂ * r * ‖(s₁, u₁) - (s₂, u₂)‖ := by
    have hsp : (evalRem G lam s₁).toEuclideanLin (x + u₁) -
        (evalRem G lam s₂).toEuclideanLin (x + u₂) =
        (evalRem G lam s₁ - evalRem G lam s₂).toEuclideanLin (x + u₁) +
        (evalRem G lam s₂).toEuclideanLin (u₁ - u₂) := by
      rw [toEuclideanLin_sub]
      have hlin : (evalRem G lam s₂).toEuclideanLin (x + u₁) -
          (evalRem G lam s₂).toEuclideanLin (x + u₂) =
          (evalRem G lam s₂).toEuclideanLin (u₁ - u₂) := by
        rw [← map_sub]; congr 1; abel
      rw [← hlin]; abel
    rw [hsp]
    have hop1 := Matrix.l2_opNorm_mulVec (evalRem G lam s₁ - evalRem G lam s₂) (x + u₁)
    have hop2 := Matrix.l2_opNorm_mulVec (evalRem G lam s₂) (u₁ - u₂)
    have hr2 : r ^ 2 ≤ r := by nlinarith
    calc _ ≤ ‖(evalRem G lam s₁ - evalRem G lam s₂).toEuclideanLin (x + u₁)‖ +
            ‖(evalRem G lam s₂).toEuclideanLin (u₁ - u₂)‖ := norm_add_le _ _
      _ ≤ (C₂ * r * ‖s₁ - s₂‖) * 2 + (C₂ * r ^ 2) * ‖u₁ - u₂‖ :=
          add_le_add (hop1.trans (mul_le_mul hR₁_lip hxu₁ (norm_nonneg _) (by positivity)))
            (hop2.trans (mul_le_mul hR₁_s₂ le_rfl (norm_nonneg _) (by positivity)))
      _ ≤ 2 * C₂ * r * ‖(s₁, u₁) - (s₂, u₂)‖ + C₂ * r * ‖(s₁, u₁) - (s₂, u₂)‖ :=
          add_le_add
            (by calc (C₂ * r * ‖s₁ - s₂‖) * 2 = 2 * C₂ * r * ‖s₁ - s₂‖ := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hs_diff (by positivity))
            (calc (C₂ * r ^ 2) * ‖u₁ - u₂‖ ≤ (C₂ * r) * ‖u₁ - u₂‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 hC₂0) (norm_nonneg _)
              _ ≤ _ := mul_le_mul_of_nonneg_left hu_diff (mul_nonneg hC₂0 hr_pos.le))
      _ = 3 * C₂ * r * ‖(s₁, u₁) - (s₂, u₂)‖ := by ring
  have hC_term : ‖((ε • dG).evalAt G (lam + s₁)).toEuclideanLin (x + u₁) -
      ((ε • dG).evalAt G (lam + s₂)).toEuclideanLin (x + u₂)‖ ≤
      (2 * C_G' + C_G) * ε * ‖(s₁, u₁) - (s₂, u₂)‖ := by
    have hsp : ((ε • dG).evalAt G (lam + s₁)).toEuclideanLin (x + u₁) -
        ((ε • dG).evalAt G (lam + s₂)).toEuclideanLin (x + u₂) =
        ((ε • dG).evalAt G (lam + s₁) - (ε • dG).evalAt G (lam + s₂)).toEuclideanLin (x + u₁) +
        ((ε • dG).evalAt G (lam + s₂)).toEuclideanLin (u₁ - u₂) := by
      rw [toEuclideanLin_sub]
      have hlin : ((ε • dG).evalAt G (lam + s₂)).toEuclideanLin (x + u₁) -
          ((ε • dG).evalAt G (lam + s₂)).toEuclideanLin (x + u₂) =
          ((ε • dG).evalAt G (lam + s₂)).toEuclideanLin (u₁ - u₂) := by
        rw [← map_sub]; congr 1; abel
      rw [← hlin]; abel
    rw [hsp]
    have hop1 := Matrix.l2_opNorm_mulVec
      ((ε • dG).evalAt G (lam + s₁) - (ε • dG).evalAt G (lam + s₂)) (x + u₁)
    have hop2 := Matrix.l2_opNorm_mulVec ((ε • dG).evalAt G (lam + s₂)) (u₁ - u₂)
    have hdiff_dG : ‖(ε • dG).evalAt G (lam + s₁) - (ε • dG).evalAt G (lam + s₂)‖ ≤
        C_G' * ε * ‖s₁ - s₂‖ := by
      have h := hdG_lip ε (ε • dG) hε_pos.le hdG_ball (lam + s₁) hs₁_r₁ (lam + s₂) hs₂_r₁
      simpa [add_sub_add_left_eq_sub] using h
    have hbd_dG : ‖(ε • dG).evalAt G (lam + s₂)‖ ≤ C_G * ε :=
      hdG_bd ε (ε • dG) hε_pos.le hdG_ball (lam + s₂) hs₂_r₁
    calc _ ≤ ‖((ε • dG).evalAt G (lam + s₁) -
              (ε • dG).evalAt G (lam + s₂)).toEuclideanLin (x + u₁)‖ +
            ‖((ε • dG).evalAt G (lam + s₂)).toEuclideanLin (u₁ - u₂)‖ := norm_add_le _ _
      _ ≤ (C_G' * ε * ‖s₁ - s₂‖) * 2 + (C_G * ε) * ‖u₁ - u₂‖ :=
          add_le_add (hop1.trans (mul_le_mul hdiff_dG hxu₁ (norm_nonneg _) (by positivity)))
            (hop2.trans (mul_le_mul hbd_dG le_rfl (norm_nonneg _) (by positivity)))
      _ ≤ (2 * C_G' * ε) * ‖(s₁, u₁) - (s₂, u₂)‖ + (C_G * ε) * ‖(s₁, u₁) - (s₂, u₂)‖ :=
          add_le_add
            (by calc (C_G' * ε * ‖s₁ - s₂‖) * 2 = (2 * C_G' * ε) * ‖s₁ - s₂‖ := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hs_diff (by positivity))
            (mul_le_mul_of_nonneg_left hu_diff (by positivity))
      _ = (2 * C_G' + C_G) * ε * ‖(s₁, u₁) - (s₂, u₂)‖ := by ring
  have hsp : implicitPhi G lam x ε dG (s₁, u₁) - implicitPhi G lam x ε dG (s₂, u₂) =
      -((s₁ • (G.derivEval lam).toEuclideanLin u₁ - s₂ • (G.derivEval lam).toEuclideanLin u₂) +
        ((evalRem G lam s₁).toEuclideanLin (x + u₁) -
          (evalRem G lam s₂).toEuclideanLin (x + u₂)) +
        (((ε • dG).evalAt G (lam + s₁)).toEuclideanLin (x + u₁) -
          ((ε • dG).evalAt G (lam + s₂)).toEuclideanLin (x + u₂))) := by
    dsimp [implicitPhi]; abel
  rw [hsp, norm_neg]
  calc ‖s₁ • (G.derivEval lam).toEuclideanLin u₁ - s₂ • (G.derivEval lam).toEuclideanLin u₂ +
          ((evalRem G lam s₁).toEuclideanLin (x + u₁) -
            (evalRem G lam s₂).toEuclideanLin (x + u₂)) +
          (((ε • dG).evalAt G (lam + s₁)).toEuclideanLin (x + u₁) -
            ((ε • dG).evalAt G (lam + s₂)).toEuclideanLin (x + u₂))‖
      ≤ ‖s₁ • (G.derivEval lam).toEuclideanLin u₁ - s₂ • (G.derivEval lam).toEuclideanLin u₂‖ +
          ‖(evalRem G lam s₁).toEuclideanLin (x + u₁) -
            (evalRem G lam s₂).toEuclideanLin (x + u₂)‖ +
          ‖((ε • dG).evalAt G (lam + s₁)).toEuclideanLin (x + u₁) -
            ((ε • dG).evalAt G (lam + s₂)).toEuclideanLin (x + u₂)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2 * ‖G.derivEval lam‖ * r + 3 * C₂ * r + (2 * C_G' + C_G) * ε) *
          ‖(s₁, u₁) - (s₂, u₂)‖ :=
        (add_le_add (add_le_add hA hB_term) hC_term).trans_eq (by ring)

private theorem exists_perturbed_root_lower_bound (G : RationalMatrixFunction d m n)
    {lam : ℂ} {x y : EuclideanSpace ℂ (Fin n)}
    (hsimple : G.IsSimpleEigenvalue lam) (htrip : G.IsEigenTriplet lam x y)
    {δ r₁ C₂ C_G C_G' : ℝ} (hδ_pos : 0 < δ) (hδ_r₁ : δ ≤ r₁) (hδ_half : δ ≤ 1 / 2)
    (hC₂0 : 0 ≤ C₂) (hCG0 : 0 ≤ C_G) (hCG'0 : 0 ≤ C_G')
    (hTaylor : ∀ (r : ℝ), 0 ≤ r → r ≤ r₁ →
      ∀ z₁ ∈ Metric.closedBall lam r, ∀ z₂ ∈ Metric.closedBall lam r,
        ‖(G.eval z₁ - z₁ • G.derivEval lam) - (G.eval z₂ - z₂ • G.derivEval lam)‖ ≤
          (C₂ * r) * ‖z₁ - z₂‖)
    (hdG_bd : ∀ (ε : ℝ) (dG : PerturbationTuple d m n), 0 ≤ ε → dG.InBall ε →
      ∀ z ∈ Metric.closedBall lam r₁, ‖dG.evalAt G z‖ ≤ C_G * ε)
    (hdG_lip : ∀ (ε : ℝ) (dG : PerturbationTuple d m n), 0 ≤ ε → dG.InBall ε →
      ∀ z₁ ∈ Metric.closedBall lam r₁, ∀ z₂ ∈ Metric.closedBall lam r₁,
        ‖dG.evalAt G z₁ - dG.evalAt G z₂‖ ≤ C_G' * ε * ‖z₁ - z₂‖)
    (L_eqv : (ℂ × EuclideanSpace ℂ (Fin n)) ≃L[ℂ] (EuclideanSpace ℂ (Fin n) × ℂ))
    (hL_eq : ∀ s u, L_eqv (s, u) =
      (s • (G.derivEval lam).toEuclideanLin x + (G.eval lam).toEuclideanLin u, ⟪x, u⟫_ℂ))
    (dG : PerturbationTuple d m n) (hdG_unit : dG.InUnitBall) :
    ∃ C_low : ℝ, 0 ≤ C_low ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
      ∃ (dlam : ℂ) (dx : EuclideanSpace ℂ (Fin n)),
        ‖dlam‖ ≤ δ ∧ ‖dx‖ ≤ δ ∧
        (G.eval (lam + dlam) + ((ε : ℂ) • dG).evalAt G (lam + dlam)).toEuclideanLin (x + dx) =
          0 ∧
        ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ /
          ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ - C_low * ε ≤ ‖dlam‖ / ε := by
  have ⟨_, hx1, hy1, hGx, hGy⟩ := htrip
  have hdenom_pos : 0 < ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ :=
    norm_pos_iff.mpr (G.inner_derivEval_ne_zero_of_isSimpleEigenvalue hsimple htrip)
  have hadj_y : ∀ v : EuclideanSpace ℂ (Fin n), ⟪y, (G.eval lam).toEuclideanLin v⟫_ℂ = 0 := by
    intro v
    have hadj : (G.eval lam).toEuclideanLin.adjoint = (G.eval lam)ᴴ.toEuclideanLin :=
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (G.eval lam)).symm
    rw [← LinearMap.adjoint_inner_left, hadj, hGy, inner_zero_left]
  let L_inv := L_eqv.symm.toContinuousLinearMap
  obtain ⟨C_T, hCT_pos, hCT_eq⟩ : ∃ C_T : ℝ, 0 < C_T ∧ C_T = 2 * (‖L_inv‖ * C_G + 1) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨K_Φ, hK_Φ0, hK_Φ_eq⟩ :
      ∃ K_Φ : ℝ, 0 ≤ K_Φ ∧ K_Φ = (2 * ‖G.derivEval lam‖ + 3 * C₂) * C_T + (2 * C_G' + C_G) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨M_err, hM_err0, hM_err_eq⟩ :
      ∃ M_err : ℝ, 0 ≤ M_err ∧
        M_err = ‖G.derivEval lam‖ * C_T ^ 2 + (3 / 2) * C₂ * C_T ^ 2 +
          (3 / 2) * C_G' * C_T + C_G * C_T :=
    ⟨_, by positivity, rfl⟩
  let ε₀ : ℝ := min (δ / C_T) (1 / (2 * (‖L_inv‖ * K_Φ + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min (div_pos hδ_pos hCT_pos) (by positivity)
  refine ⟨M_err / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖,
    div_nonneg hM_err0 hdenom_pos.le, ε₀, hε₀_pos, ?_⟩
  intro ε ⟨hε_pos, hε_lt⟩
  have hε_CT : C_T * ε ≤ δ := by
    have h1 : ε ≤ δ / C_T := hε_lt.le.trans (min_le_left _ _)
    exact (mul_comm C_T ε ▸ (le_div_iff₀ hCT_pos).mp h1)
  have hε_lip : ‖L_inv‖ * K_Φ * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * (‖L_inv‖ * K_Φ + 1)) := hε_lt.le.trans (min_le_right _ _)
    have hden_pos : (0 : ℝ) < ‖L_inv‖ * K_Φ + 1 := by positivity
    have h2 : (‖L_inv‖ * K_Φ + 1) * ε ≤ 1 / 2 := by
      calc (‖L_inv‖ * K_Φ + 1) * ε
          ≤ (‖L_inv‖ * K_Φ + 1) * (1 / (2 * (‖L_inv‖ * K_Φ + 1))) :=
            mul_le_mul_of_nonneg_left h1 hden_pos.le
        _ = 1 / 2 := by field_simp [hden_pos.ne']
    nlinarith [hε_pos]
  obtain ⟨r, hr_pos, hr_eq⟩ : ∃ r : ℝ, 0 < r ∧ r = C_T * ε := ⟨_, mul_pos hCT_pos hε_pos, rfl⟩
  have hr_δ : r ≤ δ := hr_eq ▸ hε_CT
  have hr_r₁ : r ≤ r₁ := hr_δ.trans hδ_r₁
  have hr_half : r ≤ 1 / 2 := hr_δ.trans hδ_half
  have hr_one : r ≤ 1 := by linarith
  have hdG_ball : (ε • dG).InBall ε := PerturbationTuple.inBall_smul hε_pos.le hdG_unit
  let T : (ℂ × EuclideanSpace ℂ (Fin n)) → (ℂ × EuclideanSpace ℂ (Fin n)) :=
    fun p ↦ L_inv (implicitPhi G lam x ε dG p, 0)
  let B : Set (ℂ × EuclideanSpace ℂ (Fin n)) := Metric.closedBall 0 r
  have hT_zero : ‖T 0‖ ≤ (1 / 2) * r := by
    have hΦ0 : implicitPhi G lam x ε dG 0 = -(((ε • dG).evalAt G lam).toEuclideanLin x) := by
      have hR0 : evalRem G lam 0 = 0 := by simp [evalRem]
      simp [implicitPhi, hR0]
    have hT0_norm : ‖T 0‖ ≤ ‖L_inv‖ * ‖implicitPhi G lam x ε dG 0‖ :=
      (L_inv.le_opNorm (implicitPhi G lam x ε dG 0, (0 : ℂ))).trans (by simp [Prod.norm_def])
    have hΦ0_norm : ‖implicitPhi G lam x ε dG 0‖ ≤ C_G * ε := by
      rw [hΦ0, norm_neg]
      have hop := Matrix.l2_opNorm_mulVec ((ε • dG).evalAt G lam) x
      rw [hx1, mul_one] at hop
      exact hop.trans (hdG_bd ε (ε • dG) hε_pos.le hdG_ball lam
        (Metric.mem_closedBall_self (hr_pos.le.trans hr_r₁)))
    calc ‖T 0‖ ≤ ‖L_inv‖ * (C_G * ε) :=
          hT0_norm.trans (mul_le_mul_of_nonneg_left hΦ0_norm (norm_nonneg _))
      _ ≤ (1 / 2) * r := by rw [hr_eq, hCT_eq]; linarith
  have hT_lip : ∀ p₁ ∈ B, ∀ p₂ ∈ B, ‖T p₁ - T p₂‖ ≤ (1 / 2) * ‖p₁ - p₂‖ := by
    intro p₁ hp₁ p₂ hp₂
    have hΦ := phi_lip_aux G lam hx1 hr_pos hr_r₁ hr_one hε_pos hC₂0 hCG0 hCG'0
      hTaylor hdG_bd hdG_lip dG hdG_ball hp₁ hp₂
    have hΦ' : ‖implicitPhi G lam x ε dG p₁ - implicitPhi G lam x ε dG p₂‖ ≤
        K_Φ * ε * ‖p₁ - p₂‖ := by
      calc _ ≤ _ := hΦ
        _ = K_Φ * ε * ‖p₁ - p₂‖ := by rw [hr_eq, hK_Φ_eq]; ring
    have hT_eq : T p₁ - T p₂ =
        L_inv (implicitPhi G lam x ε dG p₁ - implicitPhi G lam x ε dG p₂, 0) := by
      dsimp [T]; rw [← L_inv.map_sub]; simp
    rw [hT_eq]
    have hop := L_inv.le_opNorm
      (implicitPhi G lam x ε dG p₁ - implicitPhi G lam x ε dG p₂, (0 : ℂ))
    have hprod_n : ‖(implicitPhi G lam x ε dG p₁ - implicitPhi G lam x ε dG p₂, (0 : ℂ))‖ =
        ‖implicitPhi G lam x ε dG p₁ - implicitPhi G lam x ε dG p₂‖ := by
      simp [Prod.norm_def]
    rw [hprod_n] at hop
    calc _ ≤ ‖L_inv‖ * ‖implicitPhi G lam x ε dG p₁ - implicitPhi G lam x ε dG p₂‖ := hop
      _ ≤ ‖L_inv‖ * (K_Φ * ε * ‖p₁ - p₂‖) := mul_le_mul_of_nonneg_left hΦ' (norm_nonneg _)
      _ = (‖L_inv‖ * K_Φ * ε) * ‖p₁ - p₂‖ := by ring
      _ ≤ (1 / 2) * ‖p₁ - p₂‖ := mul_le_mul_of_nonneg_right hε_lip (norm_nonneg _)
  have h0B : (0 : ℂ × EuclideanSpace ℂ (Fin n)) ∈ B :=
    Metric.mem_closedBall_self (x := (0 : ℂ × EuclideanSpace ℂ (Fin n))) hr_pos.le
  have hT_maps : Set.MapsTo T B B := by
    intro p hp
    have hdiff := hT_lip p hp 0 h0B
    rw [sub_zero] at hdiff
    have hTp : ‖T p‖ ≤ ‖T p - T 0‖ + ‖T 0‖ := by
      simpa [sub_add_cancel] using norm_add_le (T p - T 0) (T 0)
    have hp_r : ‖p‖ ≤ r := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hp
    have hle : ‖T p‖ ≤ r := by linarith
    simpa [B, Metric.mem_closedBall, dist_eq_norm] using hle
  have hT_contr : ContractingWith (1 / 2 : ℝ≥0) (hT_maps.restrict T B B) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
    simpa [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm] using
      hT_lip p₁.1 p₁.2 p₂.1 p₂.2
  obtain ⟨⟨dlam, dx⟩, hpB, hfix, _⟩ :=
    ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hT_maps hT_contr h0B
      (edist_ne_top _ _)
  have hdlam_r : ‖dlam‖ ≤ r :=
    (le_max_left ‖dlam‖ ‖dx‖).trans (by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hpB)
  have hdx_r : ‖dx‖ ≤ r :=
    (le_max_right ‖dlam‖ ‖dx‖).trans (by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hpB)
  have hLeq : L_eqv (dlam, dx) = (implicitPhi G lam x ε dG (dlam, dx), 0) := by
    have hf : L_eqv (T (dlam, dx)) = (implicitPhi G lam x ε dG (dlam, dx), 0) :=
      L_eqv.apply_symm_apply _
    rwa [hfix.eq] at hf
  have hL1 : dlam • (G.derivEval lam).toEuclideanLin x + (G.eval lam).toEuclideanLin dx =
      implicitPhi G lam x ε dG (dlam, dx) := by
    have := congrArg Prod.fst hLeq; rwa [hL_eq] at this
  have hGeq : (G.eval (lam + dlam) + ((ε : ℂ) • dG).evalAt G (lam + dlam)).toEuclideanLin
      (x + dx) = 0 := by
    have hsplit_mat :
        G.eval (lam + dlam) = G.eval lam + dlam • G.derivEval lam + evalRem G lam dlam := by
      dsimp [evalRem]; abel
    have hL1' : dlam • (G.derivEval lam).toEuclideanLin x + (G.eval lam).toEuclideanLin dx =
        -(dlam • (G.derivEval lam).toEuclideanLin dx +
          (evalRem G lam dlam).toEuclideanLin (x + dx) +
          ((ε • dG).evalAt G (lam + dlam)).toEuclideanLin (x + dx)) := by
      rw [hL1]; rfl
    rw [hsplit_mat, toEuclideanLin_add, toEuclideanLin_add, toEuclideanLin_add, toEuclideanLin_smul,
      map_add ((G.eval lam).toEuclideanLin), hGx, zero_add,
      map_add ((G.derivEval lam).toEuclideanLin), smul_add]
    rw [show ((ε : ℂ) • dG).evalAt G (lam + dlam) = (ε • dG).evalAt G (lam + dlam) from rfl]
    calc (G.eval lam).toEuclideanLin dx +
          (dlam • (G.derivEval lam).toEuclideanLin x + dlam • (G.derivEval lam).toEuclideanLin dx) +
          (evalRem G lam dlam).toEuclideanLin (x + dx) +
          ((ε • dG).evalAt G (lam + dlam)).toEuclideanLin (x + dx)
        = (dlam • (G.derivEval lam).toEuclideanLin x + (G.eval lam).toEuclideanLin dx) +
          (dlam • (G.derivEval lam).toEuclideanLin dx +
            (evalRem G lam dlam).toEuclideanLin (x + dx) +
            ((ε • dG).evalAt G (lam + dlam)).toEuclideanLin (x + dx)) := by abel
      _ = 0 := by rw [hL1', neg_add_cancel]
  have hinner_id : dlam * ⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ +
      (ε : ℂ) * ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ =
      -(dlam * ⟪y, (G.derivEval lam).toEuclideanLin dx⟫_ℂ +
        ⟪y, (evalRem G lam dlam).toEuclideanLin (x + dx)⟫_ℂ +
        ⟪y, ((ε • dG).evalAt G (lam + dlam) -
          (ε • dG).evalAt G lam).toEuclideanLin (x + dx)⟫_ℂ +
        ⟪y, ((ε • dG).evalAt G lam).toEuclideanLin dx⟫_ℂ) := by
    have h0 := congrArg (fun v ↦ ⟪y, v⟫_ℂ) hL1
    simp only [inner_add_right, inner_smul_right, hadj_y, add_zero] at h0
    have hΦ_inner : ⟪y, implicitPhi G lam x ε dG (dlam, dx)⟫_ℂ =
        -(dlam * ⟪y, (G.derivEval lam).toEuclideanLin dx⟫_ℂ +
          ⟪y, (evalRem G lam dlam).toEuclideanLin (x + dx)⟫_ℂ +
          ⟪y, ((ε • dG).evalAt G (lam + dlam)).toEuclideanLin (x + dx)⟫_ℂ) := by
      dsimp [implicitPhi]; simp only [inner_neg_right, inner_add_right, inner_smul_right]
    have hdG_split : ((ε • dG).evalAt G (lam + dlam)).toEuclideanLin (x + dx) =
        ((ε • dG).evalAt G (lam + dlam) - (ε • dG).evalAt G lam).toEuclideanLin (x + dx) +
          ((ε • dG).evalAt G lam).toEuclideanLin x +
          ((ε • dG).evalAt G lam).toEuclideanLin dx := by
      rw [toEuclideanLin_sub, map_add (((ε • dG).evalAt G lam).toEuclideanLin) x dx]; abel
    have hev_lam : ((ε • dG).evalAt G lam).toEuclideanLin x =
        (ε : ℂ) • (dG.evalAt G lam).toEuclideanLin x := by
      change (((ε : ℂ) • dG).evalAt G lam).toEuclideanLin x = _
      rw [PerturbationTuple.evalAt_smul, toEuclideanLin_smul]
    rw [hdG_split, hev_lam, inner_add_right, inner_add_right, inner_smul_right] at hΦ_inner
    rw [hΦ_inner] at h0
    linear_combination h0
  have hdlam_ball : lam + dlam ∈ Metric.closedBall lam r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hdlam_r
  have hdlam_r₁ : lam + dlam ∈ Metric.closedBall lam r₁ :=
    Metric.closedBall_subset_closedBall hr_r₁ hdlam_ball
  have hlam0_r₁ : lam ∈ Metric.closedBall lam r₁ :=
    Metric.closedBall_subset_closedBall hr_r₁ (Metric.mem_closedBall_self hr_pos.le)
  have hxdx_norm : ‖x + dx‖ ≤ 3 / 2 := by
    calc ‖x + dx‖ ≤ ‖x‖ + ‖dx‖ := norm_add_le x dx
      _ ≤ 1 + 1 / 2 := add_le_add hx1.le (hdx_r.trans hr_half)
      _ = 3 / 2 := by norm_num
  have hR₁_bd : ‖evalRem G lam dlam‖ ≤ C₂ * r ^ 2 := by
    have hsub : evalRem G lam dlam = evalRem G lam dlam - evalRem G lam 0 := by simp [evalRem]
    rw [hsub]
    have hsub' : evalRem G lam dlam - evalRem G lam 0 =
        (G.eval (lam + dlam) - (lam + dlam) • G.derivEval lam) -
        (G.eval lam - lam • G.derivEval lam) := by
      simp only [evalRem, add_zero, zero_smul, add_smul]; abel
    rw [hsub']
    have ht := hTaylor r hr_pos.le hr_r₁ (lam + dlam) hdlam_ball lam
      (Metric.mem_closedBall_self hr_pos.le)
    rw [add_sub_cancel_left] at ht
    exact (ht.trans (mul_le_mul_of_nonneg_left hdlam_r (mul_nonneg hC₂0 hr_pos.le))).trans_eq
      (by ring)
  have herr_bd : ‖dlam * ⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ +
      (ε : ℂ) * ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ ≤ M_err * ε ^ 2 := by
    rw [hinner_id, norm_neg]
    have h_op : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)),
        ‖⟪y, M.toEuclideanLin v⟫_ℂ‖ ≤ ‖M‖ * ‖v‖ := fun M v ↦ by
      have hop : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := Matrix.l2_opNorm_mulVec M v
      simpa [hy1] using (norm_inner_le_norm (𝕜 := ℂ) y (M.toEuclideanLin v)).trans
        (mul_le_mul_of_nonneg_left hop (norm_nonneg y))
    have ht1 : ‖dlam * ⟪y, (G.derivEval lam).toEuclideanLin dx⟫_ℂ‖ ≤
        ‖G.derivEval lam‖ * C_T ^ 2 * ε ^ 2 := by
      rw [norm_mul]
      have h1 := mul_le_mul hdlam_r
        ((h_op (G.derivEval lam) dx).trans (mul_le_mul_of_nonneg_left hdx_r (norm_nonneg _)))
        (norm_nonneg _) hr_pos.le
      linarith [show r * (‖G.derivEval lam‖ * r) = ‖G.derivEval lam‖ * C_T ^ 2 * ε ^ 2 by
        rw [hr_eq]; ring]
    have ht2 : ‖⟪y, (evalRem G lam dlam).toEuclideanLin (x + dx)⟫_ℂ‖ ≤
        (3 / 2) * C₂ * C_T ^ 2 * ε ^ 2 := by
      have h1 := (h_op (evalRem G lam dlam) (x + dx)).trans
        (mul_le_mul hR₁_bd hxdx_norm (norm_nonneg _) (by positivity))
      linarith [show C₂ * r ^ 2 * (3 / 2) = (3 / 2) * C₂ * C_T ^ 2 * ε ^ 2 by rw [hr_eq]; ring]
    have ht3 : ‖⟪y, ((ε • dG).evalAt G (lam + dlam) -
        (ε • dG).evalAt G lam).toEuclideanLin (x + dx)⟫_ℂ‖ ≤
        (3 / 2) * C_G' * C_T * ε ^ 2 := by
      have hlip := hdG_lip ε (ε • dG) hε_pos.le hdG_ball (lam + dlam) hdlam_r₁ lam hlam0_r₁
      rw [add_sub_cancel_left] at hlip
      have h1 := (h_op ((ε • dG).evalAt G (lam + dlam) - (ε • dG).evalAt G lam) (x + dx)).trans
        (mul_le_mul (hlip.trans (mul_le_mul_of_nonneg_left hdlam_r (by positivity)))
          hxdx_norm (norm_nonneg _) (by positivity))
      linarith [show C_G' * ε * r * (3 / 2) = (3 / 2) * C_G' * C_T * ε ^ 2 by rw [hr_eq]; ring]
    have ht4 : ‖⟪y, ((ε • dG).evalAt G lam).toEuclideanLin dx⟫_ℂ‖ ≤ C_G * C_T * ε ^ 2 := by
      have hbd := hdG_bd ε (ε • dG) hε_pos.le hdG_ball lam hlam0_r₁
      have h1 := (h_op ((ε • dG).evalAt G lam) dx).trans
        (mul_le_mul hbd hdx_r (norm_nonneg _) (by positivity))
      linarith [show C_G * ε * r = C_G * C_T * ε ^ 2 by rw [hr_eq]; ring]
    have h4sum := (norm_add_le
      (dlam * ⟪y, (G.derivEval lam).toEuclideanLin dx⟫_ℂ +
        ⟪y, (evalRem G lam dlam).toEuclideanLin (x + dx)⟫_ℂ +
        ⟪y, ((ε • dG).evalAt G (lam + dlam) -
          (ε • dG).evalAt G lam).toEuclideanLin (x + dx)⟫_ℂ)
      ⟪y, ((ε • dG).evalAt G lam).toEuclideanLin dx⟫_ℂ).trans (add_le_add
        ((norm_add_le (dlam * ⟪y, (G.derivEval lam).toEuclideanLin dx⟫_ℂ +
            ⟪y, (evalRem G lam dlam).toEuclideanLin (x + dx)⟫_ℂ)
          ⟪y, ((ε • dG).evalAt G (lam + dlam) -
            (ε • dG).evalAt G lam).toEuclideanLin (x + dx)⟫_ℂ).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    calc _ ≤ _ := h4sum
      _ ≤ ‖G.derivEval lam‖ * C_T ^ 2 * ε ^ 2 + (3 / 2) * C₂ * C_T ^ 2 * ε ^ 2 +
          (3 / 2) * C_G' * C_T * ε ^ 2 + C_G * C_T * ε ^ 2 := by linarith
      _ = M_err * ε ^ 2 := by rw [hM_err_eq]; ring
  have htri_low : ε * ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ -
      ‖dlam‖ * ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ ≤ M_err * ε ^ 2 := by
    have hsub := norm_sub_le (dlam * ⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ +
        (ε : ℂ) * ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ)
      (dlam * ⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ)
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hε_pos.le] at hsub
    linarith
  refine ⟨dlam, dx, hdlam_r.trans hr_δ, hdx_r.trans hr_δ, hGeq, ?_⟩
  have h1 : (‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ /
        ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ -
        M_err / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ * ε) * ε =
      (‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ * ε - M_err * ε ^ 2) /
        ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := by
    field_simp [hdenom_pos.ne']
  rw [le_div_iff₀ hε_pos, h1, div_le_iff₀ hdenom_pos]
  linarith

private theorem exists_perturbed_root_upper_bound {S : Set (PerturbationTuple d m n)}
    (hS : IsRealCone S) (G : RationalMatrixFunction d m n) {lam : ℂ}
    (hsimple : G.IsSimpleEigenvalue lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y)
    {δ r₁ R_G L_G C₂ C_G C_G' r_det c₁ σ : ℝ} (hδ_pos : 0 < δ) (hδ_r₁ : δ ≤ r₁)
    (hδ_det : δ ≤ r_det) (hδ_half : δ ≤ 1 / 2)
    (hRG0 : 0 ≤ R_G) (hLG0 : 0 ≤ L_G) (hC₂0 : 0 ≤ C₂) (hCG0 : 0 ≤ C_G) (hCG'0 : 0 ≤ C_G')
    (hc₁_pos : 0 < c₁) (hσ_pos : 0 < σ)
    (hG_bd : ∀ z ∈ Metric.closedBall lam r₁, ‖G.eval z‖ ≤ R_G)
    (hG_lip : ∀ z₁ ∈ Metric.closedBall lam r₁, ∀ z₂ ∈ Metric.closedBall lam r₁,
      ‖G.eval z₁ - G.eval z₂‖ ≤ L_G * ‖z₁ - z₂‖)
    (hTaylor : ∀ (r : ℝ), 0 ≤ r → r ≤ r₁ →
      ∀ z₁ ∈ Metric.closedBall lam r, ∀ z₂ ∈ Metric.closedBall lam r,
        ‖(G.eval z₁ - z₁ • G.derivEval lam) - (G.eval z₂ - z₂ • G.derivEval lam)‖ ≤
          (C₂ * r) * ‖z₁ - z₂‖)
    (hdG_bd : ∀ (ε : ℝ) (dG : PerturbationTuple d m n), 0 ≤ ε → dG.InBall ε →
      ∀ z ∈ Metric.closedBall lam r₁, ‖dG.evalAt G z‖ ≤ C_G * ε)
    (hdG_lip : ∀ (ε : ℝ) (dG : PerturbationTuple d m n), 0 ≤ ε → dG.InBall ε →
      ∀ z₁ ∈ Metric.closedBall lam r₁, ∀ z₂ ∈ Metric.closedBall lam r₁,
        ‖dG.evalAt G z₁ - dG.evalAt G z₂‖ ≤ C_G' * ε * ‖z₁ - z₂‖)
    (hdet_lb : ∀ h : ℂ, ‖h‖ ≤ r_det → c₁ * ‖h‖ ≤ ‖(G.eval (lam + h)).det‖)
    (horth_lb : ∀ w : EuclideanSpace ℂ (Fin n), ⟪x, w⟫_ℂ = 0 →
      σ * ‖w‖ ≤ ‖(G.eval lam).toEuclideanLin w‖) :
    ∃ C_up : ℝ, 0 ≤ C_up ∧ ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      sSup (perturbedEigenSet S G lam x δ ε) ≤ scondVar S G lam x y + C_up * ε := by
  have ⟨_, hx1, hy1, hGx, hGy⟩ := htrip
  have hdenom_pos : 0 < ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ :=
    norm_pos_iff.mpr (G.inner_derivEval_ne_zero_of_isSimpleEigenvalue hsimple htrip)
  have hadj_y : ∀ v : EuclideanSpace ℂ (Fin n), ⟪y, (G.eval lam).toEuclideanLin v⟫_ℂ = 0 := by
    intro v
    have hadj : (G.eval lam).toEuclideanLin.adjoint = (G.eval lam)ᴴ.toEuclideanLin :=
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (G.eval lam)).symm
    rw [← LinearMap.adjoint_inner_left, hadj, hGy, inner_zero_left]
  have hmem_zero : ∀ {ε : ℝ}, 0 < ε → (0 : ℝ) ∈ perturbedEigenSet S G lam x δ ε := by
    intro ε hε
    refine ⟨0, 0, 0, by simp [hδ_pos.le], by simp [hδ_pos.le], hS.zero_mem,
      PerturbationTuple.zero_inBall hε.le, ?_, by simp⟩
    simp [PerturbationTuple.evalAt_zero, hGx]
  obtain ⟨K_det, hKdet0, hKdet_eq⟩ :
      ∃ K_det : ℝ, 0 ≤ K_det ∧ K_det = (n.factorial : ℝ) * (n : ℝ) * (R_G + 1) ^ n * C_G :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨K₁, hK₁0, hK₁_eq⟩ : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ K₁ = K_det / c₁ :=
    ⟨K_det / c₁, div_nonneg hKdet0 hc₁_pos.le, rfl⟩
  have hK₁_bd : ∀ {ε : ℝ} (dlam : ℂ) (dx : EuclideanSpace ℂ (Fin n)) (dG : PerturbationTuple d m n),
      0 < ε → ε ≤ (C_G + 1)⁻¹ → ‖dlam‖ ≤ δ → ‖dx‖ ≤ δ → dG.InBall ε →
      (G.eval (lam + dlam) + dG.evalAt G (lam + dlam)).toEuclideanLin (x + dx) = 0 →
      ‖dlam‖ ≤ K₁ * ε := by
    intro ε dlam dx dG hε hε_small hdlam hdx hdG heq
    have hlam_mem : lam + dlam ∈ Metric.closedBall lam r₁ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hdlam.trans hδ_r₁
    have hxdx_ne : x + dx ≠ 0 := by
      intro h0
      have hn : ‖x‖ ≤ ‖x + dx‖ + ‖dx‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (x + dx) dx
      rw [h0, norm_zero, zero_add, hx1] at hn
      linarith
    have hdet_sum0 : (G.eval (lam + dlam) + dG.evalAt G (lam + dlam)).det = 0 := by
      have hmul : (G.eval (lam + dlam) + dG.evalAt G (lam + dlam)) *ᵥ (x + dx).ofLp = 0 :=
        congrArg WithLp.ofLp heq
      have hnz : ∃ k₀ : Fin n, (x + dx).ofLp k₀ ≠ 0 := by
        by_contra h; push Not at h
        exact hxdx_ne (WithLp.ofLp_injective 2 (funext h))
      obtain ⟨k₀, hk₀⟩ := hnz
      exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
        hmul (mem_nonZeroDivisors_of_ne_zero hk₀)
    have hdG_norm_le : ‖dG.evalAt G (lam + dlam)‖ ≤ C_G * ε := hdG_bd ε dG hε.le hdG _ hlam_mem
    have hdG_le1 : ‖dG.evalAt G (lam + dlam)‖ ≤ 1 := by
      have h1 : C_G * ε ≤ C_G * (C_G + 1)⁻¹ := mul_le_mul_of_nonneg_left hε_small hCG0
      have h2 : C_G * (C_G + 1)⁻¹ ≤ 1 :=
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq
          (mul_inv_cancel₀ (by positivity))
      exact hdG_norm_le.trans (h1.trans h2)
    have hdet_diff := det_sub_det_le (G.eval (lam + dlam)) (dG.evalAt G (lam + dlam))
      hRG0 (hG_bd _ hlam_mem) hdG_le1
    rw [hdet_sum0, zero_sub, norm_neg] at hdet_diff
    have hcomb : c₁ * ‖dlam‖ ≤ K_det * ε := by
      calc c₁ * ‖dlam‖ ≤ ‖(G.eval (lam + dlam)).det‖ := hdet_lb dlam (hdlam.trans hδ_det)
        _ ≤ (n.factorial : ℝ) * (n : ℝ) * (R_G + 1) ^ n * ‖dG.evalAt G (lam + dlam)‖ := hdet_diff
        _ ≤ (n.factorial : ℝ) * (n : ℝ) * (R_G + 1) ^ n * (C_G * ε) :=
            mul_le_mul_of_nonneg_left hdG_norm_le (by positivity)
        _ = K_det * ε := by rw [hKdet_eq]; ring
    rw [hK₁_eq, div_mul_eq_mul_div, le_div_iff₀ hc₁_pos]
    linarith
  obtain ⟨K₂, hK₂0, hK₂_eq⟩ : ∃ K₂ : ℝ, 0 ≤ K₂ ∧ K₂ = ((L_G * K₁ + C_G) * (3 / 2)) / σ :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_num, hCnum0, hCnum_eq⟩ :
      ∃ C_num : ℝ, 0 ≤ C_num ∧
        C_num = 2 * (C₂ * K₁ ^ 2 * (3 / 2) + ‖G.derivEval lam‖ * K₁ * K₂ +
          C_G' * K₁ * (3 / 2) + C_G * K₂) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_up, hCup0, hCup_eq⟩ :
      ∃ C_up : ℝ, 0 ≤ C_up ∧ C_up = C_num / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ :=
    ⟨_, by positivity, rfl⟩
  refine ⟨C_up, hCup0, ?_⟩
  have hIoo : Set.Ioo (0 : ℝ) ((C_G + 1)⁻¹) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (inv_pos.mpr (by linarith))
  refine Filter.Eventually.mono hIoo fun ε ⟨hε, hε_small⟩ ↦ ?_
  refine csSup_le ⟨0, hmem_zero hε⟩ ?_
  rintro r ⟨dlam, dx, dG, hdlam, hdx, hdGS, hdGball, heq, rfl⟩
  have hdlam_bd : ‖dlam‖ ≤ K₁ * ε := hK₁_bd dlam dx dG hε hε_small.le hdlam hdx hdGball heq
  have hlam_mem : lam + dlam ∈ Metric.closedBall lam r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hdlam.trans hδ_r₁
  have hlam0_mem : lam ∈ Metric.closedBall lam r₁ :=
    Metric.closedBall_subset_closedBall hδ_r₁ (Metric.mem_closedBall_self hδ_pos.le)
  let α : ℂ := ⟪x, x + dx⟫_ℂ
  let w : EuclideanSpace ℂ (Fin n) := (x + dx) - α • x
  have hxw : ⟪x, w⟫_ℂ = 0 := by simp [w, α, inner_sub_right, inner_smul_right, hx1]
  have hxdx_norm : ‖x + dx‖ ≤ 3 / 2 := by
    calc ‖x + dx‖ ≤ ‖x‖ + ‖dx‖ := norm_add_le x dx
      _ ≤ 1 + 1 / 2 := add_le_add hx1.le (hdx.trans hδ_half)
      _ = 3 / 2 := by norm_num
  have hα_lb : 1 / 2 ≤ ‖α‖ := by
    have h1 : α = 1 + ⟪x, dx⟫_ℂ := by simp [α, inner_add_right, hx1]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) x dx
    rw [hx1, one_mul] at hcs
    have hdx' : ‖⟪x, dx⟫_ℂ‖ ≤ 1 / 2 := hcs.trans (hdx.trans hδ_half)
    have hsub := norm_sub_le ((1 : ℂ) + ⟪x, dx⟫_ℂ) ⟪x, dx⟫_ℂ
    simp only [add_sub_cancel_right, norm_one] at hsub
    rw [← h1] at hsub
    linarith
  have hw_bd : ‖w‖ ≤ K₂ * ε := by
    have hGw : (G.eval lam).toEuclideanLin w =
        (G.eval lam - G.eval (lam + dlam) - dG.evalAt G (lam + dlam)).toEuclideanLin (x + dx) := by
      have hx_split : x + dx = α • x + w := by simp [w]
      have h1 : (G.eval lam).toEuclideanLin (x + dx) = (G.eval lam).toEuclideanLin w := by
        rw [hx_split, map_add, map_smul, hGx, smul_zero, zero_add]
      have h2' : (G.eval (lam + dlam)).toEuclideanLin (x + dx) =
          -((dG.evalAt G (lam + dlam)).toEuclideanLin (x + dx)) :=
        eq_neg_of_add_eq_zero_left (by rwa [← toEuclideanLin_add])
      rw [toEuclideanLin_sub, toEuclideanLin_sub, ← h1, h2']; abel
    have hGw_norm : ‖(G.eval lam).toEuclideanLin w‖ ≤ (L_G * K₁ + C_G) * (3 / 2) * ε := by
      rw [hGw]
      have hop := Matrix.l2_opNorm_mulVec
        (G.eval lam - G.eval (lam + dlam) - dG.evalAt G (lam + dlam)) (x + dx)
      have hmat : ‖G.eval lam - G.eval (lam + dlam) - dG.evalAt G (lam + dlam)‖ ≤
          (L_G * K₁ + C_G) * ε := by
        have hlip := hG_lip lam hlam0_mem (lam + dlam) hlam_mem
        rw [sub_add_cancel_left, norm_neg] at hlip
        have hdG' := hdG_bd ε dG hε.le hdGball (lam + dlam) hlam_mem
        calc _ ≤ ‖G.eval lam - G.eval (lam + dlam)‖ + ‖dG.evalAt G (lam + dlam)‖ := norm_sub_le _ _
          _ ≤ L_G * ‖dlam‖ + C_G * ε := add_le_add hlip hdG'
          _ ≤ L_G * (K₁ * ε) + C_G * ε :=
              add_le_add (mul_le_mul_of_nonneg_left hdlam_bd hLG0) le_rfl
          _ = (L_G * K₁ + C_G) * ε := by ring
      calc _ ≤ ‖G.eval lam - G.eval (lam + dlam) - dG.evalAt G (lam + dlam)‖ * ‖x + dx‖ := hop
        _ ≤ ((L_G * K₁ + C_G) * ε) * (3 / 2) :=
            mul_le_mul hmat hxdx_norm (norm_nonneg _) (by positivity)
        _ = (L_G * K₁ + C_G) * (3 / 2) * ε := by ring
    have hsig := horth_lb w hxw
    rw [hK₂_eq, div_mul_eq_mul_div, le_div_iff₀ hσ_pos]
    linarith
  have hinner_zero :
      ⟪y, (G.eval (lam + dlam) + dG.evalAt G (lam + dlam)).toEuclideanLin (x + dx)⟫_ℂ = 0 := by
    rw [heq, inner_zero_right]
  let R₁ : Matrix (Fin n) (Fin n) ℂ := evalRem G lam dlam
  let R₂ : Matrix (Fin n) (Fin n) ℂ := dG.evalAt G (lam + dlam) - dG.evalAt G lam
  have hR₁_norm : ‖R₁‖ ≤ C₂ * (K₁ * ε) ^ 2 := by
    have hsub : R₁ = (G.eval (lam + dlam) - (lam + dlam) • G.derivEval lam) -
        (G.eval lam - lam • G.derivEval lam) := by dsimp [R₁, evalRem]; rw [add_smul]; abel
    have hm1 : lam + dlam ∈ Metric.closedBall lam ‖dlam‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have ht := hTaylor ‖dlam‖ (norm_nonneg _) (hdlam.trans hδ_r₁) (lam + dlam) hm1 lam
      (Metric.mem_closedBall_self (norm_nonneg _))
    rw [hsub]
    rw [add_sub_cancel_left] at ht
    exact (ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdlam_bd hC₂0) hdlam_bd
      (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hR₂_norm : ‖R₂‖ ≤ C_G' * K₁ * ε ^ 2 := by
    have hlip := hdG_lip ε dG hε.le hdGball (lam + dlam) hlam_mem lam hlam0_mem
    rw [add_sub_cancel_left] at hlip
    exact (hlip.trans (mul_le_mul_of_nonneg_left hdlam_bd (by positivity))).trans_eq (by ring)
  have hdecomp : α * (dlam * ⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ +
      ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ) =
      -(⟪y, R₁.toEuclideanLin (x + dx)⟫_ℂ + dlam * ⟪y, (G.derivEval lam).toEuclideanLin w⟫_ℂ +
        ⟪y, R₂.toEuclideanLin (x + dx)⟫_ℂ + ⟪y, (dG.evalAt G lam).toEuclideanLin w⟫_ℂ) := by
    have hG_split : G.eval (lam + dlam) = G.eval lam + dlam • G.derivEval lam + R₁ := by
      simp [R₁, evalRem]
    have hdG_split : dG.evalAt G (lam + dlam) = dG.evalAt G lam + R₂ := by simp [R₂]
    have hx_split : x + dx = α • x + w := by simp [w]
    rw [hG_split, hdG_split] at hinner_zero
    simp only [toEuclideanLin_add, toEuclideanLin_smul, inner_add_right, inner_smul_right,
      hadj_y, zero_add] at hinner_zero
    have h1 : ⟪y, (G.derivEval lam).toEuclideanLin (x + dx)⟫_ℂ =
        α * ⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ +
          ⟪y, (G.derivEval lam).toEuclideanLin w⟫_ℂ := by
      rw [hx_split, map_add, map_smul, inner_add_right, inner_smul_right]
    have h2 : ⟪y, (dG.evalAt G lam).toEuclideanLin (x + dx)⟫_ℂ =
        α * ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ +
          ⟪y, (dG.evalAt G lam).toEuclideanLin w⟫_ℂ := by
      rw [hx_split, map_add, map_smul, inner_add_right, inner_smul_right]
    rw [h1, h2] at hinner_zero
    linear_combination hinner_zero
  have hLHS_bd : ‖α * (dlam * ⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ +
      ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ)‖ ≤ (C_num / 2) * ε ^ 2 := by
    rw [hdecomp, norm_neg]
    have h_op : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)),
        ‖⟪y, M.toEuclideanLin v⟫_ℂ‖ ≤ ‖M‖ * ‖v‖ := fun M v ↦ by
      have hop : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := Matrix.l2_opNorm_mulVec M v
      simpa [hy1] using (norm_inner_le_norm (𝕜 := ℂ) y (M.toEuclideanLin v)).trans
        (mul_le_mul_of_nonneg_left hop (norm_nonneg y))
    have ht1 : ‖⟪y, R₁.toEuclideanLin (x + dx)⟫_ℂ‖ ≤ C₂ * K₁ ^ 2 * (3 / 2) * ε ^ 2 :=
      ((h_op R₁ (x + dx)).trans (mul_le_mul hR₁_norm hxdx_norm (norm_nonneg _)
        (by positivity))).trans_eq (by ring)
    have ht2 : ‖dlam * ⟪y, (G.derivEval lam).toEuclideanLin w⟫_ℂ‖ ≤
        ‖G.derivEval lam‖ * K₁ * K₂ * ε ^ 2 := by
      rw [norm_mul]
      exact (mul_le_mul hdlam_bd
        ((h_op (G.derivEval lam) w).trans (mul_le_mul_of_nonneg_left hw_bd (norm_nonneg _)))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have ht3 : ‖⟪y, R₂.toEuclideanLin (x + dx)⟫_ℂ‖ ≤ C_G' * K₁ * (3 / 2) * ε ^ 2 :=
      ((h_op R₂ (x + dx)).trans (mul_le_mul hR₂_norm hxdx_norm (norm_nonneg _)
        (by positivity))).trans_eq (by ring)
    have ht4 : ‖⟪y, (dG.evalAt G lam).toEuclideanLin w⟫_ℂ‖ ≤ C_G * K₂ * ε ^ 2 :=
      ((h_op (dG.evalAt G lam) w).trans (mul_le_mul (hdG_bd ε dG hε.le hdGball lam hlam0_mem)
        hw_bd (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have h4 := (norm_add_le
      (⟪y, R₁.toEuclideanLin (x + dx)⟫_ℂ + dlam * ⟪y, (G.derivEval lam).toEuclideanLin w⟫_ℂ +
        ⟪y, R₂.toEuclideanLin (x + dx)⟫_ℂ)
      ⟪y, (dG.evalAt G lam).toEuclideanLin w⟫_ℂ).trans (add_le_add
        ((norm_add_le (⟪y, R₁.toEuclideanLin (x + dx)⟫_ℂ +
            dlam * ⟪y, (G.derivEval lam).toEuclideanLin w⟫_ℂ)
          ⟪y, R₂.toEuclideanLin (x + dx)⟫_ℂ).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    calc _ ≤ _ := h4
      _ ≤ (C₂ * K₁ ^ 2 * (3 / 2) + ‖G.derivEval lam‖ * K₁ * K₂ +
            C_G' * K₁ * (3 / 2) + C_G * K₂) * ε ^ 2 := by linarith
      _ = (C_num / 2) * ε ^ 2 := by rw [hCnum_eq]; ring
  rw [norm_mul] at hLHS_bd
  have hdiv_α : ‖dlam * ⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ +
      ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ ≤ C_num * ε ^ 2 := by
    nlinarith [hα_lb, hLHS_bd, norm_nonneg (dlam * ⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ +
      ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ)]
  have htri : ‖dlam‖ * ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ ≤
      ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ + C_num * ε ^ 2 := by
    have hsub := norm_sub_le (dlam * ⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ +
        ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ) ⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ
    simp only [add_sub_cancel_right, norm_mul] at hsub; linarith
  have hscaled : ‖⟪y, ((ε⁻¹ • dG).evalAt G lam).toEuclideanLin x⟫_ℂ‖ /
      ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ ≤ scondVar S G lam x y := by
    rw [scondVar_def]
    refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
    exact le_csSup (scond_set_nonempty_bddAbove hS.zero_mem G lam hx1 hy1).2
      ⟨ε⁻¹ • dG, hS.smul_pos_mem (inv_pos.mpr hε) hdGS,
        PerturbationTuple.inUnitBall_smul_inv hε hdGball, rfl⟩
  have heval_inv : ‖⟪y, ((ε⁻¹ • dG).evalAt G lam).toEuclideanLin x⟫_ℂ‖ =
      ε⁻¹ * ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ := by
    change ‖⟪y, (((ε⁻¹ : ℝ) : ℂ) • dG).evalAt G lam |>.toEuclideanLin x⟫_ℂ‖ = _
    rw [PerturbationTuple.evalAt_smul, toEuclideanLin_smul, inner_smul_right, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  rw [heval_inv, inv_mul_eq_div, div_div, mul_comm ε _] at hscaled
  have hdiv_all : ‖dlam‖ / ε ≤ ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ /
      (‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ * ε) + C_up * ε := by
    have h1 : (‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ /
          (‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ * ε) + C_up * ε) * ε =
        (‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ + C_num * ε ^ 2) /
          ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := by
      rw [hCup_eq]; field_simp [hε.ne', hdenom_pos.ne']
    rw [div_le_iff₀ hε, h1, le_div_iff₀ hdenom_pos]
    exact htri
  exact hdiv_all.trans (add_le_add hscaled le_rfl)

/-- **First-order variational reduction (Equations (2.5)–(2.7))**: For every real cone
$\mathbb{S}$ (`IsRealCone S`), every simple eigenvalue $\lambda$ (`IsSimpleEigenvalue`), and every
normalized eigentriplet $(\lambda, x, y)$ (`IsEigenTriplet`), the Definition 2.2 implicit
perturbed-eigenvalue limit `scond` equals the normalized variational formula `scondVar`. -/
theorem scond_eq_scondVar {S : Set (PerturbationTuple d m n)} (hS : IsRealCone S)
    (G : RationalMatrixFunction d m n) {lam : ℂ}
    (hsimple : G.IsSimpleEigenvalue lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    scond S G lam x y = scondVar S G lam x y := by
  have ⟨hpole, hx1, hy1, hGx, _⟩ := htrip
  have hdenom_pos : 0 < ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ :=
    norm_pos_iff.mpr (G.inner_derivEval_ne_zero_of_isSimpleEigenvalue hsimple htrip)
  obtain ⟨r₁, hr₁_pos, _, R_G, L_G, C₂, C_G, C_G', hRG0, hLG0, hC₂0, hCG0, hCG'0,
    hG_bd, _, hG_lip, _, hTaylor, hdG_bd, hdG_lip⟩ :=
    exists_local_analytic_bounds G hpole
  obtain ⟨r_det, hr_det_pos, c₁, hc₁_pos, hdet_lb⟩ :=
    det_lower_bound_near_simple_eigenvalue G hsimple
  obtain ⟨σ, hσ_pos, horth_lb⟩ := exists_orth_lower_bound G hsimple htrip
  obtain ⟨L_eqv, hL_eq⟩ := exists_bordered_inv G hsimple htrip
  let δ₀ : ℝ := min r₁ (min r_det (1 / 2))
  have hδ₀_pos : 0 < δ₀ := lt_min hr₁_pos (lt_min hr_det_pos (by norm_num))
  have hlim_eq : ∀ δ ∈ Set.Ioo 0 δ₀,
      Filter.limsup (fun ε ↦ sSup (perturbedEigenSet S G lam x δ ε))
        (nhdsWithin 0 (Set.Ioi 0)) = scondVar S G lam x y := by
    intro δ ⟨hδ_pos, hδ_lt⟩
    have hδ_r₁ : δ ≤ r₁ := hδ_lt.le.trans (min_le_left _ _)
    have hδ_det : δ ≤ r_det := hδ_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_half : δ ≤ 1 / 2 := hδ_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmem_zero : ∀ {ε : ℝ}, 0 < ε → (0 : ℝ) ∈ perturbedEigenSet S G lam x δ ε := by
      intro ε hε
      refine ⟨0, 0, 0, by simp [hδ_pos.le], by simp [hδ_pos.le], hS.zero_mem,
        PerturbationTuple.zero_inBall hε.le, ?_, by simp⟩
      simp [PerturbationTuple.evalAt_zero, hGx]
    have hbdd_univ : ∀ {ε : ℝ}, 0 < ε → BddAbove (perturbedEigenSet S G lam x δ ε) := by
      intro ε hε
      refine ⟨δ / ε, ?_⟩
      rintro r ⟨dlam, _, _, hdlam, _, _, _, _, rfl⟩
      exact div_le_div_of_nonneg_right hdlam hε.le
    obtain ⟨C_up, hC_up0, hupper_ev⟩ :=
      exists_perturbed_root_upper_bound hS G hsimple htrip hδ_pos hδ_r₁ hδ_det hδ_half
        hRG0 hLG0 hC₂0 hCG0 hCG'0 hc₁_pos hσ_pos hG_bd hG_lip hTaylor hdG_bd hdG_lip
        hdet_lb horth_lb
    have hlimsup_le : Filter.limsup (fun ε ↦ sSup (perturbedEigenSet S G lam x δ ε))
        (nhdsWithin 0 (Set.Ioi 0)) ≤ scondVar S G lam x y := by
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      have hev_η : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          sSup (perturbedEigenSet S G lam x δ ε) ≤ scondVar S G lam x y + η / 2 := by
        have hC_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), C_up * ε ≤ η / 2 := by
          have hIoo : Set.Ioo (0 : ℝ) ((η / 2) / (C_up + 1)) ∈
              nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
            Ioo_mem_nhdsGT (div_pos (half_pos hη) (by linarith))
          refine Filter.Eventually.mono hIoo fun ε ⟨_, hε_lt⟩ ↦ ?_
          have h1 := mul_le_mul_of_nonneg_left hε_lt.le hC_up0
          have h2 : C_up * ((η / 2) / (C_up + 1)) ≤ η / 2 := by
            rw [mul_div_assoc', mul_comm C_up (η / 2), ← mul_div_assoc']
            exact mul_le_of_le_one_right (half_pos hη).le
              ((div_le_one (by linarith)).mpr (by linarith))
          exact h1.trans h2
        exact (hupper_ev.and hC_ev).mono fun ε ⟨h1, h2⟩ ↦ by linarith
      have hcob : Filter.IsCoboundedUnder (· ≤ ·) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (fun ε ↦ sSup (perturbedEigenSet S G lam x δ ε)) :=
        Filter.isCoboundedUnder_le_of_eventually_le (x := (0 : ℝ))
          (hf := Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦
            le_csSup (hbdd_univ hε) (hmem_zero hε))
      exact (Filter.limsup_le_of_le hcob hev_η).trans_lt (by linarith)
    have hle_limsup : scondVar S G lam x y ≤
        Filter.limsup (fun ε ↦ sSup (perturbedEigenSet S G lam x δ ε))
          (nhdsWithin 0 (Set.Ioi 0)) := by
      have hbdd_lim : Filter.IsBoundedUnder (· ≤ ·) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (fun ε ↦ sSup (perturbedEigenSet S G lam x δ ε)) := by
        refine Filter.isBoundedUnder_of_eventually_le (a := scondVar S G lam x y + C_up) ?_
        have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT zero_lt_one
        refine (hupper_ev.and hIoo).mono fun ε ⟨h1, ⟨hε_pos, hε_lt⟩⟩ ↦ ?_
        have h2 : C_up * ε ≤ C_up := by nlinarith
        linarith
      rw [scondVar_def, div_le_iff₀ hdenom_pos]
      have hne_set := (scond_set_nonempty_bddAbove hS.zero_mem G lam hx1 hy1).1
      refine csSup_le hne_set ?_
      rintro r ⟨dG, hdGS, hdG_unit, rfl⟩
      rw [← div_le_iff₀ hdenom_pos]
      obtain ⟨C_low, hC_low0, ε₀, hε₀_pos, hroot⟩ :=
        exists_perturbed_root_lower_bound G hsimple htrip hδ_pos hδ_r₁ hδ_half
          hC₂0 hCG0 hCG'0 hTaylor hdG_bd hdG_lip L_eqv hL_eq dG hdG_unit
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      have hev_lb : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ /
            ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ - η / 2 ≤
            sSup (perturbedEigenSet S G lam x δ ε) := by
        have hIoo : Set.Ioo (0 : ℝ) (min ε₀ ((η / 2) / (C_low + 1))) ∈
            nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          Ioo_mem_nhdsGT (lt_min hε₀_pos (div_pos (half_pos hη) (by linarith)))
        refine Filter.Eventually.mono hIoo fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_
        have hε_mem : ε ∈ Set.Ioo 0 ε₀ := ⟨hε_pos, hε_lt.trans_le (min_le_left _ _)⟩
        obtain ⟨dlam, dx, hdlam_δ, hdx_δ, hGeq, hlow⟩ := hroot ε hε_mem
        have hmem_set : ‖dlam‖ / ε ∈ perturbedEigenSet S G lam x δ ε :=
          ⟨dlam, dx, ε • dG, hdlam_δ, hdx_δ, hS.smul_pos_mem hε_pos hdGS,
            PerturbationTuple.inBall_smul hε_pos.le hdG_unit, hGeq, rfl⟩
        have hC_eta : C_low * ε ≤ η / 2 := by
          have h1 := mul_le_mul_of_nonneg_left (hε_lt.le.trans (min_le_right _ _)) hC_low0
          rw [mul_div_assoc', mul_comm C_low (η / 2), ← mul_div_assoc'] at h1
          exact h1.trans (mul_le_of_le_one_right (half_pos hη).le
            ((div_le_one (by linarith)).mpr (by linarith)))
        exact (by linarith : _ ≤ ‖dlam‖ / ε).trans (le_csSup (hbdd_univ hε_pos) hmem_set)
      linarith [Filter.le_limsup_of_frequently_le hev_lb.frequently hbdd_lim]
    exact le_antisymm hlimsup_le hle_limsup
  have hev_const : (fun δ ↦ Filter.limsup (fun ε ↦ sSup (perturbedEigenSet S G lam x δ ε))
      (nhdsWithin 0 (Set.Ioi 0))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun _ ↦ scondVar S G lam x y :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT hδ₀_pos) hlim_eq
  rw [scond_def]
  exact (tendsto_const_nhds.congr' hev_const.symm).liminf_eq

theorem scond_le_ucond {S : Set (PerturbationTuple d m n)} (hS : IsRealCone S)
    (G : RationalMatrixFunction d m n) {lam : ℂ} (hsimple : G.IsSimpleEigenvalue lam)
    {x y : EuclideanSpace ℂ (Fin n)} (htrip : G.IsEigenTriplet lam x y) :
    scond S G lam x y ≤ ucond G lam x y := by
  rw [scond_eq_scondVar hS G hsimple htrip, ucond_def,
    scond_eq_scondVar univ_isRealCone G hsimple htrip]
  exact scondVar_le_ucondVar hS.zero_mem G lam htrip.2.1 htrip.2.2.1

/-- **Theorem 2.3**: Explicit formula for the unstructured eigenvalue
condition number:
$$\kappa(\lambda, G) = \frac{\sum_{k=0}^d |\lambda|^k + \sum_{j=1}^m |w_j(\lambda)|}
{|y^* G'(\lambda) x|}.$$ -/
theorem ucond_eq (G : RationalMatrixFunction d m n) {lam : ℂ}
    (hsimple : G.IsSimpleEigenvalue lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) :
    ucond G lam x y =
      unstrWeightSum G lam / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := by
  rw [ucond_def, scond_eq_scondVar univ_isRealCone G hsimple htrip, ucondVar_eq G htrip]

theorem ucond_pos (G : RationalMatrixFunction d m n) {lam : ℂ}
    (hsimple : G.IsSimpleEigenvalue lam) {x y : EuclideanSpace ℂ (Fin n)}
    (htrip : G.IsEigenTriplet lam x y) : 0 < ucond G lam x y := by
  rw [ucond_eq G hsimple htrip]
  exact div_pos (unstrWeightSum_pos G lam)
    (norm_pos_iff.mpr (G.inner_derivEval_ne_zero_of_isSimpleEigenvalue hsimple htrip))

end ImplicitReduction

end Papers.arxiv_2509_21101
