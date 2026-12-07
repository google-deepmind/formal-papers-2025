module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruifen Ma, Yanjing Sun, Xiaofei Qi,
   "Several kinds of Gaussian quantum channels related to Einstein-Podolsky-Rosen steering",
   arXiv:2511.05003 (v2), https://arxiv.org/abs/2511.05003. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05003.SteeringDefs

/-!
# Source Discrepancies, Counterexamples, and Sharp Repairs (`arXiv:2511.05003v2`)

This module records compiling genuine-carrier counterexamples and sharp repairs for three
discrepancies in Ruifen Ma, Yanjing Sun, and Xiaofei Qi, *"Several kinds of Gaussian quantum
channels related to Einstein-Podolsky-Rosen steering"*, `arXiv:2511.05003v2`:

1. **Theorem 8 (`\label{TH300}`, Eq. `\eqref{N51}`, Section IV & Appendix) and Section II.C
   strict inclusion**: `erratumChannel1` on `Fin 1 ⊕ Fin 1` ($K = \begin{pmatrix} 0_2 & 0_2 \\
   I_2 & 0_2 \end{pmatrix}$, $M = I_2 \oplus 0_2$) is $A \to B$ steering-annihilating (hence
   maximal $A \to B$ unsteerable), yet violates Eq. (11) (`erratumChannel1_not_eq_N51`) and lies
   outside $\mathcal{GC}^{(1,1)}_{\mathcal{US}(A \to B)}$
   (`erratumChannel1_not_mem_unsteerableABChannels`), and `erratumChannel1MN` generalizes this
   separation to arbitrary $m \ge 1, n \ge 1$
   (`unsteerableABChannels_ssubset_maxUnsteerableABChannels`).
2. **Section II.A, Eq. (2) (`\label{standard}`)**: $a, b \ge 1$, $ab - c^2 \ge 1$,
   $ab - d^2 \ge 1$ are necessary but insufficient for $\Gamma(a,b,c,d) + i\Omega_2 \ge 0$
   (`stdBipartiteCov_counterexample` at $(2,2,5/3,5/3)$); `stdBipartiteCov_uncertainty_iff` proves
   the sharp Simon–Mukunda–Dutta characterization.
3. **Theorem 7 (`\label{TH4}`, Condition (2) unquantified $r \in \mathbb{R}$, Section III)**:
   for every fixed $r \in \mathbb{R}$, `erratumChannel3 r` ($K = I_2$,
   $M = (1 - \frac{1}{2\cosh(2r)})I_2$) satisfies `IsUnsteerableBA (choiSqueezedState _ r)` yet
   violates Condition (3) and fails to be Gaussian steering-breaking
   (`erratumChannel3_not_isSteeringBreaking`).
-/

namespace Papers.arxiv_2511_05003

open QuantumInformation
open scoped Matrix ComplexOrder

public section

/-! ### Private Phase-Space Coordinate Helpers -/

private lemma norm_skew_quadForm {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} (hB : Bᵀ = -B)
    (w : ι → ℂ) :
    ‖star w ⬝ᵥ B.map Complex.ofReal *ᵥ w‖ =
      2 * |(fun i ↦ (w i).re) ⬝ᵥ B *ᵥ (fun i ↦ (w i).im)| := by
  rw [dotProduct_mulVec_skew_complex hB, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]

private lemma one_le_cosh (x : ℝ) : 1 ≤ Real.cosh x := by
  nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x, sq_nonneg (Real.sinh x)]

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have hexp : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma sympForm_two_quadForm (u v : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    u ⬝ᵥ sympForm (Fin 1 ⊕ Fin 1) *ᵥ v =
      u (Sum.inl 0, 0) * v (Sum.inl 0, 1) - u (Sum.inl 0, 1) * v (Sum.inl 0, 0) +
        (u (Sum.inr 0, 0) * v (Sum.inr 0, 1) - u (Sum.inr 0, 1) * v (Sum.inr 0, 0)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, sympForm_apply, omegaBlock_apply]
  norm_num; ring

private lemma partSympAB_two_quadForm (u v : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    u ⬝ᵥ partSympAB (Fin 1) (Fin 1) *ᵥ v =
      u (Sum.inr 0, 0) * v (Sum.inr 0, 1) - u (Sum.inr 0, 1) * v (Sum.inr 0, 0) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, partSympAB_apply, omegaBlock_apply]
  norm_num; ring

private lemma partSympBA_two_quadForm (u v : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    u ⬝ᵥ partSympBA (Fin 1) (Fin 1) *ᵥ v =
      u (Sum.inl 0, 0) * v (Sum.inl 0, 1) - u (Sum.inl 0, 1) * v (Sum.inl 0, 0) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, partSympBA_apply, omegaBlock_apply]
  norm_num; ring

private lemma sympForm_one_quadForm (u v : Fin 1 × Fin 2 → ℝ) :
    u ⬝ᵥ sympForm (Fin 1) *ᵥ v = u (0, 0) * v (0, 1) - u (0, 1) * v (0, 0) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
    Fin.isValue, sympForm_apply, omegaBlock_apply]
  norm_num; ring

/-! ### Discrepancy 1: Theorem 8 (`\label{TH300}`) Counterexample & Section II.C Strict Inclusion -/

private def erratum1Lin : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ :=
  Matrix.of fun p q ↦ match p.1, q.1 with
    | Sum.inr _, Sum.inl _ => if p.2 = q.2 then 1 else 0
    | _, _ => 0

private def erratum1Noise : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ :=
  Matrix.of fun p q ↦ match p.1, q.1 with
    | Sum.inl _, Sum.inl _ => if p.2 = q.2 then 1 else 0
    | _, _ => 0

private lemma erratum1Lin_mul_sympForm :
    erratum1Lin * sympForm (Fin 1 ⊕ Fin 1) * erratum1Linᵀ = partSympAB (Fin 1) (Fin 1) := by
  ext ⟨p1, a⟩ ⟨q1, b⟩
  rcases p1 with i | i <;> rcases q1 with j | j
  · simp [erratum1Lin, Matrix.mul_apply]
  · simp [erratum1Lin, Matrix.mul_apply]
  · simp [erratum1Lin, Matrix.mul_apply, Function.swap]
  · fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;>
      simp [erratum1Lin, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Fin.sum_univ_two, Function.swap]

private lemma erratum1Noise_quadForm (u : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    u ⬝ᵥ erratum1Noise *ᵥ u = u (Sum.inl 0, 0) ^ 2 + u (Sum.inl 0, 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, erratum1Noise, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue]
  norm_num; ring

/-- Counterexample channel $\phi_1(K, M, 0) \in \mathcal{GC}^{(1,1)}$ refuting necessity in
Theorem 8 (`\label{TH300}`, Eq. `\eqref{N51}`): $K = \begin{pmatrix} 0_2 & 0_2 \\ I_2 & 0_2
\end{pmatrix}$ transfers mode $A$ to mode $B$, while $M = I_2 \oplus 0_2$ supplies quantum noise on
$A$ so that $M + i\Omega_2 - i K \Omega_2 K^{\mathrm{T}} = I_2 \oplus 0_2 + i(\Omega_1 \oplus
0_2) \ge 0$. -/
def erratumChannel1 : GaussianChannel (Fin 1 ⊕ Fin 1) where
  lin := erratum1Lin
  noise := erratum1Noise
  disp := 0
  isSymm := by
    ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases a <;> fin_cases b <;> simp [erratum1Noise]
  completePos := by
    have hsymm : erratum1Noise.IsSymm := by
      ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases a <;> fin_cases b <;> simp [erratum1Noise]
    have hsub : sympForm (Fin 1 ⊕ Fin 1) -
        erratum1Lin * sympForm (Fin 1 ⊕ Fin 1) * erratum1Linᵀ = partSympBA (Fin 1) (Fin 1) := by
      rw [erratum1Lin_mul_sympForm, ← partSympBA_add_partSympAB (Fin 1) (Fin 1),
        add_sub_cancel_right]
    rw [hsub, posSemidef_ofReal_add_I_smul_iff hsymm (partSympBA_transpose (Fin 1) (Fin 1))]
    intro w
    set x0 := (w (Sum.inl 0, 0)).re; set y0 := (w (Sum.inl 0, 0)).im
    set x1 := (w (Sum.inl 0, 1)).re; set y1 := (w (Sum.inl 0, 1)).im
    rw [norm_skew_quadForm (partSympBA_transpose (Fin 1) (Fin 1)), partSympBA_two_quadForm,
      re_dotProduct_mulVec_ofReal, erratum1Noise_quadForm, erratum1Noise_quadForm]
    change 2 * |x0 * y1 - x1 * y0| ≤ x0 ^ 2 + x1 ^ 2 + (y0 ^ 2 + y1 ^ 2)
    rcases abs_choice (x0 * y1 - x1 * y0) with h | h <;> rw [h]
    · nlinarith [sq_nonneg (x0 - y1), sq_nonneg (x1 + y0)]
    · nlinarith [sq_nonneg (x0 + y1), sq_nonneg (x1 - y0)]

@[simp]
theorem erratumChannel1_lin_apply (p q : (Fin 1 ⊕ Fin 1) × Fin 2) :
    erratumChannel1.lin p q =
      match p.1, q.1 with
      | Sum.inr _, Sum.inl _ => if p.2 = q.2 then 1 else 0
      | _, _ => 0 := by rfl

@[simp]
theorem erratumChannel1_noise_apply (p q : (Fin 1 ⊕ Fin 1) × Fin 2) :
    erratumChannel1.noise p q =
      match p.1, q.1 with
      | Sum.inl _, Sum.inl _ => if p.2 = q.2 then 1 else 0
      | _, _ => 0 := by rfl

@[simp]
theorem erratumChannel1_disp : erratumChannel1.disp = 0 := by rfl

private lemma erratumChannel1_lin_eq : erratumChannel1.lin = erratum1Lin := by rfl
private lemma erratumChannel1_noise_eq : erratumChannel1.noise = erratum1Noise := by rfl

private lemma erratumChannel1_lin_mul_partSympAB :
    erratumChannel1.lin * partSympAB (Fin 1) (Fin 1) * erratumChannel1.linᵀ = 0 := by
  ext ⟨p1, a⟩ ⟨q1, b⟩
  rcases p1 with i | i <;> rcases q1 with j | j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

/-- `erratumChannel1` maps every bipartite Gaussian state into $\mathcal{GS}^{(1,1)}_{\mathcal{US}
(A \to B)}$, so it is $A \to B$ Gaussian steering-annihilating. -/
theorem erratumChannel1_mem_steeringAnnihilatingAB :
    erratumChannel1 ∈ steeringAnnihilatingABChannels 1 1 := by
  rw [mem_steeringAnnihilatingABChannels_iff, isSteeringAnnihilatingAB_def]
  intro ρ
  rw [isUnsteerableAB_iff_quadForm]
  intro w
  have hρ := (posSemidef_ofReal_add_I_smul_iff ρ.isSymm (sympForm_transpose (Fin 1 ⊕ Fin 1))).mp
    ρ.uncertainty (erratumChannel1.linᵀ.map Complex.ofReal *ᵥ w)
  have hsymp : star w ⬝ᵥ (partSympAB (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w =
      star (erratumChannel1.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ
        (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ
        (erratumChannel1.linᵀ.map Complex.ofReal *ᵥ w) := by
    rw [← quadForm_mul_transpose, erratumChannel1_lin_eq, erratum1Lin_mul_sympForm]
  have hcov : (star w ⬝ᵥ (erratumChannel1.apply ρ).cov.map Complex.ofReal *ᵥ w).re =
      (star (erratumChannel1.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ
        (erratumChannel1.linᵀ.map Complex.ofReal *ᵥ w)).re +
      (star w ⬝ᵥ erratumChannel1.noise.map Complex.ofReal *ᵥ w).re := by
    have hmap : (erratumChannel1.apply ρ).cov.map Complex.ofReal =
        (erratumChannel1.lin * ρ.cov * erratumChannel1.linᵀ).map Complex.ofReal +
          erratumChannel1.noise.map Complex.ofReal := by
      ext p q; simp [GaussianChannel.apply_cov]
    rw [hmap, Matrix.add_mulVec, dotProduct_add, Complex.add_re, quadForm_mul_transpose]
  have hm : 0 ≤ (star w ⬝ᵥ erratumChannel1.noise.map Complex.ofReal *ᵥ w).re := by
    rw [re_dotProduct_mulVec_ofReal, erratumChannel1_noise_eq, erratum1Noise_quadForm,
      erratum1Noise_quadForm]
    positivity
  rw [hsymp, hcov]; linarith

/-- Consequently, `erratumChannel1` is maximal $A \to B$ Gaussian unsteerable. -/
theorem erratumChannel1_mem_maxUnsteerableAB :
    erratumChannel1 ∈ maxUnsteerableABChannels 1 1 := by
  have h := erratumChannel1_mem_steeringAnnihilatingAB
  rw [mem_steeringAnnihilatingABChannels_iff, isSteeringAnnihilatingAB_def] at h
  rw [mem_maxUnsteerableABChannels_iff, isMaxUnsteerableChannelAB_def]
  exact fun ρ _ ↦ h ρ

/-- However, `erratumChannel1` violates Eq. `\eqref{N51}` of Theorem 8 (`\label{TH300}`) at
$\mathbf{w} = (0, 0, 1, i)^{\mathrm{T}}$, where the left-hand side equals $2$ while the right-hand
side vanishes. -/
theorem erratumChannel1_not_eq_N51 :
    ¬ (∀ w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ,
      ‖star w ⬝ᵥ (partSympAB (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w‖ ≤
        (star w ⬝ᵥ erratumChannel1.noise.map Complex.ofReal *ᵥ w).re +
          ‖star w ⬝ᵥ (erratumChannel1.lin * partSympAB (Fin 1) (Fin 1) *
            erratumChannel1.linᵀ).map Complex.ofReal *ᵥ w‖) := by
  intro h
  let w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun p ↦ match p.1 with
    | Sum.inl _ => 0
    | Sum.inr _ => if p.2 = 0 then 1 else Complex.I
  have hw := h w
  have hlhs : ‖star w ⬝ᵥ (partSympAB (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w‖ = 2 := by
    rw [norm_skew_quadForm (partSympAB_transpose (Fin 1) (Fin 1)), partSympAB_two_quadForm]
    simp [w]
  have hnoise : (star w ⬝ᵥ erratumChannel1.noise.map Complex.ofReal *ᵥ w).re = 0 := by
    rw [re_dotProduct_mulVec_ofReal, erratumChannel1_noise_eq, erratum1Noise_quadForm,
      erratum1Noise_quadForm]
    simp [w]
  have hconj : ‖star w ⬝ᵥ (erratumChannel1.lin * partSympAB (Fin 1) (Fin 1) *
      erratumChannel1.linᵀ).map Complex.ofReal *ᵥ w‖ = 0 := by
    rw [erratumChannel1_lin_mul_partSympAB]
    have hz : (0 : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ).map
        Complex.ofReal = 0 := by ext p q; simp
    simp [hz]
  rw [hlhs, hnoise, hconj] at hw; norm_num at hw

/-- `erratumChannel1` does not belong to $\mathcal{GC}^{(1,1)}_{\mathcal{US}(A \to B)}$. -/
theorem erratumChannel1_not_mem_unsteerableABChannels :
    erratumChannel1 ∉ unsteerableABChannels 1 1 := by
  intro h
  rw [mem_unsteerableABChannels_iff, isUnsteerableChannelAB_def] at h
  have hskew : (partSympAB (Fin 1) (Fin 1) -
      erratumChannel1.lin * partSympAB (Fin 1) (Fin 1) * erratumChannel1.linᵀ)ᵀ =
      -(partSympAB (Fin 1) (Fin 1) -
        erratumChannel1.lin * partSympAB (Fin 1) (Fin 1) * erratumChannel1.linᵀ) :=
    skew_sub_conj (partSympAB_transpose (Fin 1) (Fin 1)) erratumChannel1.lin
  have hq := (posSemidef_ofReal_add_I_smul_iff erratumChannel1.isSymm hskew).mp h
  apply erratumChannel1_not_eq_N51
  intro w
  have hw := hq w
  rw [erratumChannel1_lin_mul_partSympAB, sub_zero] at hw
  exact le_trans hw (le_add_of_nonneg_right (norm_nonneg _))

private def erratum1MNLin (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Matrix ((Fin m ⊕ Fin n) × Fin 2) ((Fin m ⊕ Fin n) × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = Sum.inr ⟨0, hn⟩ ∧ q.1 = Sum.inl ⟨0, hm⟩ ∧ p.2 = q.2 then 1 else 0

private def erratum1MNNoise (m n : ℕ) (hn : 1 ≤ n) :
    Matrix ((Fin m ⊕ Fin n) × Fin 2) ((Fin m ⊕ Fin n) × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p = q ∧ p.1 ≠ Sum.inr ⟨0, hn⟩ then 1 else 0

private lemma erratum1MNNoise_isSymm (m n : ℕ) (hn : 1 ≤ n) :
    (erratum1MNNoise m n hn).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, erratum1MNNoise, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 ⟨h1.1.symm, fun hp ↦ h1.2 (h1.1 ▸ hp)⟩
  · exfalso; exact h1 ⟨h2.1.symm, fun hq ↦ h2.2 (h2.1 ▸ hq)⟩
  · rfl

private lemma erratum1MNNoise_quadForm (m n : ℕ) (hn : 1 ≤ n)
    (u : (Fin m ⊕ Fin n) × Fin 2 → ℝ) :
    u ⬝ᵥ erratum1MNNoise m n hn *ᵥ u = ∑ p1 : Fin m ⊕ Fin n,
      if p1 = Sum.inr ⟨0, hn⟩ then 0 else u (p1, 0) ^ 2 + u (p1, 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, erratum1MNNoise,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun p1 _ ↦ ?_
  by_cases hp : p1 = Sum.inr ⟨0, hn⟩
  · subst hp; simp
  · simp only [hp, ne_eq, not_false_eq_true, and_true, Prod.mk.injEq]
    rw [Finset.sum_eq_single p1, Finset.sum_eq_single p1]
    · simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, true_and,
        zero_mul, add_zero, zero_add, one_mul, sq]
    · intro q1 _ hq1; simp [hq1.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro q1 _ hq1; simp [hq1.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma erratum1MNLin_mul_sympForm (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    erratum1MNLin m n hm hn * sympForm (Fin m ⊕ Fin n) * (erratum1MNLin m n hm hn)ᵀ =
      Matrix.of fun p q ↦
        if p.1 = Sum.inr ⟨0, hn⟩ ∧ q.1 = Sum.inr ⟨0, hn⟩ then omegaBlock p.2 q.2 else 0 := by
  ext ⟨p1, a⟩ ⟨q1, b⟩
  by_cases hp : p1 = Sum.inr ⟨0, hn⟩
  · by_cases hq : q1 = Sum.inr ⟨0, hn⟩
    · subst hp hq
      have h1 : ∀ y : Fin m ⊕ Fin n, ∀ c : Fin 2,
          (∑ x : Fin m ⊕ Fin n, ∑ d : Fin 2,
            erratum1MNLin m n hm hn (Sum.inr ⟨0, hn⟩, a) (x, d) *
              sympForm (Fin m ⊕ Fin n) (x, d) (y, c)) =
          sympForm (Fin m ⊕ Fin n) (Sum.inl ⟨0, hm⟩, a) (y, c) := by
        intro y c
        rw [Finset.sum_eq_single (Sum.inl ⟨0, hm⟩)]
        · rw [Finset.sum_eq_single a]
          · simp only [erratum1MNLin, Matrix.of_apply, ↓reduceIte, and_self, one_mul]
          · intro d _ hd
            have hne : a ≠ d := hd.symm
            simp only [erratum1MNLin, Matrix.of_apply, hne, and_false, ↓reduceIte, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx
          have hne : x ≠ Sum.inl ⟨0, hm⟩ := hx
          rw [Finset.sum_eq_zero]
          intro d _; simp only [erratum1MNLin, Matrix.of_apply, hne, false_and, and_false,
            ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
      simp_rw [h1]
      rw [Finset.sum_eq_single (Sum.inl ⟨0, hm⟩)]
      · rw [Finset.sum_eq_single b]
        · simp only [erratum1MNLin, Matrix.of_apply, ↓reduceIte, and_self, mul_one,
            sympForm_apply]
        · intro c _ hc
          have hne : b ≠ c := hc.symm
          simp only [erratum1MNLin, Matrix.of_apply, hne, and_false, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy
        have hne : y ≠ Sum.inl ⟨0, hm⟩ := hy
        rw [Finset.sum_eq_zero]
        intro c _; simp only [erratum1MNLin, Matrix.of_apply, hne, false_and, and_false,
          ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [erratum1MNLin, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
        hq, ↓reduceIte, false_and, and_false, mul_zero, Finset.sum_const_zero]
  · simp only [erratum1MNLin, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      hp, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]

/-- Counterexample channel $\phi_{1,m,n}(K, M, 0) \in \mathcal{GC}^{(m,n)}$ generalizing
`erratumChannel1` to arbitrary $m \ge 1, n \ge 1$: $K$ routes Alice's mode $0$ to Bob's mode $0$
(annihilating all other modes), while $M$ supplies vacuum noise $I_2$ on every output mode except
Bob's mode $0$. -/
def erratumChannel1MN (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : GaussianChannel (Fin m ⊕ Fin n) where
  lin := erratum1MNLin m n hm hn
  noise := erratum1MNNoise m n hn
  disp := 0
  isSymm := erratum1MNNoise_isSymm m n hn
  completePos := by
    let B : Matrix ((Fin m ⊕ Fin n) × Fin 2) ((Fin m ⊕ Fin n) × Fin 2) ℝ :=
      Matrix.of fun p q ↦
        if p.1 = q.1 ∧ p.1 ≠ Sum.inr ⟨0, hn⟩ then omegaBlock p.2 q.2 else 0
    have hsub : sympForm (Fin m ⊕ Fin n) -
        erratum1MNLin m n hm hn * sympForm (Fin m ⊕ Fin n) * (erratum1MNLin m n hm hn)ᵀ = B := by
      rw [erratum1MNLin_mul_sympForm]; ext ⟨p1, a⟩ ⟨q1, b⟩
      by_cases hp : p1 = Sum.inr ⟨0, hn⟩
      · by_cases hq : q1 = Sum.inr ⟨0, hn⟩
        · subst hp hq; simp [B, sympForm_apply]
        · have hne : (Sum.inr ⟨0, hn⟩ : Fin m ⊕ Fin n) ≠ q1 := fun h ↦ hq h.symm
          simp only [Matrix.sub_apply, sympForm_apply, hp, hq, hne, ↓reduceIte,
            Matrix.of_apply, and_false, sub_zero, B, false_and]
      · simp [B, sympForm_apply, hp]
    have hB_skew : Bᵀ = -B := by
      ext ⟨p1, a⟩ ⟨q1, b⟩
      simp only [Matrix.transpose_apply, Matrix.neg_apply, B, Matrix.of_apply]
      split_ifs with h1 h2 h2
      · simpa using congr_fun₂ omegaBlock_transpose a b
      · exfalso; apply h2; exact ⟨h1.1.symm, fun hq ↦ h1.2 (h1.1 ▸ hq)⟩
      · exfalso; apply h1; exact ⟨h2.1.symm, fun hp ↦ h2.2 (h2.1 ▸ hp)⟩
      · simp
    rw [hsub, posSemidef_ofReal_add_I_smul_iff (erratum1MNNoise_isSymm m n hn) hB_skew]
    intro w
    have hre : (star w ⬝ᵥ (erratum1MNNoise m n hn).map Complex.ofReal *ᵥ w).re =
        ∑ p1 : Fin m ⊕ Fin n, if p1 = Sum.inr ⟨0, hn⟩ then 0 else
          ((w (p1, 0)).re ^ 2 + (w (p1, 0)).im ^ 2 +
            (w (p1, 1)).re ^ 2 + (w (p1, 1)).im ^ 2) := by
      rw [re_dotProduct_mulVec_ofReal, erratum1MNNoise_quadForm, erratum1MNNoise_quadForm,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p1 _ ↦ ?_
      split_ifs <;> ring
    have hskew_term : ‖star w ⬝ᵥ B.map Complex.ofReal *ᵥ w‖ ≤
        ∑ p1 : Fin m ⊕ Fin n, if p1 = Sum.inr ⟨0, hn⟩ then 0 else
          2 * |(w (p1, 0)).re * (w (p1, 1)).im - (w (p1, 1)).re * (w (p1, 0)).im| := by
      rw [norm_skew_quadForm hB_skew]
      have hdot : (fun i ↦ (w i).re) ⬝ᵥ B *ᵥ (fun i ↦ (w i).im) =
          ∑ p1 : Fin m ⊕ Fin n, if p1 = Sum.inr ⟨0, hn⟩ then 0 else
            ((w (p1, 0)).re * (w (p1, 1)).im - (w (p1, 1)).re * (w (p1, 0)).im) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, B,
          Matrix.of_apply]
        refine Finset.sum_congr rfl fun p1 _ ↦ ?_
        by_cases hp : p1 = Sum.inr ⟨0, hn⟩
        · subst hp; simp
        · simp only [hp, ne_eq, not_false_eq_true, and_true]
          rw [Finset.sum_eq_single p1, Finset.sum_eq_single p1]
          · simp [omegaBlock_apply]; ring
          · intro q1 _ hq1; simp [hq1.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro q1 _ hq1; simp [hq1.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdot]
      calc 2 * |∑ p1 : Fin m ⊕ Fin n, if p1 = Sum.inr ⟨0, hn⟩ then 0 else
              ((w (p1, 0)).re * (w (p1, 1)).im - (w (p1, 1)).re * (w (p1, 0)).im)|
          ≤ 2 * ∑ p1 : Fin m ⊕ Fin n, |if p1 = Sum.inr ⟨0, hn⟩ then (0 : ℝ) else
              ((w (p1, 0)).re * (w (p1, 1)).im - (w (p1, 1)).re * (w (p1, 0)).im)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ = ∑ p1 : Fin m ⊕ Fin n, if p1 = Sum.inr ⟨0, hn⟩ then 0 else
              2 * |(w (p1, 0)).re * (w (p1, 1)).im - (w (p1, 1)).re * (w (p1, 0)).im| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p1 _ ↦ ?_
            split_ifs <;> simp
    refine hskew_term.trans (hre ▸ Finset.sum_le_sum fun p1 _ ↦ ?_)
    split_ifs
    · exact le_rfl
    · rcases abs_choice ((w (p1, 0)).re * (w (p1, 1)).im - (w (p1, 1)).re * (w (p1, 0)).im) with
        h | h <;> rw [h]
      · nlinarith [sq_nonneg ((w (p1, 0)).re - (w (p1, 1)).im),
          sq_nonneg ((w (p1, 1)).re + (w (p1, 0)).im)]
      · nlinarith [sq_nonneg ((w (p1, 0)).re + (w (p1, 1)).im),
          sq_nonneg ((w (p1, 1)).re - (w (p1, 0)).im)]

@[simp]
theorem erratumChannel1MN_lin_apply (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p q : (Fin m ⊕ Fin n) × Fin 2) :
    (erratumChannel1MN m n hm hn).lin p q =
      if p.1 = Sum.inr ⟨0, hn⟩ ∧ q.1 = Sum.inl ⟨0, hm⟩ ∧ p.2 = q.2 then 1 else 0 := by rfl

@[simp]
theorem erratumChannel1MN_noise_apply (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p q : (Fin m ⊕ Fin n) × Fin 2) :
    (erratumChannel1MN m n hm hn).noise p q =
      if p = q ∧ p.1 ≠ Sum.inr ⟨0, hn⟩ then 1 else 0 := by rfl

@[simp]
theorem erratumChannel1MN_disp (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (erratumChannel1MN m n hm hn).disp = 0 := by rfl

private lemma erratumChannel1MN_lin_eq (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (erratumChannel1MN m n hm hn).lin = erratum1MNLin m n hm hn := by rfl

private lemma erratumChannel1MN_noise_eq (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (erratumChannel1MN m n hm hn).noise = erratum1MNNoise m n hn := by rfl

private lemma erratumChannel1MN_lin_mul_partSympAB (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (erratumChannel1MN m n hm hn).lin * partSympAB (Fin m) (Fin n) *
        (erratumChannel1MN m n hm hn).linᵀ = 0 := by
  ext ⟨p1, a⟩ ⟨q1, b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

/-- `erratumChannel1MN m n hm hn` is maximal $A \to B$ Gaussian unsteerable for all
$m \ge 1, n \ge 1$. -/
theorem erratumChannel1MN_mem_maxUnsteerableAB (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    erratumChannel1MN m n hm hn ∈ maxUnsteerableABChannels m n := by
  rw [mem_maxUnsteerableABChannels_iff, isMaxUnsteerableChannelAB_def]
  intro ρ _
  rw [isUnsteerableAB_iff_quadForm]
  intro w
  let φ := erratumChannel1MN m n hm hn
  have hρ := (posSemidef_ofReal_add_I_smul_iff ρ.isSymm (sympForm_transpose (Fin m ⊕ Fin n))).mp
    ρ.uncertainty (φ.linᵀ.map Complex.ofReal *ᵥ w)
  have hmap : (φ.apply ρ).cov.map Complex.ofReal =
      (φ.lin * ρ.cov * φ.linᵀ).map Complex.ofReal + φ.noise.map Complex.ofReal := by
    ext p q; simp [GaussianChannel.apply_cov]
  have hcov : (star w ⬝ᵥ (φ.apply ρ).cov.map Complex.ofReal *ᵥ w).re =
      (star (φ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ
        (φ.linᵀ.map Complex.ofReal *ᵥ w)).re +
      (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re := by
    rw [hmap, Matrix.add_mulVec, dotProduct_add, Complex.add_re, quadForm_mul_transpose]
  have hsymp_split : partSympAB (Fin m) (Fin n) =
      φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ +
        (partSympAB (Fin m) (Fin n) - φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ) :=
    (add_sub_cancel _ _).symm
  have hskew_diff : (partSympAB (Fin m) (Fin n) - φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ)ᵀ =
      -(partSympAB (Fin m) (Fin n) - φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ) := by
    rw [Matrix.transpose_sub, partSympAB_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_mul, sympForm_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have hdiff_le : ‖star w ⬝ᵥ (partSympAB (Fin m) (Fin n) -
        φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ).map Complex.ofReal *ᵥ w‖ ≤
      (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re := by
    rw [norm_skew_quadForm hskew_diff, re_dotProduct_mulVec_ofReal,
      show φ.noise = erratum1MNNoise m n hn from erratumChannel1MN_noise_eq m n hm hn,
      erratum1MNNoise_quadForm, erratum1MNNoise_quadForm, ← Finset.sum_add_distrib]
    have hdiff_eq : partSympAB (Fin m) (Fin n) - φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ =
        Matrix.of fun p q ↦
          match p.1, q.1 with
          | Sum.inr j₁, Sum.inr j₂ =>
              if j₁ = j₂ ∧ j₁ ≠ ⟨0, hn⟩ then omegaBlock p.2 q.2 else 0
          | _, _ => 0 := by
      rw [show φ.lin = erratum1MNLin m n hm hn from erratumChannel1MN_lin_eq m n hm hn,
        erratum1MNLin_mul_sympForm]
      ext ⟨p1, a⟩ ⟨q1, b⟩
      rcases p1 with i | j₁ <;> rcases q1 with k | j₂ <;> simp only [Matrix.sub_apply,
        partSympAB_apply, Matrix.of_apply, Sum.inr.injEq]
      · simp
      · simp
      · simp
      · by_cases h1 : j₁ = ⟨0, hn⟩ <;> by_cases h2 : j₂ = ⟨0, hn⟩ <;>
          simp [h1, h2, eq_comm]
    have hdot_eq : (fun i ↦ (w i).re) ⬝ᵥ (partSympAB (Fin m) (Fin n) -
          φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ) *ᵥ (fun i ↦ (w i).im) =
        ∑ j : Fin n, if j = ⟨0, hn⟩ then 0 else
          ((w (Sum.inr j, 0)).re * (w (Sum.inr j, 1)).im -
            (w (Sum.inr j, 1)).re * (w (Sum.inr j, 0)).im) := by
      rw [hdiff_eq]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Matrix.of_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, Fin.sum_univ_two]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      by_cases hj : j₁ = ⟨0, hn⟩
      · subst hj; simp
      · simp only [hj, ne_eq, not_false_eq_true, and_true]
        rw [Finset.sum_eq_single j₁, Finset.sum_eq_single j₁]
        · simp [omegaBlock_apply]; ring
        · intro j₂ _ hj2; simp [hj2.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro j₂ _ hj2; simp [hj2.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdot_eq]
    have hre_split : (∑ p1 : Fin m ⊕ Fin n,
          ((if p1 = Sum.inr ⟨0, hn⟩ then 0 else (w (p1, 0)).re ^ 2 + (w (p1, 1)).re ^ 2) +
            (if p1 = Sum.inr ⟨0, hn⟩ then 0 else (w (p1, 0)).im ^ 2 + (w (p1, 1)).im ^ 2))) =
        (∑ i : Fin m, ((w (Sum.inl i, 0)).re ^ 2 + (w (Sum.inl i, 0)).im ^ 2 +
          (w (Sum.inl i, 1)).re ^ 2 + (w (Sum.inl i, 1)).im ^ 2)) +
        ∑ j : Fin n, if j = ⟨0, hn⟩ then 0 else
          ((w (Sum.inr j, 0)).re ^ 2 + (w (Sum.inr j, 0)).im ^ 2 +
            (w (Sum.inr j, 1)).re ^ 2 + (w (Sum.inr j, 1)).im ^ 2) := by
      rw [Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp; ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Sum.inr.injEq]; split_ifs <;> ring
    have hsum_abs : 2 * |∑ j : Fin n, if j = ⟨0, hn⟩ then 0 else
          ((w (Sum.inr j, 0)).re * (w (Sum.inr j, 1)).im -
            (w (Sum.inr j, 1)).re * (w (Sum.inr j, 0)).im)| ≤
        ∑ j : Fin n, if j = ⟨0, hn⟩ then 0 else
          2 * |(w (Sum.inr j, 0)).re * (w (Sum.inr j, 1)).im -
            (w (Sum.inr j, 1)).re * (w (Sum.inr j, 0)).im| := by
      calc 2 * |∑ j : Fin n, if j = ⟨0, hn⟩ then 0 else
              ((w (Sum.inr j, 0)).re * (w (Sum.inr j, 1)).im -
                (w (Sum.inr j, 1)).re * (w (Sum.inr j, 0)).im)|
          ≤ 2 * ∑ j : Fin n, |if j = ⟨0, hn⟩ then (0 : ℝ) else
              ((w (Sum.inr j, 0)).re * (w (Sum.inr j, 1)).im -
                (w (Sum.inr j, 1)).re * (w (Sum.inr j, 0)).im)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ = _ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> simp
    have hsum_inl_nn : 0 ≤ ∑ i : Fin m, ((w (Sum.inl i, 0)).re ^ 2 + (w (Sum.inl i, 0)).im ^ 2 +
        (w (Sum.inl i, 1)).re ^ 2 + (w (Sum.inl i, 1)).im ^ 2) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    have hsum_inr_le : ∑ j : Fin n, (if j = ⟨0, hn⟩ then 0 else
          2 * |(w (Sum.inr j, 0)).re * (w (Sum.inr j, 1)).im -
            (w (Sum.inr j, 1)).re * (w (Sum.inr j, 0)).im|) ≤
        ∑ j : Fin n, if j = ⟨0, hn⟩ then 0 else
          ((w (Sum.inr j, 0)).re ^ 2 + (w (Sum.inr j, 0)).im ^ 2 +
            (w (Sum.inr j, 1)).re ^ 2 + (w (Sum.inr j, 1)).im ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · exact le_rfl
      · rcases abs_choice ((w (Sum.inr j, 0)).re * (w (Sum.inr j, 1)).im -
            (w (Sum.inr j, 1)).re * (w (Sum.inr j, 0)).im) with h | h <;> rw [h]
        · nlinarith [sq_nonneg ((w (Sum.inr j, 0)).re - (w (Sum.inr j, 1)).im),
            sq_nonneg ((w (Sum.inr j, 1)).re + (w (Sum.inr j, 0)).im)]
        · nlinarith [sq_nonneg ((w (Sum.inr j, 0)).re + (w (Sum.inr j, 1)).im),
            sq_nonneg ((w (Sum.inr j, 1)).re - (w (Sum.inr j, 0)).im)]
    rw [hre_split]
    linarith [hsum_abs, hsum_inr_le]
  have hsymp_norm : ‖star w ⬝ᵥ (partSympAB (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ ≤
      ‖star (φ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ
          (sympForm (Fin m ⊕ Fin n)).map Complex.ofReal *ᵥ (φ.linᵀ.map Complex.ofReal *ᵥ w)‖ +
        ‖star w ⬝ᵥ (partSympAB (Fin m) (Fin n) -
          φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ).map Complex.ofReal *ᵥ w‖ := by
    conv_lhs => rw [hsymp_split]
    have hadd : (φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ +
        (partSympAB (Fin m) (Fin n) - φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ)).map
          Complex.ofReal =
        (φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ).map Complex.ofReal +
          (partSympAB (Fin m) (Fin n) -
            φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ).map Complex.ofReal := by
      ext p q; simp
    rw [hadd, Matrix.add_mulVec, dotProduct_add, ← quadForm_mul_transpose φ.lin]
    exact norm_add_le _ _
  rw [hcov]
  linarith [hsymp_norm, hρ, hdiff_le]

/-- `erratumChannel1MN m n hm hn` does not belong to
$\mathcal{GC}^{(m,n)}_{\mathcal{US}(A \to B)}$. -/
theorem erratumChannel1MN_not_mem_unsteerableABChannels (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    erratumChannel1MN m n hm hn ∉ unsteerableABChannels m n := by
  intro h
  rw [mem_unsteerableABChannels_iff, isUnsteerableChannelAB_def] at h
  have hskew : (partSympAB (Fin m) (Fin n) -
      (erratumChannel1MN m n hm hn).lin * partSympAB (Fin m) (Fin n) *
        (erratumChannel1MN m n hm hn).linᵀ)ᵀ =
      -(partSympAB (Fin m) (Fin n) -
        (erratumChannel1MN m n hm hn).lin * partSympAB (Fin m) (Fin n) *
          (erratumChannel1MN m n hm hn).linᵀ) :=
    skew_sub_conj (partSympAB_transpose (Fin m) (Fin n)) _
  have hq := (posSemidef_ofReal_add_I_smul_iff (erratumChannel1MN m n hm hn).isSymm hskew).mp h
  let w : (Fin m ⊕ Fin n) × Fin 2 → ℂ := fun p ↦
    if p = (Sum.inr ⟨0, hn⟩, 0) then 1 else if p = (Sum.inr ⟨0, hn⟩, 1) then Complex.I else 0
  have hw := hq w
  rw [erratumChannel1MN_lin_mul_partSympAB, sub_zero,
    norm_skew_quadForm (partSympAB_transpose (Fin m) (Fin n)), re_dotProduct_mulVec_ofReal,
    erratumChannel1MN_noise_eq, erratum1MNNoise_quadForm, erratum1MNNoise_quadForm] at hw
  have hw_noise : (∑ p1 : Fin m ⊕ Fin n,
        if p1 = Sum.inr ⟨0, hn⟩ then (0 : ℝ) else (w (p1, 0)).re ^ 2 + (w (p1, 1)).re ^ 2) +
      (∑ p1 : Fin m ⊕ Fin n,
        if p1 = Sum.inr ⟨0, hn⟩ then (0 : ℝ) else (w (p1, 0)).im ^ 2 + (w (p1, 1)).im ^ 2) =
      0 := by
    have hz : ∀ p1 : Fin m ⊕ Fin n,
        (if p1 = Sum.inr ⟨0, hn⟩ then (0 : ℝ) else
          (w (p1, 0)).re ^ 2 + (w (p1, 1)).re ^ 2) = 0 ∧
        (if p1 = Sum.inr ⟨0, hn⟩ then (0 : ℝ) else
          (w (p1, 0)).im ^ 2 + (w (p1, 1)).im ^ 2) = 0 := by
      intro p1
      by_cases hp : p1 = Sum.inr ⟨0, hn⟩
      · subst hp; simp
      · simp [hp, w, Prod.mk.injEq]
    simp only [Finset.sum_eq_zero (fun p1 _ ↦ (hz p1).1),
      Finset.sum_eq_zero (fun p1 _ ↦ (hz p1).2), add_zero]
  have hw_symp : (fun i ↦ (w i).re) ⬝ᵥ partSympAB (Fin m) (Fin n) *ᵥ (fun i ↦ (w i).im) = 1 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
      partSympAB_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, Fin.sum_univ_two]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [w, Prod.mk.injEq, omegaBlock_apply]
    · intro b _ hb; simp [w, hb, Prod.mk.injEq]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hw_noise, hw_symp] at hw
  norm_num at hw

/-- Section II.C proper inclusion: $\mathcal{GC}^{(m,n)}_{\mathcal{US}(A \to B)} \subsetneq
\mathcal{GC}^{(m,n)}_{\mathcal{MUS}(A \to B)}$ for all $m \ge 1, n \ge 1$. -/
theorem unsteerableABChannels_ssubset_maxUnsteerableABChannels {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    unsteerableABChannels m n ⊂ maxUnsteerableABChannels m n := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun φ hφ ↦ ?_, fun heq ↦ ?_⟩
  · rw [mem_unsteerableABChannels_iff] at hφ
    rw [mem_maxUnsteerableABChannels_iff]
    exact hφ.to_maxUnsteerableChannelAB
  · exact erratumChannel1MN_not_mem_unsteerableABChannels m n hm hn
      (heq ▸ erratumChannel1MN_mem_maxUnsteerableAB m n hm hn)

/-- For all $m \ge 1, n \ge 1$, `erratumChannel1MN m n hm hn` violates Eq. `\eqref{N51}` of
Theorem 8 (`\label{TH300}`) at the vector supported on Bob's mode $0$ with entries $(1, i)$. -/
theorem erratumChannel1MN_not_eq_N51 (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ (∀ w : (Fin m ⊕ Fin n) × Fin 2 → ℂ,
      ‖star w ⬝ᵥ (partSympAB (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ ≤
        (star w ⬝ᵥ (erratumChannel1MN m n hm hn).noise.map Complex.ofReal *ᵥ w).re +
          ‖star w ⬝ᵥ ((erratumChannel1MN m n hm hn).lin * partSympAB (Fin m) (Fin n) *
            (erratumChannel1MN m n hm hn).linᵀ).map Complex.ofReal *ᵥ w‖) := by
  intro h
  let w : (Fin m ⊕ Fin n) × Fin 2 → ℂ := fun p ↦
    if p = (Sum.inr ⟨0, hn⟩, 0) then 1 else if p = (Sum.inr ⟨0, hn⟩, 1) then Complex.I else 0
  have hw := h w
  rw [erratumChannel1MN_lin_mul_partSympAB,
    norm_skew_quadForm (partSympAB_transpose (Fin m) (Fin n)), re_dotProduct_mulVec_ofReal,
    erratumChannel1MN_noise_eq, erratum1MNNoise_quadForm, erratum1MNNoise_quadForm] at hw
  have hzero : (0 : Matrix ((Fin m ⊕ Fin n) × Fin 2) ((Fin m ⊕ Fin n) × Fin 2) ℝ).map
      Complex.ofReal = 0 := by ext p q; simp
  have hw_conj :
      ‖star w ⬝ᵥ (0 : Matrix ((Fin m ⊕ Fin n) × Fin 2) ((Fin m ⊕ Fin n) × Fin 2) ℝ).map
        Complex.ofReal *ᵥ w‖ = 0 := by
    simp [hzero]
  have hw_noise : (∑ p1 : Fin m ⊕ Fin n,
        if p1 = Sum.inr ⟨0, hn⟩ then (0 : ℝ) else (w (p1, 0)).re ^ 2 + (w (p1, 1)).re ^ 2) +
      (∑ p1 : Fin m ⊕ Fin n,
        if p1 = Sum.inr ⟨0, hn⟩ then (0 : ℝ) else (w (p1, 0)).im ^ 2 + (w (p1, 1)).im ^ 2) =
      0 := by
    have hz : ∀ p1 : Fin m ⊕ Fin n,
        (if p1 = Sum.inr ⟨0, hn⟩ then (0 : ℝ) else
          (w (p1, 0)).re ^ 2 + (w (p1, 1)).re ^ 2) = 0 ∧
        (if p1 = Sum.inr ⟨0, hn⟩ then (0 : ℝ) else
          (w (p1, 0)).im ^ 2 + (w (p1, 1)).im ^ 2) = 0 := by
      intro p1
      by_cases hp : p1 = Sum.inr ⟨0, hn⟩
      · subst hp; simp
      · simp [hp, w, Prod.mk.injEq]
    simp only [Finset.sum_eq_zero (fun p1 _ ↦ (hz p1).1),
      Finset.sum_eq_zero (fun p1 _ ↦ (hz p1).2), add_zero]
  have hw_symp : (fun i ↦ (w i).re) ⬝ᵥ partSympAB (Fin m) (Fin n) *ᵥ (fun i ↦ (w i).im) = 1 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
      partSympAB_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, Fin.sum_univ_two]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [w, Prod.mk.injEq, omegaBlock_apply]
    · intro b _ hb; simp [w, hb, Prod.mk.injEq]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hw_conj, hw_noise, hw_symp] at hw
  norm_num at hw

/-- Explicit disproof of the literal `iff` statement of Theorem 8 (`\label{TH300}`,
Eq. `\eqref{N51}`) for all $m \ge 1, n \ge 1$, witnessed by `erratumChannel1MN m n hm hn`. -/
theorem theorem_8_literal_false {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ (∀ φ : GaussianChannel (Fin m ⊕ Fin n),
      φ ∈ maxUnsteerableABChannels m n ↔
        ∀ w : (Fin m ⊕ Fin n) × Fin 2 → ℂ,
          ‖star w ⬝ᵥ (partSympAB (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ ≤
            (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re +
              ‖star w ⬝ᵥ (φ.lin * partSympAB (Fin m) (Fin n) *
                φ.linᵀ).map Complex.ofReal *ᵥ w‖) := by
  intro h
  exact erratumChannel1MN_not_eq_N51 m n hm hn
    ((h (erratumChannel1MN m n hm hn)).mp (erratumChannel1MN_mem_maxUnsteerableAB m n hm hn))

/-! ### Discrepancy 2: Section II.A, Eq. (2) (`\label{standard}`) Counterexample & Sharp Repair -/

private lemma stdBipartiteCov_quadForm (a b c d : ℝ) (u : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    u ⬝ᵥ stdBipartiteCov a b c d *ᵥ u =
      a * (u (Sum.inl 0, 0) ^ 2 + u (Sum.inl 0, 1) ^ 2) +
        b * (u (Sum.inr 0, 0) ^ 2 + u (Sum.inr 0, 1) ^ 2) +
        2 * c * (u (Sum.inl 0, 0) * u (Sum.inr 0, 0)) +
        2 * d * (u (Sum.inl 0, 1) * u (Sum.inr 0, 1)) := by
  simp only [dotProduct, Matrix.mulVec, stdBipartiteCov_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue]
  norm_num; ring

/-- Counterexample to Section II.A, Eq. (2) (`\label{standard}`): at $(a, b, c, d) =
(2, 2, 5/3, 5/3)$, $a, b \ge 1$ and $ab - c^2 = ab - d^2 = 11/9 \ge 1$ hold, yet
$\Gamma(2, 2, 5/3, 5/3) + i\Omega_2 \not\ge 0$, witnessed at $\mathbf{w} = (1, i, -1, -i)$. -/
theorem stdBipartiteCov_counterexample :
    1 ≤ (2 : ℝ) ∧ 1 ≤ (2 : ℝ) ∧ 1 ≤ 2 * 2 - (5 / 3 : ℝ) ^ 2 ∧
      1 ≤ 2 * 2 - (5 / 3 : ℝ) ^ 2 ∧
      ¬ ((stdBipartiteCov 2 2 (5 / 3) (5 / 3)).map Complex.ofReal +
        Complex.I • (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal).PosSemidef := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun hpos ↦ ?_⟩
  have hq := (posSemidef_ofReal_add_I_smul_iff (stdBipartiteCov_isSymm 2 2 (5 / 3) (5 / 3))
    (sympForm_transpose (Fin 1 ⊕ Fin 1))).mp hpos
  let w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun p ↦ match p.1 with
    | Sum.inl _ => if p.2 = 0 then 1 else Complex.I
    | Sum.inr _ => if p.2 = 0 then -1 else -Complex.I
  have hw := hq w
  rw [norm_skew_quadForm (sympForm_transpose (Fin 1 ⊕ Fin 1)), sympForm_two_quadForm,
    re_dotProduct_mulVec_ofReal, stdBipartiteCov_quadForm, stdBipartiteCov_quadForm] at hw
  simp only [w, Fin.isValue, ↓reduceIte, Complex.one_re, Complex.I_re, Complex.neg_re,
    Complex.one_im, Complex.I_im, Complex.neg_im, one_ne_zero] at hw
  norm_num at hw

private def stdQuartic (a b c d p q r s : ℝ) : ℝ :=
  a * (p ^ 2 + q ^ 2) + b * (r ^ 2 + s ^ 2) + 2 * c * p * r + 2 * d * q * s -
    2 * p * q - 2 * r * s

private lemma stdBipartiteCov_psd_iff_quartic (a b c d : ℝ) :
    ((stdBipartiteCov a b c d).map Complex.ofReal +
      Complex.I • (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal).PosSemidef ↔
      ∀ p q r s : ℝ, 0 ≤ stdQuartic a b c d p q r s := by
  rw [posSemidef_ofReal_add_I_smul_iff (stdBipartiteCov_isSymm a b c d)
    (sympForm_transpose (Fin 1 ⊕ Fin 1))]
  constructor
  · intro h p q r s
    let w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun idx ↦ match idx.1 with
      | Sum.inl _ => if idx.2 = 0 then (p : ℂ) else (q : ℂ) * Complex.I
      | Sum.inr _ => if idx.2 = 0 then (r : ℂ) else (s : ℂ) * Complex.I
    have hw := h w
    rw [norm_skew_quadForm (sympForm_transpose (Fin 1 ⊕ Fin 1)), sympForm_two_quadForm,
      re_dotProduct_mulVec_ofReal, stdBipartiteCov_quadForm, stdBipartiteCov_quadForm] at hw
    simp only [w, Fin.isValue, ↓reduceIte, one_ne_zero, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      sub_self, add_zero] at hw
    have hid : stdQuartic a b c d p q r s =
        a * (p ^ 2 + 0 ^ 2) + b * (r ^ 2 + 0 ^ 2) + 2 * c * (p * r) + 0 +
          (a * (0 ^ 2 + q ^ 2) + b * (0 ^ 2 + s ^ 2) + 0 + 2 * d * (q * s)) -
          2 * (p * q + r * s) := by simp only [stdQuartic]; ring
    rw [hid]
    have hle : 2 * (p * q + r * s) ≤ 2 * |p * q + r * s| := by
      nlinarith [le_abs_self (p * q + r * s)]
    linarith
  · intro h w
    set x0 := (w (Sum.inl 0, 0)).re; set y0 := (w (Sum.inl 0, 0)).im
    set x1 := (w (Sum.inl 0, 1)).re; set y1 := (w (Sum.inl 0, 1)).im
    set u0 := (w (Sum.inr 0, 0)).re; set v0 := (w (Sum.inr 0, 0)).im
    set u1 := (w (Sum.inr 0, 1)).re; set v1 := (w (Sum.inr 0, 1)).im
    rw [norm_skew_quadForm (sympForm_transpose (Fin 1 ⊕ Fin 1)), sympForm_two_quadForm,
      re_dotProduct_mulVec_ofReal, stdBipartiteCov_quadForm, stdBipartiteCov_quadForm]
    have hqm : a * (x0 ^ 2 + x1 ^ 2) + b * (u0 ^ 2 + u1 ^ 2) + 2 * c * (x0 * u0) +
        2 * d * (x1 * u1) + (a * (y0 ^ 2 + y1 ^ 2) + b * (v0 ^ 2 + v1 ^ 2) +
        2 * c * (y0 * v0) + 2 * d * (y1 * v1)) -
        2 * (x0 * y1 - x1 * y0 + (u0 * v1 - u1 * v0)) =
        stdQuartic a b c d x0 y1 u0 v1 + stdQuartic a b c d y0 (-x1) v0 (-u1) := by
      simp only [stdQuartic]; ring
    have hqp : a * (x0 ^ 2 + x1 ^ 2) + b * (u0 ^ 2 + u1 ^ 2) + 2 * c * (x0 * u0) +
        2 * d * (x1 * u1) + (a * (y0 ^ 2 + y1 ^ 2) + b * (v0 ^ 2 + v1 ^ 2) +
        2 * c * (y0 * v0) + 2 * d * (y1 * v1)) +
        2 * (x0 * y1 - x1 * y0 + (u0 * v1 - u1 * v0)) =
        stdQuartic a b c d x0 (-y1) u0 (-v1) + stdQuartic a b c d y0 x1 v0 u1 := by
      simp only [stdQuartic]; ring
    have hgoal : 2 * |x0 * y1 - x1 * y0 + (u0 * v1 - u1 * v0)| ≤
        a * (x0 ^ 2 + x1 ^ 2) + b * (u0 ^ 2 + u1 ^ 2) + 2 * c * (x0 * u0) +
          2 * d * (x1 * u1) + (a * (y0 ^ 2 + y1 ^ 2) + b * (v0 ^ 2 + v1 ^ 2) +
          2 * c * (y0 * v0) + 2 * d * (y1 * v1)) := by
      rcases abs_choice (x0 * y1 - x1 * y0 + (u0 * v1 - u1 * v0)) with habs | habs <;> rw [habs]
      · linarith [h x0 y1 u0 v1, h y0 (-x1) v0 (-u1)]
      · linarith [h x0 (-y1) u0 (-v1), h y0 x1 v0 u1]
    exact hgoal

private lemma stdQuartic_nonneg_imp_ab_dc (a b c d : ℝ)
    (h : ∀ p q r s : ℝ, 0 ≤ stdQuartic a b c d p q r s) :
    1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ a * b - c ^ 2 := by
  have ha : 1 ≤ a := by have := h 1 1 0 0; simp only [stdQuartic] at this; linarith
  have hb : 1 ≤ b := by have := h 0 0 1 1; simp only [stdQuartic] at this; linarith
  set Δc := a * b - c ^ 2
  have hΔ_pos : 0 < Δc := by
    by_contra hle; push Not at hle
    set t := (a + 1) / (2 * b)
    have ht := h (t * b) 1 (-t * c) 0
    have hid : stdQuartic a b c d (t * b) 1 (-t * c) 0 = t ^ 2 * b * Δc + a - 2 * t * b := by
      simp only [stdQuartic, Δc]; ring
    have hb_ne : b ≠ 0 := by linarith
    have hlin : a - 2 * t * b = -1 := by simp only [t]; field_simp [hb_ne]; ring
    have hnonpos : t ^ 2 * b * Δc ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg t) (by linarith)) hle
    linarith
  have h1 : b ≤ a * Δc := by
    have ht := h b Δc (-c) 0
    have hid : stdQuartic a b c d b Δc (-c) 0 = Δc * (a * Δc - b) := by
      simp only [stdQuartic, Δc]; ring
    rw [hid] at ht; nlinarith
  have h2 : a ≤ b * Δc := by
    have ht := h (-c) 0 a Δc
    have hid : stdQuartic a b c d (-c) 0 a Δc = Δc * (b * Δc - a) := by
      simp only [stdQuartic, Δc]; ring
    rw [hid] at ht; nlinarith
  have hΔ_one : 1 ≤ Δc := by
    have hmul : b * a ≤ (a * Δc) * (b * Δc) := mul_le_mul h1 h2 (by linarith) (by nlinarith)
    nlinarith
  exact ⟨ha, hb, hΔ_one⟩

/-- Sharp Simon–Mukunda–Dutta characterization of valid standard-form $(1+1)$-mode covariance
matrices (sharp repair of Section II.A, Eq. (2)): $\Gamma(a,b,c,d) + i\Omega_2 \ge 0$ if and only
if $a \ge 1$, $b \ge 1$, $ab - c^2 \ge 1$, $ab - d^2 \ge 1$, and the $Sp(4,\mathbb{R})$
symplectic invariant $(ab - c^2)(ab - d^2) - a^2 - b^2 - 2cd + 1 \ge 0$. -/
theorem stdBipartiteCov_uncertainty_iff (a b c d : ℝ) :
    ((stdBipartiteCov a b c d).map Complex.ofReal +
      Complex.I • (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal).PosSemidef ↔
    1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ a * b - c ^ 2 ∧ 1 ≤ a * b - d ^ 2 ∧
      0 ≤ (a * b - c ^ 2) * (a * b - d ^ 2) - a ^ 2 - b ^ 2 - 2 * c * d + 1 := by
  rw [stdBipartiteCov_psd_iff_quartic]
  set Δc := a * b - c ^ 2; set Δd := a * b - d ^ 2
  set A1 := a * Δc - b; set B1 := b * Δc - a; set C1 := d * Δc + c
  have hSMD_id : A1 * B1 - C1 ^ 2 =
      Δc * (Δc * Δd - a ^ 2 - b ^ 2 - 2 * c * d + 1) := by
    simp only [A1, B1, C1, Δc, Δd]; ring
  constructor
  · intro h
    obtain ⟨ha, hb, hΔc⟩ := stdQuartic_nonneg_imp_ab_dc a b c d h
    have hswap : ∀ p q r s : ℝ, 0 ≤ stdQuartic a b d c p q r s := by
      intro p q r s
      have heq : stdQuartic a b d c p q r s = stdQuartic a b c d q p s r := by
        simp only [stdQuartic]; ring
      rw [heq]; exact h q p s r
    obtain ⟨_, _, hΔd⟩ := stdQuartic_nonneg_imp_ab_dc a b d c hswap
    have hA1 : 0 ≤ A1 := by
      have ht := h b Δc (-c) 0
      have hid : stdQuartic a b c d b Δc (-c) 0 = Δc * A1 := by
        simp only [stdQuartic, A1, Δc]; ring
      rw [hid] at ht; nlinarith
    have hB1 : 0 ≤ B1 := by
      have ht := h (-c) 0 a Δc
      have hid : stdQuartic a b c d (-c) 0 a Δc = Δc * B1 := by
        simp only [stdQuartic, B1, Δc]; ring
      rw [hid] at ht; nlinarith
    have hquad : ∀ q s : ℝ, 0 ≤ A1 * q ^ 2 + 2 * C1 * q * s + B1 * s ^ 2 := by
      intro q s
      have ht := h (b * q - c * s) (Δc * q) (-c * q + a * s) (Δc * s)
      have hid : stdQuartic a b c d (b * q - c * s) (Δc * q) (-c * q + a * s) (Δc * s) =
          Δc * (A1 * q ^ 2 + 2 * C1 * q * s + B1 * s ^ 2) := by
        simp only [stdQuartic, A1, B1, C1, Δc]; ring
      rw [hid] at ht; nlinarith
    have hdet : 0 ≤ A1 * B1 - C1 ^ 2 := by
      by_cases hB0 : B1 = 0
      · have hC0 : C1 = 0 := by
          by_contra hne
          have hq := hquad 1 (-(A1 + 1) / (2 * C1))
          have hlin : A1 * 1 ^ 2 + 2 * C1 * 1 * (-(A1 + 1) / (2 * C1)) +
              0 * (-(A1 + 1) / (2 * C1)) ^ 2 = -1 := by field_simp [hne]; ring
          rw [hB0] at hq; linarith
        rw [hB0, hC0]; norm_num
      · have hBpos : 0 < B1 := lt_of_le_of_ne hB1 (Ne.symm hB0)
        have hq := hquad B1 (-C1)
        have hid : A1 * B1 ^ 2 + 2 * C1 * B1 * (-C1) + B1 * (-C1) ^ 2 =
            B1 * (A1 * B1 - C1 ^ 2) := by ring
        rw [hid] at hq; nlinarith
    have hI : 0 ≤ Δc * Δd - a ^ 2 - b ^ 2 - 2 * c * d + 1 := by
      rw [hSMD_id] at hdet; nlinarith
    exact ⟨ha, hb, hΔc, hΔd, hI⟩
  · rintro ⟨ha, hb, hΔc, hΔd, hI⟩ p q r s
    have hdet : 0 ≤ A1 * B1 - C1 ^ 2 := by rw [hSMD_id]; nlinarith
    have hsum : 0 ≤ A1 + B1 := by
      have hid : A1 + B1 = (a + b) * (Δc - 1) := by simp only [A1, B1, Δc]; ring
      rw [hid]; nlinarith
    have hprod : 0 ≤ A1 * B1 := by nlinarith [sq_nonneg C1]
    have hA1 : 0 ≤ A1 := by nlinarith
    have hB1 : 0 ≤ B1 := by nlinarith
    have hquad : 0 ≤ A1 * q ^ 2 + 2 * C1 * q * s + B1 * s ^ 2 := by
      by_cases hA0 : A1 = 0
      · have hC0 : C1 = 0 := by
          have hsq : C1 ^ 2 ≤ 0 := by rw [hA0, zero_mul, zero_sub] at hdet; linarith
          nlinarith [sq_nonneg C1]
        rw [hA0, hC0]; nlinarith [sq_nonneg s]
      · have hApos : 0 < A1 := lt_of_le_of_ne hA1 (Ne.symm hA0)
        have hid : A1 * (A1 * q ^ 2 + 2 * C1 * q * s + B1 * s ^ 2) =
            (A1 * q + C1 * s) ^ 2 + (A1 * B1 - C1 ^ 2) * s ^ 2 := by ring
        nlinarith [sq_nonneg (A1 * q + C1 * s), sq_nonneg s]
    have hfull : a * Δc * stdQuartic a b c d p q r s =
        Δc * (a * p + c * r - q) ^ 2 + (Δc * r + c * q - a * s) ^ 2 +
          a * (A1 * q ^ 2 + 2 * C1 * q * s + B1 * s ^ 2) := by
      simp only [stdQuartic, A1, B1, C1, Δc]; ring
    nlinarith [sq_nonneg (a * p + c * r - q), sq_nonneg (Δc * r + c * q - a * s)]

/-! ### Discrepancy 3: Theorem 7 (`\label{TH4}`) Fixed-$r$ Counterexample Family -/

/-- Counterexample channel family $\phi_{3, r}(I_2, m_r I_2, 0) \in \mathcal{GC}^{(1)}$ with
$m_r = 1 - \frac{1}{2\cosh(2r)} \in [\frac{1}{2}, 1)$: for each $r \in \mathbb{R}$, its squeezed
Choi state $\rho_{\phi_{3,r}, r}$ at the same squeezing parameter $r$ is $B \to A$ Gaussian
unsteerable, yet $\phi_{3,r}$ violates Theorem 7(3) and is not Gaussian steering-breaking. -/
noncomputable def erratumChannel3 (r : ℝ) : GaussianChannel (Fin 1) where
  lin := 1
  noise := (1 - 1 / (2 * Real.cosh (2 * r))) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ)
  disp := 0
  isSymm := Matrix.isSymm_one.smul _
  completePos := by
    have hsymm : ((1 - 1 / (2 * Real.cosh (2 * r))) •
        (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ)).IsSymm := Matrix.isSymm_one.smul _
    have hsub : sympForm (Fin 1) - 1 * sympForm (Fin 1) *
        (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ)ᵀ = 0 := by
      rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self]
    rw [hsub, posSemidef_ofReal_add_I_smul_iff hsymm (by simp)]
    intro w
    have hc : 1 ≤ Real.cosh (2 * r) := one_le_cosh (2 * r)
    have hm : 0 ≤ 1 - 1 / (2 * Real.cosh (2 * r)) := by
      have hle : 1 / (2 * Real.cosh (2 * r)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have h0 : (0 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ).map Complex.ofReal = 0 := by
      ext p q; simp
    rw [h0, Matrix.zero_mulVec, dotProduct_zero, norm_zero, re_dotProduct_mulVec_ofReal]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec]
    have hd1 : 0 ≤ (fun i ↦ (w i).re) ⬝ᵥ (fun i ↦ (w i).re) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hd2 : 0 ≤ (fun i ↦ (w i).im) ⬝ᵥ (fun i ↦ (w i).im) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    nlinarith

@[simp]
theorem erratumChannel3_lin (r : ℝ) : (erratumChannel3 r).lin = 1 := by rfl

@[simp]
theorem erratumChannel3_noise (r : ℝ) :
    (erratumChannel3 r).noise =
      (1 - 1 / (2 * Real.cosh (2 * r))) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) := by
  rfl

@[simp]
theorem erratumChannel3_disp (r : ℝ) : (erratumChannel3 r).disp = 0 := by rfl

private lemma choiSqueezed_erratum3_quadForm (r s : ℝ) (u : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    u ⬝ᵥ (choiSqueezedState (erratumChannel3 r) s).cov *ᵥ u =
      (Real.cosh (2 * s) + (1 - 1 / (2 * Real.cosh (2 * r)))) *
          (u (Sum.inl 0, 0) ^ 2 + u (Sum.inl 0, 1) ^ 2) +
        Real.cosh (2 * s) * (u (Sum.inr 0, 0) ^ 2 + u (Sum.inr 0, 1) ^ 2) +
        2 * Real.sinh (2 * s) *
          (u (Sum.inl 0, 0) * u (Sum.inr 0, 0) - u (Sum.inl 0, 1) * u (Sum.inr 0, 1)) := by
  simp only [choiSqueezedState_def, GaussianChannel.apply_cov, GaussianChannel.tensorId_lin,
    GaussianChannel.tensorId_noise, GaussianState.twoModeSqueezed_cov, erratumChannel3_lin,
    erratumChannel3_noise, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.submatrix_apply, bipartitePhaseEquiv_inl, bipartitePhaseEquiv_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    timeRev_apply, sigmaBlock_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue]
  norm_num; ring

/-- For every $r \in \mathbb{R}$, the squeezed Choi state $\rho_{\phi_{3,r}, r}$ at the matched
parameter $r$ is Gaussian unsteerable from $B$ to $A$. -/
theorem erratumChannel3_choiSqueezed_isUnsteerableBA (r : ℝ) :
    IsUnsteerableBA (choiSqueezedState (erratumChannel3 r) r) := by
  rw [isUnsteerableBA_iff_quadForm]
  intro w
  set c := Real.cosh (2 * r); set s := Real.sinh (2 * r); set m := 1 - 1 / (2 * c)
  set x0 := (w (Sum.inl 0, 0)).re; set y0 := (w (Sum.inl 0, 0)).im
  set x1 := (w (Sum.inl 0, 1)).re; set y1 := (w (Sum.inl 0, 1)).im
  set u0 := (w (Sum.inr 0, 0)).re; set v0 := (w (Sum.inr 0, 0)).im
  set u1 := (w (Sum.inr 0, 1)).re; set v1 := (w (Sum.inr 0, 1)).im
  rw [norm_skew_quadForm (partSympBA_transpose (Fin 1) (Fin 1)), partSympBA_two_quadForm,
    re_dotProduct_mulVec_ofReal, choiSqueezed_erratum3_quadForm, choiSqueezed_erratum3_quadForm]
  have hc1 : 1 ≤ c := one_le_cosh (2 * r)
  have hc_pos : 0 < c := by linarith
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hcs : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (2 * r)
  have hcm : 2 * c * m = 2 * c - 1 := by simp only [m]; field_simp [hc_ne]
  let rhs := (c + m) * (x0 ^ 2 + x1 ^ 2) + c * (u0 ^ 2 + u1 ^ 2) + 2 * s * (x0 * u0 - x1 * u1) +
    ((c + m) * (y0 ^ 2 + y1 ^ 2) + c * (v0 ^ 2 + v1 ^ 2) + 2 * s * (y0 * v0 - y1 * v1))
  let sq0 := (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) + 2 * (c * u0 + s * x0) ^ 2 +
    2 * (c * v0 + s * y0) ^ 2 + 2 * (c * u1 - s * x1) ^ 2 + 2 * (c * v1 - s * y1) ^ 2
  have hid_neg : 2 * c * (rhs - 2 * (x0 * y1 - x1 * y0)) =
      2 * c * ((x0 - y1) ^ 2 + (x1 + y0) ^ 2) + sq0 := by
    simp only [rhs, sq0]; linear_combination (2 * hcs + hcm) * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2)
  have hid_pos : 2 * c * (rhs + 2 * (x0 * y1 - x1 * y0)) =
      2 * c * ((x0 + y1) ^ 2 + (x1 - y0) ^ 2) + sq0 := by
    simp only [rhs, sq0]; linear_combination (2 * hcs + hcm) * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2)
  have hsq0 : 0 ≤ sq0 := by simp only [sq0]; positivity
  have hgoal : 2 * |x0 * y1 - x1 * y0| ≤ rhs := by
    rcases abs_choice (x0 * y1 - x1 * y0) with habs | habs <;> rw [habs]
    · have hpos : 0 ≤ 2 * c * ((x0 - y1) ^ 2 + (x1 + y0) ^ 2) + sq0 := by positivity
      nlinarith
    · have hpos : 0 ≤ 2 * c * ((x0 + y1) ^ 2 + (x1 - y0) ^ 2) + sq0 := by positivity
      nlinarith
  exact hgoal

private lemma erratumChannel3_noise_quadForm (r : ℝ) (u : Fin 1 × Fin 2 → ℝ) :
    u ⬝ᵥ (erratumChannel3 r).noise *ᵥ u =
      (1 - 1 / (2 * Real.cosh (2 * r))) * (u (0, 0) ^ 2 + u (0, 1) ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, erratumChannel3_noise, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue]
  norm_num; ring

private lemma erratumChannel3_not_add_I_skew {B : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ}
    (hB : Bᵀ = -B) (hB_eq : B = sympForm (Fin 1) ∨ B = -sympForm (Fin 1)) (r : ℝ) :
    ¬ ((erratumChannel3 r).noise.map Complex.ofReal +
      Complex.I • B.map Complex.ofReal).PosSemidef := by
  intro hpos
  rw [posSemidef_ofReal_add_I_smul_iff (erratumChannel3 r).isSymm hB] at hpos
  let w : Fin 1 × Fin 2 → ℂ := fun p ↦ if p.2 = 0 then 1 else Complex.I
  have hw := hpos w
  rw [norm_skew_quadForm hB, re_dotProduct_mulVec_ofReal, erratumChannel3_noise_quadForm,
    erratumChannel3_noise_quadForm] at hw
  have hsymp : |(fun i ↦ (w i).re) ⬝ᵥ B *ᵥ (fun i ↦ (w i).im)| = 1 := by
    rcases hB_eq with rfl | rfl
    · rw [sympForm_one_quadForm]; simp [w]
    · rw [Matrix.neg_mulVec, dotProduct_neg, abs_neg, sympForm_one_quadForm]; simp [w]
  rw [hsymp] at hw
  simp only [w, Fin.isValue, ↓reduceIte, one_ne_zero, Complex.one_re, Complex.I_re,
    Complex.one_im, Complex.I_im] at hw
  norm_num at hw
  have hinv_pos : 0 < (Real.cosh (2 * r))⁻¹ := inv_pos.mpr (Real.cosh_pos _)
  linarith

/-- `erratumChannel3 r` violates the first alternative $M - i K \Omega_1 K^{\mathrm{T}} \ge 0$ of
Theorem 7(3) (`\label{TH4}`). -/
theorem erratumChannel3_not_noise_sub_I_conj (r : ℝ) :
    ¬ ((erratumChannel3 r).noise.map Complex.ofReal -
      Complex.I • ((erratumChannel3 r).lin * sympForm (Fin 1) *
        (erratumChannel3 r).linᵀ).map Complex.ofReal).PosSemidef := by
  have hexpr : (erratumChannel3 r).noise.map Complex.ofReal -
      Complex.I • ((erratumChannel3 r).lin * sympForm (Fin 1) *
        (erratumChannel3 r).linᵀ).map Complex.ofReal =
      (erratumChannel3 r).noise.map Complex.ofReal +
        Complex.I • (-sympForm (Fin 1)).map Complex.ofReal := by
    rw [erratumChannel3_lin, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    ext p q; simp [sub_eq_add_neg]
  rw [hexpr]
  exact erratumChannel3_not_add_I_skew (by simp) (Or.inr rfl) r

/-- `erratumChannel3 r` violates the second alternative $M + i \Omega_1 \ge 0$ of Theorem 7(3)
(`\label{TH4}`). -/
theorem erratumChannel3_not_noise_add_I_symp (r : ℝ) :
    ¬ ((erratumChannel3 r).noise.map Complex.ofReal +
      Complex.I • (sympForm (Fin 1)).map Complex.ofReal).PosSemidef :=
  erratumChannel3_not_add_I_skew (sympForm_transpose (Fin 1)) (Or.inl rfl) r

/-- For every $r \in \mathbb{R}$, `erratumChannel3 r` is not $A \to B$ steering-breaking, witnessed
by `choiSqueezedState (erratumChannel3 r) 1` at $r' = 1$. -/
theorem erratumChannel3_not_isSteeringBreakingAB (r : ℝ) :
    ¬ IsSteeringBreakingAB (erratumChannel3 r) := by
  rw [isSteeringBreakingAB_def]
  intro h
  have h1 : IsUnsteerableAB (choiSqueezedState (erratumChannel3 r) 1) := by
    rw [choiSqueezedState_def]; exact h 1 (GaussianState.twoModeSqueezed (Fin 1) 1)
  rw [isUnsteerableAB_iff_quadForm] at h1
  set c := Real.cosh 2; set s := Real.sinh 2
  let w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun p ↦ match p.1 with
    | Sum.inl _ => if p.2 = 0 then (s : ℂ) else -(s : ℂ) * Complex.I
    | Sum.inr _ => if p.2 = 0 then (-(c + 1) : ℝ) else -((c + 1 : ℝ) : ℂ) * Complex.I
  have hw := h1 w
  rw [norm_skew_quadForm (partSympAB_transpose (Fin 1) (Fin 1)), partSympAB_two_quadForm,
    re_dotProduct_mulVec_ofReal, choiSqueezed_erratum3_quadForm,
    choiSqueezed_erratum3_quadForm] at hw
  simp only [w, Fin.isValue, ↓reduceIte, one_ne_zero, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, neg_zero] at hw
  have hcs : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq 2
  have hs_pos : 0 < s := by
    rw [show s = Real.sinh 2 from rfl, Real.sinh_eq]
    have hexp : Real.exp (-2) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hinv_pos : 0 < 1 / Real.cosh (2 * r) := div_pos one_pos (Real.cosh_pos _)
  have hlhs_le : 2 * (c + 1) ^ 2 ≤ 2 * |-(c + 1) * -(c + 1)| := by
    rw [show -(c + 1) * -(c + 1) = (c + 1) ^ 2 from by ring, abs_of_nonneg (sq_nonneg _)]
  have hrhs_id : (Real.cosh 2 + (1 - 1 / (2 * Real.cosh (2 * r)))) * (s ^ 2 + 0 ^ 2) +
      Real.cosh 2 * ((-(c + 1)) ^ 2 + 0 ^ 2) + 2 * Real.sinh 2 * (s * -(c + 1) - 0 * 0) +
      ((Real.cosh 2 + (1 - 1 / (2 * Real.cosh (2 * r)))) * (0 ^ 2 + (-s) ^ 2) +
      Real.cosh 2 * (0 ^ 2 + (-(c + 1)) ^ 2) + 2 * Real.sinh 2 * (0 - -s * -(c + 1))) -
      2 * (c + 1) ^ 2 = -(s ^ 2 * (1 / Real.cosh (2 * r))) := by
    change (c + (1 - 1 / (2 * Real.cosh (2 * r)))) * (s ^ 2 + 0 ^ 2) +
      c * ((-(c + 1)) ^ 2 + 0 ^ 2) + 2 * s * (s * -(c + 1) - 0 * 0) +
      ((c + (1 - 1 / (2 * Real.cosh (2 * r)))) * (0 ^ 2 + (-s) ^ 2) +
      c * (0 ^ 2 + (-(c + 1)) ^ 2) + 2 * s * (0 - -s * -(c + 1))) -
      2 * (c + 1) ^ 2 = -(s ^ 2 * (1 / Real.cosh (2 * r)))
    linear_combination 2 * (c + 1) * hcs
  nlinarith [mul_pos (sq_pos_of_pos hs_pos) hinv_pos]

/-- For every $r \in \mathbb{R}$, `erratumChannel3 r` is not $B \to A$ steering-breaking, witnessed
by `choiSqueezedState (erratumChannel3 r) (|r| + 2)`. -/
theorem erratumChannel3_not_isSteeringBreakingBA (r : ℝ) :
    ¬ IsSteeringBreakingBA (erratumChannel3 r) := by
  rw [isSteeringBreakingBA_def]
  intro h
  set r' := |r| + 2
  have h1 : IsUnsteerableBA (choiSqueezedState (erratumChannel3 r) r') := by
    rw [choiSqueezedState_def]; exact h 1 (GaussianState.twoModeSqueezed (Fin 1) r')
  rw [isUnsteerableBA_iff_quadForm] at h1
  set c' := Real.cosh (2 * r'); set s' := Real.sinh (2 * r')
  let w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun p ↦ match p.1 with
    | Sum.inl _ => if p.2 = 0 then (c' : ℂ) else (c' : ℂ) * Complex.I
    | Sum.inr _ => if p.2 = 0 then (-s' : ℝ) else (s' : ℂ) * Complex.I
  have hw := h1 w
  rw [norm_skew_quadForm (partSympBA_transpose (Fin 1) (Fin 1)), partSympBA_two_quadForm,
    re_dotProduct_mulVec_ofReal, choiSqueezed_erratum3_quadForm,
    choiSqueezed_erratum3_quadForm] at hw
  simp only [w, Fin.isValue, ↓reduceIte, one_ne_zero, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    add_zero] at hw
  have hc's' : c' ^ 2 - s' ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (2 * r')
  have hc'pos : 0 < c' := Real.cosh_pos _
  have hc_pos : 0 < Real.cosh (2 * r) := Real.cosh_pos _
  have hcosh_big : 2 * Real.cosh (2 * r) < c' := by
    have he4 : (4 : ℝ) + 1 < Real.exp 4 := Real.add_one_lt_exp (by norm_num)
    have hch4 : (2 : ℝ) < Real.cosh 4 := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-4)]
    have hadd : c' = Real.cosh (2 * |r|) * Real.cosh 4 + Real.sinh (2 * |r|) * Real.sinh 4 := by
      rw [show c' = Real.cosh (2 * r') from rfl,
        show 2 * r' = 2 * |r| + 4 from by simp only [r']; ring, Real.cosh_add]
    have hsh_nn : 0 ≤ Real.sinh (2 * |r|) * Real.sinh 4 :=
      mul_nonneg (sinh_nonneg_of_nonneg (by positivity)) (sinh_nonneg_of_nonneg (by norm_num))
    have hceq : Real.cosh (2 * r) = Real.cosh (2 * |r|) := by
      rw [← Real.cosh_abs (2 * r), abs_mul, Nat.abs_ofNat]
    nlinarith [Real.cosh_pos (2 * |r|)]
  have hdiff_neg : 2 * c' - c' ^ 2 / Real.cosh (2 * r) < 0 := by
    have hmul : 2 * c' * Real.cosh (2 * r) < c' ^ 2 := by nlinarith
    rw [sub_lt_zero, lt_div_iff₀ hc_pos]; linarith
  have hrhs_eq : (Real.cosh (2 * r') + (1 - 1 / (2 * Real.cosh (2 * r)))) * (c' ^ 2 + 0 ^ 2) +
      Real.cosh (2 * r') * ((-s') ^ 2 + 0 ^ 2) + 2 * Real.sinh (2 * r') * (c' * -s') +
      ((Real.cosh (2 * r') + (1 - 1 / (2 * Real.cosh (2 * r)))) * (0 ^ 2 + c' ^ 2) +
      Real.cosh (2 * r') * (0 ^ 2 + s' ^ 2) + 2 * Real.sinh (2 * r') * (0 - c' * s')) -
      2 * c' ^ 2 = 2 * c' - c' ^ 2 / Real.cosh (2 * r) := by
    change (c' + (1 - 1 / (2 * Real.cosh (2 * r)))) * (c' ^ 2 + 0 ^ 2) +
      c' * ((-s') ^ 2 + 0 ^ 2) + 2 * s' * (c' * -s') +
      ((c' + (1 - 1 / (2 * Real.cosh (2 * r)))) * (0 ^ 2 + c' ^ 2) +
      c' * (0 ^ 2 + s' ^ 2) + 2 * s' * (0 - c' * s')) - 2 * c' ^ 2 =
      2 * c' - c' ^ 2 / Real.cosh (2 * r)
    linear_combination 2 * c' * hc's'
  have hlhs_eq : 2 * |c' * c'| = 2 * c' ^ 2 := by
    rw [abs_of_nonneg (mul_self_nonneg c')]; ring
  rw [hlhs_eq] at hw; linarith

/-- Consequently, for every $r \in \mathbb{R}$, `erratumChannel3 r` is not Gaussian
steering-breaking. -/
theorem erratumChannel3_not_isSteeringBreaking (r : ℝ) :
    ¬ IsSteeringBreaking (erratumChannel3 r) := by
  rw [isSteeringBreaking_def]
  rintro (h | h)
  · exact erratumChannel3_not_isSteeringBreakingAB r h
  · exact erratumChannel3_not_isSteeringBreakingBA r h

/-- Explicit disproof of the unquantified fixed-$r$ statement of Theorem 7 (`\label{TH4}`) for
every $r \in \mathbb{R}$, witnessed by `erratumChannel3 r`. -/
theorem theorem_7_fixed_r_false (r : ℝ) :
    ∃ φ : GaussianChannel (Fin 1),
      (choiSqueezedState φ r ∈ unsteerableABStates 1 1 ∨
        choiSqueezedState φ r ∈ unsteerableBAStates 1 1) ∧
      φ ∉ steeringBreakingChannels (Fin 1) ∧
      ¬ ((φ.noise.map Complex.ofReal -
          Complex.I • (φ.lin * sympForm (Fin 1) * φ.linᵀ).map Complex.ofReal).PosSemidef ∨
        (φ.noise.map Complex.ofReal +
          Complex.I • (sympForm (Fin 1)).map Complex.ofReal).PosSemidef) := by
  refine ⟨erratumChannel3 r, Or.inr ?_, ?_, ?_⟩
  · rw [mem_unsteerableBAStates_iff]
    exact erratumChannel3_choiSqueezed_isUnsteerableBA r
  · rw [mem_steeringBreakingChannels_iff]
    exact erratumChannel3_not_isSteeringBreaking r
  · rintro (h | h)
    · exact erratumChannel3_not_noise_sub_I_conj r h
    · exact erratumChannel3_not_noise_add_I_symp r h

end

end Papers.arxiv_2511_05003
