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

public import PaperLib.InformationTheory.QuantumChannel.SymplecticInfimum
public import Papers.arxiv_2511_05003.SteeringDefs

/-!
# Gaussian Steering-Annihilating Channels (Section III: Theorems 4 & 6, Example 5)

Formalization of Section III's results on Gaussian steering-annihilating channels from Ruifen Ma,
Yanjing Sun, and Xiaofei Qi, *"Several kinds of Gaussian quantum channels related to
Einstein-Podolsky-Rosen steering"*, `arXiv:2511.05003v2`:

- `theorem_4_ab`, `theorem_4_ba`, `theorem_4`: Theorem 4 (`\label{TH3}`), sufficient LMI
  conditions for a bipartite Gaussian channel to belong to
  $\mathcal{GC}^{(m,n)}_{\mathcal{SA}}$.
- `example5Channel`, `example5_steeringAnnihilatingAB`, `example5_stdBipartiteCov_apply`,
  `example5_not_cond1`, `example5_cond2`, and `theorem4_not_necessary`: Example 5 showing
  condition (1) of Theorem 4 is not necessary for $A \to B$ steering annihilation (while condition
  (2) holds for `example5Channel`), together with `theorem4CounterexampleChannel` ($K = \frac{6}{5}
  I_4, M = I_4$) showing `(1) ∨ (2)` is not necessary for $\mathcal{GC}^{(1,1)}_{\mathcal{SA}}$.
- `isSteeringAnnihilatingAB_iff_quadForm`, `isSteeringAnnihilatingBA_iff_quadForm`, `theorem_6`:
  Theorem 6 (`\label{TH301}`), complete quadratic-form characterization of
  $\mathcal{GC}^{(m,n)}_{\mathcal{SA}}$ via `GaussianState.sInf_quadForm`.
-/

namespace Papers.arxiv_2511_05003

open QuantumInformation
open scoped Matrix ComplexOrder

public section

section PrivateHelpers

private lemma skew_partSymp_sub_conj {ι : Type*} [Fintype ι]
    {B₁ B₂ : Matrix ι ι ℝ} (hB₁ : B₁ᵀ = -B₁) (hB₂ : B₂ᵀ = -B₂) (K : Matrix ι ι ℝ) :
    (B₁ - K * B₂ * Kᵀ)ᵀ = -(B₁ - K * B₂ * Kᵀ) := by
  rw [Matrix.transpose_sub, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hB₁, hB₂, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc]
  abel

private lemma quadForm_add_ofReal {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) (w : ι → ℂ) :
    star w ⬝ᵥ (A + B).map Complex.ofReal *ᵥ w =
      star w ⬝ᵥ A.map Complex.ofReal *ᵥ w + star w ⬝ᵥ B.map Complex.ofReal *ᵥ w := by
  have h : (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
    ext i j; simp
  rw [h, Matrix.add_mulVec, dotProduct_add]

private lemma re_apply_cov_quadForm {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (ρ : GaussianState μ) (w : μ × Fin 2 → ℂ) :
    (star w ⬝ᵥ (φ.apply ρ).cov.map Complex.ofReal *ᵥ w).re =
      (star (φ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ
          (φ.linᵀ.map Complex.ofReal *ᵥ w)).re +
        (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re := by
  rw [GaussianChannel.apply_cov, quadForm_add_ofReal, Complex.add_re, quadForm_mul_transpose]

private lemma re_quadForm_ofReal_nonneg {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (w : ι → ℂ) :
    0 ≤ (star w ⬝ᵥ A.map Complex.ofReal *ᵥ w).re := by
  rw [re_dotProduct_mulVec_ofReal]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hA.dotProduct_mulVec_nonneg _)

private lemma two_mul_abs_symp2_le (a b c d : ℝ) :
    2 * |a * d - b * c| ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rcases abs_choice (a * d - b * c) with h | h <;> rw [h]
  · nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  · nlinarith [sq_nonneg (a + d), sq_nonneg (b - c)]

private lemma norm_skew_quadForm_eq {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) (w : ι → ℂ) :
    ‖star w ⬝ᵥ B.map Complex.ofReal *ᵥ w‖ =
      2 * |(fun i ↦ (w i).re) ⬝ᵥ B *ᵥ (fun i ↦ (w i).im)| := by
  rw [dotProduct_mulVec_skew_complex hB w, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]

private lemma norm_partSympAB_quadForm {μ ν : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq ν]
    (w : (μ ⊕ ν) × Fin 2 → ℂ) :
    ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ =
      ‖star (fun q : ν × Fin 2 ↦ w (Sum.inr q.1, q.2)) ⬝ᵥ
        (sympForm ν).map Complex.ofReal *ᵥ (fun q : ν × Fin 2 ↦ w (Sum.inr q.1, q.2))‖ := by
  classical
  rw [dotProduct_mulVec_skew_complex (partSympAB_transpose μ ν),
    dotProduct_mulVec_skew_complex (sympForm_transpose ν)]
  congr 2
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
    partSympAB_apply, sympForm_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]

private lemma norm_partSympBA_quadForm {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν]
    (w : (μ ⊕ ν) × Fin 2 → ℂ) :
    ‖star w ⬝ᵥ (partSympBA μ ν).map Complex.ofReal *ᵥ w‖ =
      ‖star (fun p : μ × Fin 2 ↦ w (Sum.inl p.1, p.2)) ⬝ᵥ
        (sympForm μ).map Complex.ofReal *ᵥ (fun p : μ × Fin 2 ↦ w (Sum.inl p.1, p.2))‖ := by
  classical
  rw [dotProduct_mulVec_skew_complex (partSympBA_transpose μ ν),
    dotProduct_mulVec_skew_complex (sympForm_transpose μ)]
  congr 2
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
    partSympBA_apply, sympForm_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

private lemma norm_sympForm_fin1_quadForm (w : Fin 1 × Fin 2 → ℂ) :
    ‖star w ⬝ᵥ (sympForm (Fin 1)).map Complex.ofReal *ᵥ w‖ =
      2 * |(w (0, 0)).re * (w (0, 1)).im - (w (0, 1)).re * (w (0, 0)).im| := by
  rw [norm_skew_quadForm_eq (sympForm_transpose (Fin 1))]
  congr 1
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, sympForm_apply,
    omegaBlock_apply]
  ring_nf

private lemma re_one_quadForm_fin11 (w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ) :
    (star w ⬝ᵥ (1 : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) _ ℝ).map Complex.ofReal *ᵥ w).re =
      (w (Sum.inl 0, 0)).re ^ 2 + (w (Sum.inl 0, 0)).im ^ 2 +
      (w (Sum.inl 0, 1)).re ^ 2 + (w (Sum.inl 0, 1)).im ^ 2 +
      (w (Sum.inr 0, 0)).re ^ 2 + (w (Sum.inr 0, 0)).im ^ 2 +
      (w (Sum.inr 0, 1)).re ^ 2 + (w (Sum.inr 0, 1)).im ^ 2 := by
  rw [re_dotProduct_mulVec_ofReal]
  simp only [dotProduct, Matrix.one_mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_one]
  ring

private lemma smul_map_ofReal {ι : Type*} (c : ℝ) (A : Matrix ι ι ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]

end PrivateHelpers

/-! ### Section III: Theorem 4 (`\label{TH3}`) — Sufficient Conditions for
$\mathcal{GC}_{\mathcal{SA}}$ -/

/-- Sufficient LMI condition for $A \to B$ Gaussian steering annihilation: if
$M + i(0_{2|\mu|} \oplus \Omega_\nu - K \Omega_{\mu \oplus \nu} K^{\mathrm{T}}) \ge 0$, then
$\phi(K, M, \mathbf{d})$ is $A \to B$ steering-annihilating. -/
theorem isSteeringAnnihilatingAB_of_posSemidef {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {φ : GaussianChannel (μ ⊕ ν)}
    (hφ : (φ.noise.map Complex.ofReal +
      Complex.I • (partSympAB μ ν - φ.lin * sympForm (μ ⊕ ν) * φ.linᵀ).map
        Complex.ofReal).PosSemidef) :
    IsSteeringAnnihilatingAB φ := by
  have hch := (posSemidef_ofReal_add_I_smul_iff φ.isSymm
    (skew_partSymp_sub_conj (partSympAB_transpose μ ν) (sympForm_transpose (μ ⊕ ν)) φ.lin)).mp hφ
  rw [isSteeringAnnihilatingAB_def]
  intro ρ
  rw [isUnsteerableAB_iff_quadForm]
  intro w
  have hsplit : partSympAB μ ν = φ.lin * sympForm (μ ⊕ ν) * φ.linᵀ +
      (partSympAB μ ν - φ.lin * sympForm (μ ⊕ ν) * φ.linᵀ) :=
    (add_sub_cancel _ _).symm
  have hsymp : star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w =
      star (φ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ (sympForm (μ ⊕ ν)).map Complex.ofReal *ᵥ
          (φ.linᵀ.map Complex.ofReal *ᵥ w) +
        star w ⬝ᵥ (partSympAB μ ν - φ.lin * sympForm (μ ⊕ ν) * φ.linᵀ).map
          Complex.ofReal *ᵥ w := by
    conv_lhs => rw [hsplit]
    rw [quadForm_add_ofReal, quadForm_mul_transpose]
  rw [hsymp, re_apply_cov_quadForm]
  exact (norm_add_le _ _).trans (add_le_add (ρ.le_quadForm _) (hch w))

/-- Sufficient LMI condition for $B \to A$ Gaussian steering annihilation: if
$M + i(\Omega_\mu \oplus 0_{2|\nu|} - K \Omega_{\mu \oplus \nu} K^{\mathrm{T}}) \ge 0$, then
$\phi(K, M, \mathbf{d})$ is $B \to A$ steering-annihilating. -/
theorem isSteeringAnnihilatingBA_of_posSemidef {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {φ : GaussianChannel (μ ⊕ ν)}
    (hφ : (φ.noise.map Complex.ofReal +
      Complex.I • (partSympBA μ ν - φ.lin * sympForm (μ ⊕ ν) * φ.linᵀ).map
        Complex.ofReal).PosSemidef) :
    IsSteeringAnnihilatingBA φ := by
  have hch := (posSemidef_ofReal_add_I_smul_iff φ.isSymm
    (skew_partSymp_sub_conj (partSympBA_transpose μ ν) (sympForm_transpose (μ ⊕ ν)) φ.lin)).mp hφ
  rw [isSteeringAnnihilatingBA_def]
  intro ρ
  rw [isUnsteerableBA_iff_quadForm]
  intro w
  have hsplit : partSympBA μ ν = φ.lin * sympForm (μ ⊕ ν) * φ.linᵀ +
      (partSympBA μ ν - φ.lin * sympForm (μ ⊕ ν) * φ.linᵀ) :=
    (add_sub_cancel _ _).symm
  have hsymp : star w ⬝ᵥ (partSympBA μ ν).map Complex.ofReal *ᵥ w =
      star (φ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ (sympForm (μ ⊕ ν)).map Complex.ofReal *ᵥ
          (φ.linᵀ.map Complex.ofReal *ᵥ w) +
        star w ⬝ᵥ (partSympBA μ ν - φ.lin * sympForm (μ ⊕ ν) * φ.linᵀ).map
          Complex.ofReal *ᵥ w := by
    conv_lhs => rw [hsplit]
    rw [quadForm_add_ofReal, quadForm_mul_transpose]
  rw [hsymp, re_apply_cov_quadForm]
  exact (norm_add_le _ _).trans (add_le_add (ρ.le_quadForm _) (hch w))

/-- Theorem 4(1) (`\label{TH3}`, Section III): condition (1) implies
$\phi \in \mathcal{GC}^{(m,n)}_{\mathcal{SA}(A \to B)}$. -/
theorem theorem_4_ab (m n : ℕ) (φ : GaussianChannel (Fin m ⊕ Fin n))
    (h1 : (φ.noise.map Complex.ofReal +
      Complex.I • (partSympAB (Fin m) (Fin n) -
        φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ).map Complex.ofReal).PosSemidef) :
    φ ∈ steeringAnnihilatingABChannels m n := by
  rw [mem_steeringAnnihilatingABChannels_iff]
  exact isSteeringAnnihilatingAB_of_posSemidef h1

/-- Theorem 4(2) (`\label{TH3}`, Section III): condition (2) implies
$\phi \in \mathcal{GC}^{(m,n)}_{\mathcal{SA}(B \to A)}$. -/
theorem theorem_4_ba (m n : ℕ) (φ : GaussianChannel (Fin m ⊕ Fin n))
    (h2 : (φ.noise.map Complex.ofReal +
      Complex.I • (partSympBA (Fin m) (Fin n) -
        φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ).map Complex.ofReal).PosSemidef) :
    φ ∈ steeringAnnihilatingBAChannels m n := by
  rw [mem_steeringAnnihilatingBAChannels_iff]
  exact isSteeringAnnihilatingBA_of_posSemidef h2

/-- Theorem 4 (`\label{TH3}`, Section III): if an $(m+n)$-mode Gaussian channel
$\phi(K,M,\mathbf{d})$ satisfies either
$M + (0_{2m} \oplus i\Omega_n) - iK(\Omega_m \oplus \Omega_n)K^{\mathrm{T}} \ge 0$
or $M + (i\Omega_m \oplus 0_{2n}) - iK(\Omega_m \oplus \Omega_n)K^{\mathrm{T}} \ge 0$, then
$\phi \in \mathcal{GC}^{(m,n)}_{\mathcal{SA}}$. -/
theorem theorem_4 (m n : ℕ) (φ : GaussianChannel (Fin m ⊕ Fin n))
    (h : (φ.noise.map Complex.ofReal +
      Complex.I • (partSympAB (Fin m) (Fin n) -
        φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ).map Complex.ofReal).PosSemidef ∨
      (φ.noise.map Complex.ofReal +
      Complex.I • (partSympBA (Fin m) (Fin n) -
        φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ).map Complex.ofReal).PosSemidef) :
    φ ∈ steeringAnnihilatingChannels m n := by
  rw [mem_steeringAnnihilatingChannels_iff, isSteeringAnnihilating_def]
  rcases h with h1 | h2
  · exact Or.inl (isSteeringAnnihilatingAB_of_posSemidef h1)
  · exact Or.inr (isSteeringAnnihilatingBA_of_posSemidef h2)

/-! ### Section III: Example 5 and Non-Necessity of Theorem 4's Conditions -/

private noncomputable def example5Lin :
    Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ :=
  Matrix.diagonal fun p ↦ match p.1 with | Sum.inl _ => 103 / 100 | Sum.inr _ => 1 / 10

private lemma example5Lin_mul_sympForm_mul_transpose :
    example5Lin * sympForm (Fin 1 ⊕ Fin 1) * example5Linᵀ =
      Matrix.of fun p q ↦
        match p.1, q.1 with
        | Sum.inl 0, Sum.inl 0 => (10609 / 10000 : ℝ) * omegaBlock p.2 q.2
        | Sum.inr 0, Sum.inr 0 => (1 / 100 : ℝ) * omegaBlock p.2 q.2
        | _, _ => 0 := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [example5Lin, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Fin.sum_univ_two, sympForm_apply, omegaBlock_apply] <;> norm_num

/-- Counterexample channel $\phi_1 = \phi(K_1, I_4, \mathbf{d}_1)$ from Example 5 (Section III),
with $K_1 = \mathrm{diag}(1.03, 1.03, 0.1, 0.1)$ and $M_1 = I_4$. -/
noncomputable def example5Channel (d₁ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    GaussianChannel (Fin 1 ⊕ Fin 1) where
  lin := example5Lin
  noise := 1
  disp := d₁
  isSymm := Matrix.isSymm_one
  completePos := by
    have hskew : (sympForm (Fin 1 ⊕ Fin 1) -
        example5Lin * sympForm (Fin 1 ⊕ Fin 1) * example5Linᵀ)ᵀ =
        -(sympForm (Fin 1 ⊕ Fin 1) -
          example5Lin * sympForm (Fin 1 ⊕ Fin 1) * example5Linᵀ) := by
      rw [Matrix.transpose_sub, sympForm_transpose]
      have hconj : (example5Lin * sympForm (Fin 1 ⊕ Fin 1) * example5Linᵀ)ᵀ =
          -(example5Lin * sympForm (Fin 1 ⊕ Fin 1) * example5Linᵀ) := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
          sympForm_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      rw [hconj]; abel
    rw [posSemidef_ofReal_add_I_smul_iff Matrix.isSymm_one hskew]
    intro w
    rw [norm_skew_quadForm_eq hskew, re_one_quadForm_fin11]
    set uA := (w (Sum.inl 0, 0)).re * (w (Sum.inl 0, 1)).im -
      (w (Sum.inl 0, 1)).re * (w (Sum.inl 0, 0)).im
    set uB := (w (Sum.inr 0, 0)).re * (w (Sum.inr 0, 1)).im -
      (w (Sum.inr 0, 1)).re * (w (Sum.inr 0, 0)).im
    have hdot : (fun i ↦ (w i).re) ⬝ᵥ
        (sympForm (Fin 1 ⊕ Fin 1) - example5Lin * sympForm (Fin 1 ⊕ Fin 1) * example5Linᵀ) *ᵥ
        (fun i ↦ (w i).im) =
        (-609 / 10000 : ℝ) * uA + (99 / 100 : ℝ) * uB := by
      simp only [uA, uB, dotProduct, Matrix.mulVec, Matrix.sub_apply,
        example5Lin_mul_sympForm_mul_transpose, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_one, sympForm_apply, omegaBlock_apply]
      norm_num; ring
    have htri : 2 * |(-609 / 10000 : ℝ) * uA + (99 / 100 : ℝ) * uB| ≤
        (609 / 10000 : ℝ) * (2 * |uA|) + (99 / 100 : ℝ) * (2 * |uB|) := by
      calc 2 * |(-609 / 10000 : ℝ) * uA + (99 / 100 : ℝ) * uB|
          ≤ 2 * (|(-609 / 10000 : ℝ) * uA| + |(99 / 100 : ℝ) * uB|) := by
            gcongr; exact abs_add_le _ _
        _ = (609 / 10000 : ℝ) * (2 * |uA|) + (99 / 100 : ℝ) * (2 * |uB|) := by
            rw [abs_mul, abs_mul]; norm_num; ring
    have hA : 2 * |uA| ≤ (w (Sum.inl 0, 0)).re ^ 2 + (w (Sum.inl 0, 1)).re ^ 2 +
        (w (Sum.inl 0, 0)).im ^ 2 + (w (Sum.inl 0, 1)).im ^ 2 :=
      two_mul_abs_symp2_le _ _ _ _
    have hB : 2 * |uB| ≤ (w (Sum.inr 0, 0)).re ^ 2 + (w (Sum.inr 0, 1)).re ^ 2 +
        (w (Sum.inr 0, 0)).im ^ 2 + (w (Sum.inr 0, 1)).im ^ 2 :=
      two_mul_abs_symp2_le _ _ _ _
    have hA_nn : 0 ≤ (w (Sum.inl 0, 0)).re ^ 2 + (w (Sum.inl 0, 1)).re ^ 2 +
        (w (Sum.inl 0, 0)).im ^ 2 + (w (Sum.inl 0, 1)).im ^ 2 := by positivity
    have hB_nn : 0 ≤ (w (Sum.inr 0, 0)).re ^ 2 + (w (Sum.inr 0, 1)).re ^ 2 +
        (w (Sum.inr 0, 0)).im ^ 2 + (w (Sum.inr 0, 1)).im ^ 2 := by positivity
    rw [hdot]
    linarith

@[simp]
theorem example5Channel_lin (d₁ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    (example5Channel d₁).lin =
      Matrix.diagonal fun p ↦ match p.1 with | Sum.inl _ => 103 / 100 | Sum.inr _ => 1 / 10 := by
  rfl

@[simp]
theorem example5Channel_noise (d₁ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    (example5Channel d₁).noise = 1 := by
  rfl

@[simp]
theorem example5Channel_disp (d₁ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    (example5Channel d₁).disp = d₁ := by
  rfl

/-- Example 5 (Section III): $\phi_1 \in \mathcal{GC}^{(1,1)}_{\mathcal{SA}(A \to B)}$ for every
$(1+1)$-mode Gaussian state $\rho$ (even beyond standard form). -/
theorem example5_steeringAnnihilatingAB (d₁ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    example5Channel d₁ ∈ steeringAnnihilatingABChannels 1 1 := by
  rw [mem_steeringAnnihilatingABChannels_iff, isSteeringAnnihilatingAB_def]
  intro ρ
  rw [isUnsteerableAB_iff_quadForm]
  intro w
  rw [norm_partSympAB_quadForm, norm_sympForm_fin1_quadForm]
  have hB : 2 * |(w (Sum.inr 0, 0)).re * (w (Sum.inr 0, 1)).im -
      (w (Sum.inr 0, 1)).re * (w (Sum.inr 0, 0)).im| ≤
      (star w ⬝ᵥ (example5Channel d₁).noise.map Complex.ofReal *ᵥ w).re := by
    rw [example5Channel_noise, re_one_quadForm_fin11]
    have h2 := two_mul_abs_symp2_le (w (Sum.inr 0, 0)).re (w (Sum.inr 0, 1)).re
      (w (Sum.inr 0, 0)).im (w (Sum.inr 0, 1)).im
    linarith [sq_nonneg (w (Sum.inl 0, 0)).re, sq_nonneg (w (Sum.inl 0, 0)).im,
      sq_nonneg (w (Sum.inl 0, 1)).re, sq_nonneg (w (Sum.inl 0, 1)).im]
  rw [re_apply_cov_quadForm]
  have hpsd := re_quadForm_ofReal_nonneg ρ.cov_posSemidef
    ((example5Channel d₁).linᵀ.map Complex.ofReal *ᵥ w)
  linarith

/-- Explicit action of Example 5's channel $\phi_1$ on any standard-form $(1+1)$-mode matrix
$\Gamma(a, b, c, d)$ (Section III, L501–509). -/
theorem example5_stdBipartiteCov_apply (d₁ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) (a b c d : ℝ) :
    (example5Channel d₁).lin * stdBipartiteCov a b c d * (example5Channel d₁).linᵀ +
      (example5Channel d₁).noise =
      stdBipartiteCov ((10609 / 10000 : ℝ) * a + 1) ((1 / 100 : ℝ) * b + 1)
        ((103 / 1000 : ℝ) * c) ((103 / 1000 : ℝ) * d) := by
  ext ⟨i | i, x⟩ ⟨j | j, y⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply] <;> ring

/-- Direct verification of L501–509 for Example 5 on any standard-form covariance matrix
$\Gamma(a,b,c,d)$ satisfying $a \ge 0$, $b \ge 0$, $c^2 \le ab$, and $d^2 \le ab$. -/
theorem example5_stdBipartiteCov_add_partSympAB_posSemidef
    (d₁ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) (hd : d ^ 2 ≤ a * b) :
    (((example5Channel d₁).lin * stdBipartiteCov a b c d * (example5Channel d₁).linᵀ +
      (example5Channel d₁).noise).map Complex.ofReal +
      Complex.I • (partSympAB (Fin 1) (Fin 1)).map Complex.ofReal).PosSemidef := by
  rw [example5_stdBipartiteCov_apply]
  rw [posSemidef_ofReal_add_I_smul_iff (stdBipartiteCov_isSymm _ _ _ _) (partSympAB_transpose _ _)]
  intro w
  rw [norm_partSympAB_quadForm, norm_sympForm_fin1_quadForm, re_dotProduct_mulVec_ofReal]
  have hreal : ∀ u : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ,
      0 ≤ u ⬝ᵥ stdBipartiteCov ((10609 / 10000 : ℝ) * a + 1) ((1 / 100 : ℝ) * b + 1)
          ((103 / 1000 : ℝ) * c) ((103 / 1000 : ℝ) * d) *ᵥ u -
        (u (Sum.inr 0, 0) ^ 2 + u (Sum.inr 0, 1) ^ 2) := by
    intro u
    set x0 := u (Sum.inl 0, 0); set x1 := u (Sum.inl 0, 1)
    set u0 := u (Sum.inr 0, 0); set u1 := u (Sum.inr 0, 1)
    have hval : u ⬝ᵥ stdBipartiteCov ((10609 / 10000 : ℝ) * a + 1) ((1 / 100 : ℝ) * b + 1)
          ((103 / 1000 : ℝ) * c) ((103 / 1000 : ℝ) * d) *ᵥ u - (u0 ^ 2 + u1 ^ 2) =
        x0 ^ 2 + x1 ^ 2 +
          ((10609 / 10000 : ℝ) * a * x0 ^ 2 + 2 * ((103 / 1000 : ℝ) * c) * x0 * u0 +
            (1 / 100 : ℝ) * b * u0 ^ 2) +
          ((10609 / 10000 : ℝ) * a * x1 ^ 2 + 2 * ((103 / 1000 : ℝ) * d) * x1 * u1 +
            (1 / 100 : ℝ) * b * u1 ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_one, stdBipartiteCov_apply]
      norm_num; ring
    rw [hval]
    have hquad : ∀ k x y : ℝ, k ^ 2 ≤ a * b →
        0 ≤ (10609 / 10000 : ℝ) * a * x ^ 2 + 2 * ((103 / 1000 : ℝ) * k) * x * y +
          (1 / 100 : ℝ) * b * y ^ 2 := by
      intro k x y hk
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hk0 : k = 0 := by nlinarith [sq_nonneg k]
        subst hk0; nlinarith [sq_nonneg y]
      · have hmul : 0 ≤ a * ((10609 / 10000 : ℝ) * a * x ^ 2 +
            2 * ((103 / 1000 : ℝ) * k) * x * y + (1 / 100 : ℝ) * b * y ^ 2) := by
          have hid : a * ((10609 / 10000 : ℝ) * a * x ^ 2 +
              2 * ((103 / 1000 : ℝ) * k) * x * y + (1 / 100 : ℝ) * b * y ^ 2) =
              ((103 / 100 : ℝ) * a * x + (1 / 10 : ℝ) * k * y) ^ 2 +
                (1 / 100 : ℝ) * (a * b - k ^ 2) * y ^ 2 := by ring
          rw [hid]
          nlinarith [sq_nonneg ((103 / 100 : ℝ) * a * x + (1 / 10 : ℝ) * k * y), sq_nonneg y]
        exact nonneg_of_mul_nonneg_right hmul ha_pos
    linarith [sq_nonneg x0, sq_nonneg x1, hquad c x0 u0 hc, hquad d x1 u1 hd]
  have hre := hreal (fun i ↦ (w i).re)
  have him := hreal (fun i ↦ (w i).im)
  have h2 := two_mul_abs_symp2_le (w (Sum.inr 0, 0)).re (w (Sum.inr 0, 1)).re
    (w (Sum.inr 0, 0)).im (w (Sum.inr 0, 1)).im
  linarith

/-- Example 5 (Section III): $\phi_1$ fails Theorem 4 condition (1), proving condition (1) is
not necessary for $\mathcal{GC}^{(1,1)}_{\mathcal{SA}(A \to B)}$. -/
theorem example5_not_cond1 (d₁ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    ¬ ((example5Channel d₁).noise.map Complex.ofReal +
      Complex.I • (partSympAB (Fin 1) (Fin 1) -
        (example5Channel d₁).lin * sympForm (Fin 1 ⊕ Fin 1) *
          (example5Channel d₁).linᵀ).map Complex.ofReal).PosSemidef := by
  have hskew : (partSympAB (Fin 1) (Fin 1) -
      (example5Channel d₁).lin * sympForm (Fin 1 ⊕ Fin 1) * (example5Channel d₁).linᵀ)ᵀ =
      -(partSympAB (Fin 1) (Fin 1) -
        (example5Channel d₁).lin * sympForm (Fin 1 ⊕ Fin 1) * (example5Channel d₁).linᵀ) :=
    skew_partSymp_sub_conj (partSympAB_transpose _ _) (sympForm_transpose _) _
  rw [posSemidef_ofReal_add_I_smul_iff (example5Channel d₁).isSymm hskew]
  intro h
  let w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun p ↦
    match p with
    | (Sum.inl 0, 0) => 1
    | (Sum.inl 0, 1) => Complex.I
    | _ => 0
  have hw := h w
  rw [norm_skew_quadForm_eq hskew, example5Channel_noise, re_one_quadForm_fin11] at hw
  have hlin : (example5Channel d₁).lin = example5Lin := by rfl
  have hdot : (fun i ↦ (w i).re) ⬝ᵥ
      (partSympAB (Fin 1) (Fin 1) -
        (example5Channel d₁).lin * sympForm (Fin 1 ⊕ Fin 1) * (example5Channel d₁).linᵀ) *ᵥ
      (fun i ↦ (w i).im) = -10609 / 10000 := by
    rw [hlin, example5Lin_mul_sympForm_mul_transpose]
    simp [w, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    norm_num
  have hre : (w (Sum.inl 0, 0)).re ^ 2 + (w (Sum.inl 0, 0)).im ^ 2 +
      (w (Sum.inl 0, 1)).re ^ 2 + (w (Sum.inl 0, 1)).im ^ 2 +
      (w (Sum.inr 0, 0)).re ^ 2 + (w (Sum.inr 0, 0)).im ^ 2 +
      (w (Sum.inr 0, 1)).re ^ 2 + (w (Sum.inr 0, 1)).im ^ 2 = 2 := by
    simp [w]; norm_num
  rw [hdot, hre] at hw
  norm_num at hw

/-- Example 5's channel $\phi_1$ satisfies Theorem 4 condition (2) (with $I_2 - 0.0609\, i\Omega_1
\ge 0$ and $I_2 - 0.01\, i\Omega_1 \ge 0$), so Example 5 refutes necessity of condition (1) for
$\mathcal{GC}_{\mathcal{SA}(A\to B)}$ rather than necessity of `(1) ∨ (2)`. -/
theorem example5_cond2 (d₁ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    ((example5Channel d₁).noise.map Complex.ofReal +
      Complex.I • (partSympBA (Fin 1) (Fin 1) -
        (example5Channel d₁).lin * sympForm (Fin 1 ⊕ Fin 1) *
          (example5Channel d₁).linᵀ).map Complex.ofReal).PosSemidef := by
  have hskew : (partSympBA (Fin 1) (Fin 1) -
      (example5Channel d₁).lin * sympForm (Fin 1 ⊕ Fin 1) * (example5Channel d₁).linᵀ)ᵀ =
      -(partSympBA (Fin 1) (Fin 1) -
        (example5Channel d₁).lin * sympForm (Fin 1 ⊕ Fin 1) * (example5Channel d₁).linᵀ) :=
    skew_partSymp_sub_conj (partSympBA_transpose _ _) (sympForm_transpose _) _
  rw [posSemidef_ofReal_add_I_smul_iff (example5Channel d₁).isSymm hskew]
  intro w
  rw [norm_skew_quadForm_eq hskew, example5Channel_noise, re_one_quadForm_fin11]
  have hlin : (example5Channel d₁).lin = example5Lin := by rfl
  set uA := (w (Sum.inl 0, 0)).re * (w (Sum.inl 0, 1)).im -
    (w (Sum.inl 0, 1)).re * (w (Sum.inl 0, 0)).im
  set uB := (w (Sum.inr 0, 0)).re * (w (Sum.inr 0, 1)).im -
    (w (Sum.inr 0, 1)).re * (w (Sum.inr 0, 0)).im
  have hdot : (fun i ↦ (w i).re) ⬝ᵥ
      (partSympBA (Fin 1) (Fin 1) -
        (example5Channel d₁).lin * sympForm (Fin 1 ⊕ Fin 1) * (example5Channel d₁).linᵀ) *ᵥ
      (fun i ↦ (w i).im) = (-609 / 10000 : ℝ) * uA + (-1 / 100 : ℝ) * uB := by
    rw [hlin, example5Lin_mul_sympForm_mul_transpose]
    simp only [uA, uB, dotProduct, Matrix.mulVec, Matrix.sub_apply, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, partSympBA_apply,
      omegaBlock_apply]
    norm_num; ring
  have htri : 2 * |(-609 / 10000 : ℝ) * uA + (-1 / 100 : ℝ) * uB| ≤
      (609 / 10000 : ℝ) * (2 * |uA|) + (1 / 100 : ℝ) * (2 * |uB|) := by
    calc 2 * |(-609 / 10000 : ℝ) * uA + (-1 / 100 : ℝ) * uB|
        ≤ 2 * (|(-609 / 10000 : ℝ) * uA| + |(-1 / 100 : ℝ) * uB|) := by
          gcongr; exact abs_add_le _ _
      _ = (609 / 10000 : ℝ) * (2 * |uA|) + (1 / 100 : ℝ) * (2 * |uB|) := by
          rw [abs_mul, abs_mul]; norm_num; ring
  have hA : 2 * |uA| ≤ (w (Sum.inl 0, 0)).re ^ 2 + (w (Sum.inl 0, 1)).re ^ 2 +
      (w (Sum.inl 0, 0)).im ^ 2 + (w (Sum.inl 0, 1)).im ^ 2 :=
    two_mul_abs_symp2_le _ _ _ _
  have hB : 2 * |uB| ≤ (w (Sum.inr 0, 0)).re ^ 2 + (w (Sum.inr 0, 1)).re ^ 2 +
      (w (Sum.inr 0, 0)).im ^ 2 + (w (Sum.inr 0, 1)).im ^ 2 :=
    two_mul_abs_symp2_le _ _ _ _
  have hA_nn : 0 ≤ (w (Sum.inl 0, 0)).re ^ 2 + (w (Sum.inl 0, 1)).re ^ 2 +
      (w (Sum.inl 0, 0)).im ^ 2 + (w (Sum.inl 0, 1)).im ^ 2 := by positivity
  have hB_nn : 0 ≤ (w (Sum.inr 0, 0)).re ^ 2 + (w (Sum.inr 0, 1)).re ^ 2 +
      (w (Sum.inr 0, 0)).im ^ 2 + (w (Sum.inr 0, 1)).im ^ 2 := by positivity
  rw [hdot]
  linarith

/-- Explicit $(1+1)$-mode Gaussian channel $\phi(K, M, \mathbf{d})$ with $K = \frac{6}{5} I_4$ and
$M = I_4$, which is steering-annihilating in both directions while failing both LMI conditions
(1) and (2) of Theorem 4. -/
noncomputable def theorem4CounterexampleChannel (d₁ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    GaussianChannel (Fin 1 ⊕ Fin 1) where
  lin := (6 / 5 : ℝ) • 1
  noise := 1
  disp := d₁
  isSymm := Matrix.isSymm_one
  completePos := by
    have hK : ((6 / 5 : ℝ) • (1 : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) _ ℝ)) *
        sympForm (Fin 1 ⊕ Fin 1) *
        ((6 / 5 : ℝ) • (1 : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) _ ℝ))ᵀ =
        (36 / 25 : ℝ) • sympForm (Fin 1 ⊕ Fin 1) := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul]
      norm_num
    have hdiff : sympForm (Fin 1 ⊕ Fin 1) - (36 / 25 : ℝ) • sympForm (Fin 1 ⊕ Fin 1) =
        (-11 / 25 : ℝ) • sympForm (Fin 1 ⊕ Fin 1) := by
      ext p q
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hskew : ((-11 / 25 : ℝ) • sympForm (Fin 1 ⊕ Fin 1))ᵀ =
        -((-11 / 25 : ℝ) • sympForm (Fin 1 ⊕ Fin 1)) := by
      rw [Matrix.transpose_smul, sympForm_transpose, smul_neg]
    rw [hK, hdiff, posSemidef_ofReal_add_I_smul_iff Matrix.isSymm_one hskew]
    intro w
    have hsmul : star w ⬝ᵥ ((-11 / 25 : ℝ) • sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ w =
        ((-11 / 25 : ℝ) : ℂ) * (star w ⬝ᵥ (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ w) := by
      rw [smul_map_ofReal, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hvac := (posSemidef_ofReal_add_I_smul_iff Matrix.isSymm_one
      (sympForm_transpose (Fin 1 ⊕ Fin 1))).mp
      (by simpa [GaussianState.vacuum_cov] using (GaussianState.vacuum (Fin 1 ⊕ Fin 1)).uncertainty)
      w
    rw [hsmul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h11 : |(-11 / 25 : ℝ)| = 11 / 25 := by norm_num
    rw [h11]
    have hnonneg : 0 ≤ ‖star w ⬝ᵥ (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ w‖ :=
      norm_nonneg _
    linarith

@[simp]
theorem theorem4CounterexampleChannel_lin (d₁ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    (theorem4CounterexampleChannel d₁).lin = (6 / 5 : ℝ) • 1 := by
  rfl

@[simp]
theorem theorem4CounterexampleChannel_noise (d₁ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    (theorem4CounterexampleChannel d₁).noise = 1 := by
  rfl

@[simp]
theorem theorem4CounterexampleChannel_disp (d₁ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    (theorem4CounterexampleChannel d₁).disp = d₁ := by
  rfl

/-- `theorem4CounterexampleChannel` belongs to $\mathcal{GC}^{(1,1)}_{\mathcal{SA}(A\to B)}$
(and hence $\mathcal{GC}^{(1,1)}_{\mathcal{SA}}$), yet violates both LMI conditions (1) and (2)
of Theorem 4. -/
theorem theorem4_not_necessary (d₁ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    theorem4CounterexampleChannel d₁ ∈ steeringAnnihilatingChannels 1 1 ∧
      ¬ ((theorem4CounterexampleChannel d₁).noise.map Complex.ofReal +
          Complex.I • (partSympAB (Fin 1) (Fin 1) -
            (theorem4CounterexampleChannel d₁).lin * sympForm (Fin 1 ⊕ Fin 1) *
              (theorem4CounterexampleChannel d₁).linᵀ).map Complex.ofReal).PosSemidef ∧
      ¬ ((theorem4CounterexampleChannel d₁).noise.map Complex.ofReal +
          Complex.I • (partSympBA (Fin 1) (Fin 1) -
            (theorem4CounterexampleChannel d₁).lin * sympForm (Fin 1 ⊕ Fin 1) *
              (theorem4CounterexampleChannel d₁).linᵀ).map Complex.ofReal).PosSemidef := by
  have hK : (theorem4CounterexampleChannel d₁).lin * sympForm (Fin 1 ⊕ Fin 1) *
      (theorem4CounterexampleChannel d₁).linᵀ = (36 / 25 : ℝ) • sympForm (Fin 1 ⊕ Fin 1) := by
    rw [theorem4CounterexampleChannel_lin, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num
  have hSA : theorem4CounterexampleChannel d₁ ∈ steeringAnnihilatingChannels 1 1 := by
    rw [mem_steeringAnnihilatingChannels_iff, isSteeringAnnihilating_def]
    left
    rw [isSteeringAnnihilatingAB_def]
    intro ρ
    rw [isUnsteerableAB_iff_quadForm]
    intro w
    have hρ := ρ.le_quadForm ((theorem4CounterexampleChannel d₁).linᵀ.map Complex.ofReal *ᵥ w)
    rw [← quadForm_mul_transpose, hK] at hρ
    have hsmul : star w ⬝ᵥ ((36 / 25 : ℝ) • sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ w =
        ((36 / 25 : ℝ) : ℂ) * (star w ⬝ᵥ (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ w) := by
      rw [smul_map_ofReal, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hsmul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 36 / 25)] at hρ
    have hsplit : star w ⬝ᵥ (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ w =
        star w ⬝ᵥ (partSympBA (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w +
          star w ⬝ᵥ (partSympAB (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w := by
      conv_lhs => rw [← partSympBA_add_partSympAB (Fin 1) (Fin 1)]
      rw [quadForm_add_ofReal]
    have htri : ‖star w ⬝ᵥ (partSympAB (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w‖ ≤
        ‖star w ⬝ᵥ (partSympBA (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w‖ +
          ‖star w ⬝ᵥ (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ w‖ := by
      have hsub : star w ⬝ᵥ (partSympAB (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w =
          star w ⬝ᵥ (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ w -
            star w ⬝ᵥ (partSympBA (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w := by
        rw [hsplit]; ring
      rw [hsub]
      calc ‖star w ⬝ᵥ (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ w -
              star w ⬝ᵥ (partSympBA (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w‖
          ≤ ‖star w ⬝ᵥ (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ w‖ +
              ‖star w ⬝ᵥ (partSympBA (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have hBA_le : ‖star w ⬝ᵥ (partSympBA (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w‖ ≤
        (star w ⬝ᵥ (theorem4CounterexampleChannel d₁).noise.map Complex.ofReal *ᵥ w).re := by
      rw [norm_partSympBA_quadForm, norm_sympForm_fin1_quadForm,
        theorem4CounterexampleChannel_noise, re_one_quadForm_fin11]
      have h2 := two_mul_abs_symp2_le (w (Sum.inl 0, 0)).re (w (Sum.inl 0, 1)).re
        (w (Sum.inl 0, 0)).im (w (Sum.inl 0, 1)).im
      linarith [sq_nonneg (w (Sum.inr 0, 0)).re, sq_nonneg (w (Sum.inr 0, 0)).im,
        sq_nonneg (w (Sum.inr 0, 1)).re, sq_nonneg (w (Sum.inr 0, 1)).im]
    rw [re_apply_cov_quadForm]
    have hsymp_nn : 0 ≤ ‖star w ⬝ᵥ (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ w‖ :=
      norm_nonneg _
    linarith
  refine ⟨hSA, ?_, ?_⟩
  · have hskew := skew_partSymp_sub_conj (partSympAB_transpose (Fin 1) (Fin 1))
      (sympForm_transpose (Fin 1 ⊕ Fin 1)) (theorem4CounterexampleChannel d₁).lin
    rw [posSemidef_ofReal_add_I_smul_iff (theorem4CounterexampleChannel d₁).isSymm hskew]
    intro h
    let w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun p ↦
      match p with | (Sum.inl 0, 0) => 1 | (Sum.inl 0, 1) => Complex.I | _ => 0
    have hw := h w
    rw [norm_skew_quadForm_eq hskew, theorem4CounterexampleChannel_noise, re_one_quadForm_fin11,
      hK] at hw
    have hdot : (fun i ↦ (w i).re) ⬝ᵥ
        (partSympAB (Fin 1) (Fin 1) - (36 / 25 : ℝ) • sympForm (Fin 1 ⊕ Fin 1)) *ᵥ
        (fun i ↦ (w i).im) = -36 / 25 := by
      simp [w, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Fin.sum_univ_two, sympForm_apply, omegaBlock_apply]
      norm_num
    have hre : (w (Sum.inl 0, 0)).re ^ 2 + (w (Sum.inl 0, 0)).im ^ 2 +
        (w (Sum.inl 0, 1)).re ^ 2 + (w (Sum.inl 0, 1)).im ^ 2 +
        (w (Sum.inr 0, 0)).re ^ 2 + (w (Sum.inr 0, 0)).im ^ 2 +
        (w (Sum.inr 0, 1)).re ^ 2 + (w (Sum.inr 0, 1)).im ^ 2 = 2 := by
      simp [w]; norm_num
    rw [hdot, hre] at hw
    norm_num at hw
  · have hskew := skew_partSymp_sub_conj (partSympBA_transpose (Fin 1) (Fin 1))
      (sympForm_transpose (Fin 1 ⊕ Fin 1)) (theorem4CounterexampleChannel d₁).lin
    rw [posSemidef_ofReal_add_I_smul_iff (theorem4CounterexampleChannel d₁).isSymm hskew]
    intro h
    let w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun p ↦
      match p with | (Sum.inr 0, 0) => 1 | (Sum.inr 0, 1) => Complex.I | _ => 0
    have hw := h w
    rw [norm_skew_quadForm_eq hskew, theorem4CounterexampleChannel_noise, re_one_quadForm_fin11,
      hK] at hw
    have hdot : (fun i ↦ (w i).re) ⬝ᵥ
        (partSympBA (Fin 1) (Fin 1) - (36 / 25 : ℝ) • sympForm (Fin 1 ⊕ Fin 1)) *ᵥ
        (fun i ↦ (w i).im) = -36 / 25 := by
      simp [w, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Fin.sum_univ_two, sympForm_apply, omegaBlock_apply]
      norm_num
    have hre : (w (Sum.inl 0, 0)).re ^ 2 + (w (Sum.inl 0, 0)).im ^ 2 +
        (w (Sum.inl 0, 1)).re ^ 2 + (w (Sum.inl 0, 1)).im ^ 2 +
        (w (Sum.inr 0, 0)).re ^ 2 + (w (Sum.inr 0, 0)).im ^ 2 +
        (w (Sum.inr 0, 1)).re ^ 2 + (w (Sum.inr 0, 1)).im ^ 2 = 2 := by
      simp [w]; norm_num
    rw [hdot, hre] at hw
    norm_num at hw

/-! ### Section III & Appendix: Theorem 6 (`\label{TH301}`) — Characterization of
$\mathcal{GC}_{\mathcal{SA}}$ -/

/-- Polymorphic quadratic-form characterization of $A \to B$ Gaussian steering annihilation
(Theorem 6, Eq. `\eqref{N61}`): $\phi \in \mathcal{GC}_{\mathcal{SA}(A\to B)}$ iff
$\mathrm{Re}(\mathbf{w}^{\dagger} M \mathbf{w}) + |\mathbf{w}^{\dagger} K \Omega_{\mu\oplus\nu}
K^{\mathrm{T}} \mathbf{w}| \ge |\mathbf{w}^{\dagger} (0 \oplus \Omega_\nu) \mathbf{w}|$ for all
$\mathbf{w}$. -/
theorem isSteeringAnnihilatingAB_iff_quadForm {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) :
    IsSteeringAnnihilatingAB φ ↔
      ∀ w : (μ ⊕ ν) × Fin 2 → ℂ,
        ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ ≤
          (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re +
            ‖star w ⬝ᵥ (φ.lin * sympForm (μ ⊕ ν) * φ.linᵀ).map Complex.ofReal *ᵥ w‖ := by
  rw [isSteeringAnnihilatingAB_def]
  constructor
  · intro hφ w
    let u : (μ ⊕ ν) × Fin 2 → ℂ := φ.linᵀ.map Complex.ofReal *ᵥ w
    let S : Set ℝ :=
      { r : ℝ | ∃ ρ : GaussianState (μ ⊕ ν), r = (star u ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ u).re }
    have hS_ne : S.Nonempty := ⟨_, GaussianState.vacuum (μ ⊕ ν), rfl⟩
    have hlb : ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ -
        (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro r ⟨ρ, rfl⟩
      have hρ := (isUnsteerableAB_iff_quadForm (φ.apply ρ)).mp (hφ ρ) w
      rw [re_apply_cov_quadForm] at hρ
      linarith
    rw [GaussianState.sInf_quadForm (μ ⊕ ν) u, ← quadForm_mul_transpose φ.lin (sympForm (μ ⊕ ν)) w]
      at hlb
    linarith
  · intro hw ρ
    rw [isUnsteerableAB_iff_quadForm]
    intro w
    rw [re_apply_cov_quadForm]
    have hρ := ρ.le_quadForm (φ.linᵀ.map Complex.ofReal *ᵥ w)
    rw [← quadForm_mul_transpose φ.lin (sympForm (μ ⊕ ν)) w] at hρ
    linarith [hw w]

/-- Polymorphic quadratic-form characterization of $B \to A$ Gaussian steering annihilation
(Theorem 6, Eq. `\eqref{N611}`). -/
theorem isSteeringAnnihilatingBA_iff_quadForm {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) :
    IsSteeringAnnihilatingBA φ ↔
      ∀ w : (μ ⊕ ν) × Fin 2 → ℂ,
        ‖star w ⬝ᵥ (partSympBA μ ν).map Complex.ofReal *ᵥ w‖ ≤
          (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re +
            ‖star w ⬝ᵥ (φ.lin * sympForm (μ ⊕ ν) * φ.linᵀ).map Complex.ofReal *ᵥ w‖ := by
  rw [isSteeringAnnihilatingBA_def]
  constructor
  · intro hφ w
    let u : (μ ⊕ ν) × Fin 2 → ℂ := φ.linᵀ.map Complex.ofReal *ᵥ w
    let S : Set ℝ :=
      { r : ℝ | ∃ ρ : GaussianState (μ ⊕ ν), r = (star u ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ u).re }
    have hS_ne : S.Nonempty := ⟨_, GaussianState.vacuum (μ ⊕ ν), rfl⟩
    have hlb : ‖star w ⬝ᵥ (partSympBA μ ν).map Complex.ofReal *ᵥ w‖ -
        (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro r ⟨ρ, rfl⟩
      have hρ := (isUnsteerableBA_iff_quadForm (φ.apply ρ)).mp (hφ ρ) w
      rw [re_apply_cov_quadForm] at hρ
      linarith
    rw [GaussianState.sInf_quadForm (μ ⊕ ν) u, ← quadForm_mul_transpose φ.lin (sympForm (μ ⊕ ν)) w]
      at hlb
    linarith
  · intro hw ρ
    rw [isUnsteerableBA_iff_quadForm]
    intro w
    rw [re_apply_cov_quadForm]
    have hρ := ρ.le_quadForm (φ.linᵀ.map Complex.ofReal *ᵥ w)
    rw [← quadForm_mul_transpose φ.lin (sympForm (μ ⊕ ν)) w] at hρ
    linarith [hw w]

/-- Theorem 6 (`\label{TH301}`, Section III): an $(m+n)$-mode Gaussian channel
$\phi(K,M,\mathbf{d})$ belongs to $\mathcal{GC}^{(m,n)}_{\mathcal{SA}}$ if and only if either Eq.
`\eqref{N61}` or Eq. `\eqref{N611}` holds for all $\mathbf{w} \in \mathbb{C}^{2(m+n)}$. -/
theorem theorem_6 (m n : ℕ) (φ : GaussianChannel (Fin m ⊕ Fin n)) :
    φ ∈ steeringAnnihilatingChannels m n ↔
      (∀ w : (Fin m ⊕ Fin n) × Fin 2 → ℂ,
        ‖star w ⬝ᵥ (partSympAB (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ ≤
          (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re +
            ‖star w ⬝ᵥ (φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ).map
              Complex.ofReal *ᵥ w‖) ∨
      (∀ w : (Fin m ⊕ Fin n) × Fin 2 → ℂ,
        ‖star w ⬝ᵥ (partSympBA (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ ≤
          (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re +
            ‖star w ⬝ᵥ (φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ).map
              Complex.ofReal *ᵥ w‖) := by
  rw [mem_steeringAnnihilatingChannels_iff, isSteeringAnnihilating_def,
    isSteeringAnnihilatingAB_iff_quadForm, isSteeringAnnihilatingBA_iff_quadForm]

end

end Papers.arxiv_2511_05003
