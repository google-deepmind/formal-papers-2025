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

public import Papers.arxiv_2511_05003.SteeringAnnihilating

/-!
# Gaussian Steering-Breaking Channels (Section III)

Formalization of Section III's results on Gaussian steering-breaking channels and channel
composition from Ruifen Ma, Yanjing Sun, and Xiaofei Qi, *"Several kinds of Gaussian quantum
channels related to Einstein-Podolsky-Rosen steering"*, `arXiv:2511.05003v2`:

- `tensorId_isUnsteerableChannelAB`, `tensorId_isUnsteerableChannelBA`,
  `IsSteeringAnnihilating.comp_right`, `IsSteeringBreaking.comp_right`,
  `IsSteeringBreaking.comp_left`, `proposition_3`: Proposition 3 (`\label{P1}`).
- `isSteeringBreakingAB_iff`, `isSteeringBreakingAB_iff_choi`,
  `isSteeringBreakingAB_iff_exists_ne_zero`, `isSteeringBreakingBA_iff`,
  `isSteeringBreakingBA_iff_choi`, `isSteeringBreaking_iff`, `theorem_7`:
  Theorem 7 (`\label{TH4}`), inverse-free characterization of
  $\mathcal{GC}^{(N)}_{\mathcal{SB}}$ via the squeezed Choi state `choiSqueezedState` and the
  LMIs $M - i K\Omega_N K^{\mathrm{T}} \ge 0$ and $M + i\Omega_N \ge 0$.
-/

namespace Papers.arxiv_2511_05003

open QuantumInformation
open scoped Matrix ComplexOrder

public section

section PrivateHelpers

private lemma skew_conj_sympForm {μ : Type*} [Fintype μ] [DecidableEq μ]
    (K : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) :
    (K * sympForm μ * Kᵀ)ᵀ = -(K * sympForm μ * Kᵀ) := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    sympForm_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

private lemma map_add_ofReal {ι : Type*} (A B : Matrix ι ι ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
  ext i j; simp

private lemma map_sub_ofReal {ι : Type*} (A B : Matrix ι ι ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by
  ext i j; simp

private lemma map_neg_ofReal {ι : Type*} (A : Matrix ι ι ℝ) :
    (-A).map Complex.ofReal = -(A.map Complex.ofReal) := by
  ext i j; simp

private lemma map_mul_ofReal {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma map_one_ofReal {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).map Complex.ofReal = 1 := by
  ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp

private lemma star_ofReal_smul_dotProduct {ι : Type*} [Fintype ι] (k : ℝ) (x y : ι → ℂ) :
    star ((k : ℂ) • x) ⬝ᵥ y = (k : ℂ) * (star x ⬝ᵥ y) := by
  simp [dotProduct, Finset.mul_sum, mul_assoc]

private lemma ofReal_smul_dotProduct {ι : Type*} [Fintype ι] (k : ℝ) (x y : ι → ℂ) :
    ((k : ℂ) • x) ⬝ᵥ y = (k : ℂ) * (x ⬝ᵥ y) := by
  simp [dotProduct, Finset.mul_sum, mul_assoc]

private lemma dotProduct_ofReal_smul {ι : Type*} [Fintype ι] (k : ℝ) (x y : ι → ℂ) :
    x ⬝ᵥ ((k : ℂ) • y) = (k : ℂ) * (x ⬝ᵥ y) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma mulVec_ofReal_smul {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (k : ℝ) (x : ι → ℂ) :
    M *ᵥ ((k : ℂ) • x) = (k : ℂ) • (M *ᵥ x) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma quadForm_add_ofReal {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) (w : ι → ℂ) :
    star w ⬝ᵥ (A + B).map Complex.ofReal *ᵥ w =
      star w ⬝ᵥ A.map Complex.ofReal *ᵥ w + star w ⬝ᵥ B.map Complex.ofReal *ᵥ w := by
  rw [map_add_ofReal, Matrix.add_mulVec, dotProduct_add]

private lemma re_quadForm_ofReal_nonneg {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (w : ι → ℂ) :
    0 ≤ (star w ⬝ᵥ A.map Complex.ofReal *ᵥ w).re := by
  rw [re_dotProduct_mulVec_ofReal]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hA.dotProduct_mulVec_nonneg _)

private lemma re_apply_cov_quadForm {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (ρ : GaussianState μ) (w : μ × Fin 2 → ℂ) :
    (star w ⬝ᵥ (φ.apply ρ).cov.map Complex.ofReal *ᵥ w).re =
      (star (φ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ
          (φ.linᵀ.map Complex.ofReal *ᵥ w)).re +
        (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re := by
  rw [GaussianChannel.apply_cov, quadForm_add_ofReal, Complex.add_re, quadForm_mul_transpose]

private lemma norm_skew_quadForm_eq {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) (w : ι → ℂ) :
    ‖star w ⬝ᵥ B.map Complex.ofReal *ᵥ w‖ =
      2 * |(fun i ↦ (w i).re) ⬝ᵥ B *ᵥ (fun i ↦ (w i).im)| := by
  rw [dotProduct_mulVec_skew_complex hB w, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]

private lemma submatrix_equiv_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M N : Matrix κ κ ℝ) (e : ι ≃ κ) :
    M.submatrix e e * N.submatrix e e = (M * N).submatrix e e := by
  ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact e.sum_comp fun k ↦ M (e i) k * N k (e j)

private lemma sympForm_submatrix_prodCongr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) :
    (sympForm α).submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr e (.refl _)) =
      sympForm β := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [sympForm_apply]

private lemma norm_skew_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B : Matrix κ κ ℝ} (hB : Bᵀ = -B) (e : ι ≃ κ) (w : ι → ℂ) :
    ‖star w ⬝ᵥ (B.submatrix e e).map Complex.ofReal *ᵥ w‖ =
      ‖star (w ∘ e.symm) ⬝ᵥ B.map Complex.ofReal *ᵥ (w ∘ e.symm)‖ := by
  have hskew : (B.submatrix e e)ᵀ = -B.submatrix e e := by
    ext i j; simpa using congr_fun₂ hB (e i) (e j)
  rw [norm_skew_quadForm_eq hskew, norm_skew_quadForm_eq hB]
  congr 2
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply,
    Finset.mul_sum]
  rw [← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Equiv.sum_comp e.symm]; simp

private lemma star_dotProduct_self_im {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).im = 0 := by
  classical
  simpa [Matrix.one_mulVec] using im_dotProduct_mulVec_ofReal_symm (Matrix.isSymm_one (n := ι)) v

private lemma star_dotProduct_star_left {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp [dotProduct, mul_comm]

private lemma star_mulVec_dotProduct_ofReal {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (v w : ι → ℂ) :
    star (A.map Complex.ofReal *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ Aᵀ.map Complex.ofReal *ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, Complex.star_def,
    Matrix.map_apply, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private def relabelState {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : GaussianState α) (e : α ≃ β) : GaussianState β where
  cov := ρ.cov.submatrix (Equiv.prodCongr e.symm (.refl _)) (Equiv.prodCongr e.symm (.refl _))
  mean := ρ.mean ∘ Equiv.prodCongr e.symm (.refl _)
  isSymm := by ext ⟨i, a⟩ ⟨j, b⟩; simpa using ρ.isSymm.apply (e.symm i, a) (e.symm j, b)
  uncertainty := by
    have hSymm : (ρ.cov.submatrix
        (Equiv.prodCongr e.symm (.refl _)) (Equiv.prodCongr e.symm (.refl _))).IsSymm := by
      ext ⟨i, a⟩ ⟨j, b⟩; simpa using ρ.isSymm.apply (e.symm i, a) (e.symm j, b)
    rw [posSemidef_ofReal_add_I_smul_iff hSymm (sympForm_transpose β)]
    intro w
    rw [re_dotProduct_submatrix_equiv ρ.cov (Equiv.prodCongr e.symm (.refl _)) w,
      ← sympForm_submatrix_prodCongr (α := α) e.symm,
      norm_skew_submatrix_equiv (sympForm_transpose α) (Equiv.prodCongr e.symm (.refl _)) w]
    exact ρ.le_quadForm _

@[simp]
private lemma relabelState_cov {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : GaussianState α) (e : α ≃ β) :
    (relabelState ρ e).cov =
      ρ.cov.submatrix (Equiv.prodCongr e.symm (.refl _)) (Equiv.prodCongr e.symm (.refl _)) := by
  rfl

private lemma tensorId_relabelRight_cov {μ ν₁ ν₂ : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν₁] [DecidableEq ν₁] [Fintype ν₂] [DecidableEq ν₂]
    (φ : GaussianChannel μ) (ρ : GaussianState (μ ⊕ ν₁)) (e : ν₁ ≃ ν₂) :
    ((φ.tensorId ν₂).apply (relabelState ρ (Equiv.sumCongr (.refl μ) e))).cov =
      (relabelState ((φ.tensorId ν₁).apply ρ) (Equiv.sumCongr (.refl μ) e)).cov := by
  let f : (μ ⊕ ν₂) × Fin 2 ≃ (μ ⊕ ν₁) × Fin 2 :=
    Equiv.prodCongr (Equiv.sumCongr (.refl μ) e).symm (.refl _)
  have hlin : (φ.tensorId ν₂).lin = (φ.tensorId ν₁).lin.submatrix f f := by
    ext ⟨i | j, a⟩ ⟨k | l, b⟩ <;>
      simp [f, GaussianChannel.tensorId_lin, Matrix.one_apply, Prod.mk.injEq]
  have hnoise : (φ.tensorId ν₂).noise = (φ.tensorId ν₁).noise.submatrix f f := by
    ext ⟨i | j, a⟩ ⟨k | l, b⟩ <;> simp [f, GaussianChannel.tensorId_noise]
  simp only [GaussianChannel.apply_cov, relabelState_cov]
  change (φ.tensorId ν₂).lin * ρ.cov.submatrix f f * (φ.tensorId ν₂).linᵀ +
      (φ.tensorId ν₂).noise =
    ((φ.tensorId ν₁).lin * ρ.cov * (φ.tensorId ν₁).linᵀ + (φ.tensorId ν₁).noise).submatrix f f
  rw [hlin, hnoise, Matrix.transpose_submatrix, submatrix_equiv_mul, submatrix_equiv_mul]
  rfl

private lemma relabelRight_quadForm_iff {μ ν₁ ν₂ : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν₁] [DecidableEq ν₁] [Fintype ν₂] [DecidableEq ν₂]
    (σ : GaussianState (μ ⊕ ν₁)) (e : ν₁ ≃ ν₂)
    {B₁ : Matrix ((μ ⊕ ν₁) × Fin 2) ((μ ⊕ ν₁) × Fin 2) ℝ}
    {B₂ : Matrix ((μ ⊕ ν₂) × Fin 2) ((μ ⊕ ν₂) × Fin 2) ℝ}
    (hB₁ : B₁ᵀ = -B₁)
    (hps : B₁.submatrix (Equiv.prodCongr (Equiv.sumCongr (.refl μ) e).symm (.refl _))
      (Equiv.prodCongr (Equiv.sumCongr (.refl μ) e).symm (.refl _)) = B₂) :
    (∀ w, ‖star w ⬝ᵥ B₂.map Complex.ofReal *ᵥ w‖ ≤
        (star w ⬝ᵥ (relabelState σ (Equiv.sumCongr (.refl μ) e)).cov.map Complex.ofReal *ᵥ w).re) ↔
      (∀ w, ‖star w ⬝ᵥ B₁.map Complex.ofReal *ᵥ w‖ ≤
        (star w ⬝ᵥ σ.cov.map Complex.ofReal *ᵥ w).re) := by
  let f : (μ ⊕ ν₂) × Fin 2 ≃ (μ ⊕ ν₁) × Fin 2 :=
    Equiv.prodCongr (Equiv.sumCongr (.refl μ) e).symm (.refl _)
  constructor
  · intro h w
    have hw := h (w ∘ f)
    change _ ≤ (star (w ∘ f) ⬝ᵥ (σ.cov.submatrix f f).map Complex.ofReal *ᵥ (w ∘ f)).re at hw
    rw [re_dotProduct_submatrix_equiv σ.cov f (w ∘ f), ← hps,
      norm_skew_submatrix_equiv hB₁ f (w ∘ f)] at hw
    have hcomp : (w ∘ f) ∘ f.symm = w := by ext p; simp
    simpa [hcomp] using hw
  · intro h w
    change _ ≤ (star w ⬝ᵥ (σ.cov.submatrix f f).map Complex.ofReal *ᵥ w).re
    rw [re_dotProduct_submatrix_equiv σ.cov f w, ← hps, norm_skew_submatrix_equiv hB₁ f w]
    exact h (w ∘ f.symm)

private lemma isUnsteerableAB_relabelRight {μ ν₁ ν₂ : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν₁] [DecidableEq ν₁] [Fintype ν₂] [DecidableEq ν₂]
    (σ : GaussianState (μ ⊕ ν₁)) (e : ν₁ ≃ ν₂) :
    IsUnsteerableAB (relabelState σ (Equiv.sumCongr (.refl μ) e)) ↔ IsUnsteerableAB σ := by
  rw [isUnsteerableAB_iff_quadForm, isUnsteerableAB_iff_quadForm]
  refine relabelRight_quadForm_iff σ e (partSympAB_transpose μ ν₁) ?_
  ext ⟨i | j, a⟩ ⟨k | l, b⟩ <;> simp [partSympAB_apply]

private lemma isUnsteerableBA_relabelRight {μ ν₁ ν₂ : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν₁] [DecidableEq ν₁] [Fintype ν₂] [DecidableEq ν₂]
    (σ : GaussianState (μ ⊕ ν₁)) (e : ν₁ ≃ ν₂) :
    IsUnsteerableBA (relabelState σ (Equiv.sumCongr (.refl μ) e)) ↔ IsUnsteerableBA σ := by
  rw [isUnsteerableBA_iff_quadForm, isUnsteerableBA_iff_quadForm]
  refine relabelRight_quadForm_iff σ e (partSympBA_transpose μ ν₁) ?_
  ext ⟨i | j, a⟩ ⟨k | l, b⟩ <;> simp [partSympBA_apply]

private def joinVec {μ ν : Type*} (wA : μ × Fin 2 → ℂ) (wB : ν × Fin 2 → ℂ) :
    (μ ⊕ ν) × Fin 2 → ℂ
  | (Sum.inl i, a) => wA (i, a)
  | (Sum.inr j, a) => wB (j, a)

private lemma joinVec_partSympAB_quadForm {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    (wA : μ × Fin 2 → ℂ) (wB : ν × Fin 2 → ℂ) :
    ‖star (joinVec wA wB) ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ joinVec wA wB‖ =
      ‖star wB ⬝ᵥ (sympForm ν).map Complex.ofReal *ᵥ wB‖ := by
  classical
  rw [dotProduct_mulVec_skew_complex (partSympAB_transpose μ ν),
    dotProduct_mulVec_skew_complex (sympForm_transpose ν)]
  congr 2
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
    partSympAB_apply, sympForm_apply, joinVec, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]

private lemma joinVec_partSympBA_quadForm {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (wA : μ × Fin 2 → ℂ) (wB : ν × Fin 2 → ℂ) :
    ‖star (joinVec wA wB) ⬝ᵥ (partSympBA μ ν).map Complex.ofReal *ᵥ joinVec wA wB‖ =
      ‖star wA ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ wA‖ := by
  classical
  rw [dotProduct_mulVec_skew_complex (partSympBA_transpose μ ν),
    dotProduct_mulVec_skew_complex (sympForm_transpose μ)]
  congr 2
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
    partSympBA_apply, sympForm_apply, joinVec, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

private lemma joinVec_sympForm_quadForm {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (uA : μ × Fin 2 → ℂ) (uB : ν × Fin 2 → ℂ) :
    star (joinVec uA uB) ⬝ᵥ (sympForm (μ ⊕ ν)).map Complex.ofReal *ᵥ joinVec uA uB =
      star uA ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ uA +
        star uB ⬝ᵥ (sympForm ν).map Complex.ofReal *ᵥ uB := by
  rw [← partSympBA_add_partSympAB μ ν, quadForm_add_ofReal]
  have hBA : star (joinVec uA uB) ⬝ᵥ (partSympBA μ ν).map Complex.ofReal *ᵥ joinVec uA uB =
      star uA ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ uA := by
    rw [dotProduct_mulVec_skew_complex (partSympBA_transpose μ ν),
      dotProduct_mulVec_skew_complex (sympForm_transpose μ)]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
      partSympBA_apply, sympForm_apply, joinVec, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero]
  have hAB : star (joinVec uA uB) ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ joinVec uA uB =
      star uB ⬝ᵥ (sympForm ν).map Complex.ofReal *ᵥ uB := by
    rw [dotProduct_mulVec_skew_complex (partSympAB_transpose μ ν),
      dotProduct_mulVec_skew_complex (sympForm_transpose ν)]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
      partSympAB_apply, sympForm_apply, joinVec, zero_mul, mul_zero, Finset.sum_const_zero,
      zero_add]
  rw [hBA, hAB]

private lemma joinVec_tensorId_noise_quadForm {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel μ) (wA : μ × Fin 2 → ℂ) (wB : ν × Fin 2 → ℂ) :
    (star (joinVec wA wB) ⬝ᵥ (φ.tensorId ν).noise.map Complex.ofReal *ᵥ joinVec wA wB).re =
      (star wA ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ wA).re := by
  rw [re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal]
  simp only [dotProduct, Matrix.mulVec, GaussianChannel.tensorId_noise, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Fintype.sum_sum_type, bipartitePhaseEquiv_inl, bipartitePhaseEquiv_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, joinVec, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero]

private lemma joinVec_tensorId_lin_transpose_mulVec {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel μ) (wA : μ × Fin 2 → ℂ) (wB : ν × Fin 2 → ℂ) :
    (φ.tensorId ν).linᵀ.map Complex.ofReal *ᵥ joinVec wA wB =
      joinVec (φ.linᵀ.map Complex.ofReal *ᵥ wA) wB := by
  ext ⟨i | j, a⟩
  · simp [Matrix.mulVec, dotProduct, GaussianChannel.tensorId_lin, joinVec,
      Fintype.sum_prod_type, Fintype.sum_sum_type]
  · fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, GaussianChannel.tensorId_lin, joinVec,
        Fintype.sum_prod_type, Fintype.sum_sum_type, Matrix.one_apply, Fin.sum_univ_two,
        apply_ite Complex.ofReal, ite_mul, Finset.sum_ite_eq']

private lemma star_joinVec_fromBlocks_mulVec_joinVec {μ : Type*} [Fintype μ]
    (A B C D : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (u v : μ × Fin 2 → ℂ) :
    star (joinVec u v) ⬝ᵥ
        ((Matrix.fromBlocks A B C D).submatrix
          (bipartitePhaseEquiv μ μ) (bipartitePhaseEquiv μ μ)).map Complex.ofReal *ᵥ joinVec u v =
      star u ⬝ᵥ A.map Complex.ofReal *ᵥ u + star u ⬝ᵥ B.map Complex.ofReal *ᵥ v +
        star v ⬝ᵥ C.map Complex.ofReal *ᵥ u + star v ⬝ᵥ D.map Complex.ofReal *ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, bipartitePhaseEquiv_inl, bipartitePhaseEquiv_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Pi.star_apply, joinVec, Matrix.map_apply, mul_add]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
  abel

private lemma choiSqueezedState_cov_quadForm {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (r : ℝ) (wA wB : μ × Fin 2 → ℂ) :
    (star (joinVec wA wB) ⬝ᵥ
        (choiSqueezedState φ r).cov.map Complex.ofReal *ᵥ joinVec wA wB).re =
      (star wA ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ wA).re +
        Real.cosh (2 * r) * (star ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ wA) ⬝ᵥ
          ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ wA)).re +
        Real.cosh (2 * r) * (star wB ⬝ᵥ wB).re +
        2 * Real.sinh (2 * r) *
          (star ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ wA) ⬝ᵥ wB).re := by
  rw [choiSqueezedState_def, re_apply_cov_quadForm, joinVec_tensorId_noise_quadForm,
    joinVec_tensorId_lin_transpose_mulVec, GaussianState.twoModeSqueezed_cov,
    star_joinVec_fromBlocks_mulVec_joinVec]
  let uA : μ × Fin 2 → ℂ := φ.linᵀ.map Complex.ofReal *ᵥ wA
  let vA : μ × Fin 2 → ℂ := (timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ wA
  have hv_eq : vA = (timeRev μ).map Complex.ofReal *ᵥ uA := by
    change (timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ wA = _
    rw [map_mul_ofReal, ← Matrix.mulVec_mulVec]
  have hnorm_v : (star vA ⬝ᵥ vA).re = (star uA ⬝ᵥ uA).re := by
    have hq := quadForm_mul_transpose (timeRev μ)ᵀ (1 : Matrix (μ × Fin 2) _ ℝ) uA
    rw [Matrix.transpose_transpose, timeRev_transpose, Matrix.mul_one, timeRev_mul_self] at hq
    simp only [map_one_ofReal, Matrix.one_mulVec] at hq
    rw [hv_eq, ← hq]
  have hcross1 : (star uA ⬝ᵥ (timeRev μ).map Complex.ofReal *ᵥ wB).re = (star vA ⬝ᵥ wB).re := by
    conv_rhs => rw [hv_eq, star_mulVec_dotProduct_ofReal, timeRev_transpose]
  have hcross2 : (star wB ⬝ᵥ (timeRev μ).map Complex.ofReal *ᵥ uA).re = (star vA ⬝ᵥ wB).re := by
    rw [← hcross1, ← Complex.conj_re (star wB ⬝ᵥ (timeRev μ).map Complex.ofReal *ᵥ uA),
      ← Complex.star_def]
    congr 1
    rw [star_dotProduct_star_left, star_mulVec_dotProduct_ofReal, timeRev_transpose]
  have hsmul : ∀ (k : ℝ) (M : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (x y : μ × Fin 2 → ℂ),
      (star x ⬝ᵥ (k • M).map Complex.ofReal *ᵥ y).re =
        k * (star x ⬝ᵥ M.map Complex.ofReal *ᵥ y).re := by
    intro k M x y
    have hm : (k • M).map Complex.ofReal = (k : ℂ) • M.map Complex.ofReal := by ext p q; simp
    rw [hm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [Complex.add_re, hsmul, map_one_ofReal, Matrix.one_mulVec]
  dsimp only [uA, vA] at hnorm_v hcross1 hcross2
  rw [hnorm_v, hcross1, hcross2]
  ring

private lemma vacuum_sum_eq_prod (m n : ℕ) :
    GaussianState.vacuum (Fin m ⊕ Fin n) =
      (GaussianState.vacuum (Fin m)).prod (GaussianState.vacuum (Fin n)) := by
  ext ⟨i | j, a⟩ ⟨k | l, b⟩ <;> simp [Matrix.one_apply]

end PrivateHelpers

/-! ### Section III: Proposition 3 (`\label{P1}`) — Channel Composition Closure -/

/-- Every local channel $\psi \otimes I_\nu$ is $A \to B$ Gaussian unsteerable
($\mathcal{GC}_{\mathcal{US}(A \to B)}$). -/
theorem tensorId_isUnsteerableChannelAB {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ : GaussianChannel μ) (ν : Type*) [Fintype ν] [DecidableEq ν] :
    IsUnsteerableChannelAB (ψ.tensorId ν) := by
  rw [isUnsteerableChannelAB_def]
  have hzero : partSympAB μ ν - (ψ.tensorId ν).lin * partSympAB μ ν * (ψ.tensorId ν).linᵀ = 0 := by
    rw [partSympAB_def, GaussianChannel.tensorId_lin, Matrix.transpose_submatrix,
      submatrix_equiv_mul, submatrix_equiv_mul, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.transpose_one, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    ext ⟨i | j, a⟩ ⟨k | l, b⟩ <;> simp
  have h0 : (0 : Matrix ((μ ⊕ ν) × Fin 2) ((μ ⊕ ν) × Fin 2) ℝ)ᵀ = -0 := by simp
  rw [hzero, posSemidef_ofReal_add_I_smul_iff (ψ.tensorId ν).isSymm h0]
  intro w
  have hz : (0 : Matrix ((μ ⊕ ν) × Fin 2) ((μ ⊕ ν) × Fin 2) ℝ).map Complex.ofReal = 0 := by
    ext p q; simp
  simp only [hz, Matrix.zero_mulVec, dotProduct_zero, norm_zero]
  exact re_quadForm_ofReal_nonneg (ψ.tensorId ν).noise_posSemidef w

/-- Every local channel $\psi \otimes I_\nu$ is $B \to A$ Gaussian unsteerable
($\mathcal{GC}_{\mathcal{US}(B \to A)}$). -/
theorem tensorId_isUnsteerableChannelBA {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ψ : GaussianChannel μ) (ν : Type*) [Fintype ν] [DecidableEq ν] :
    IsUnsteerableChannelBA (ψ.tensorId ν) := by
  rw [isUnsteerableChannelBA_def]
  have hskew : (partSympBA μ ν - (ψ.tensorId ν).lin * partSympBA μ ν * (ψ.tensorId ν).linᵀ)ᵀ =
      -(partSympBA μ ν - (ψ.tensorId ν).lin * partSympBA μ ν * (ψ.tensorId ν).linᵀ) :=
    skew_sub_conj (partSympBA_transpose μ ν) _
  rw [posSemidef_ofReal_add_I_smul_iff (ψ.tensorId ν).isSymm hskew]
  have hψ := (posSemidef_ofReal_add_I_smul_iff ψ.isSymm
    (skew_sub_conj (sympForm_transpose μ) ψ.lin)).mp ψ.completePos
  have hpart : partSympBA μ ν - (ψ.tensorId ν).lin * partSympBA μ ν * (ψ.tensorId ν).linᵀ =
      (Matrix.fromBlocks (sympForm μ - ψ.lin * sympForm μ * ψ.linᵀ) 0 0
        (0 : Matrix (ν × Fin 2) (ν × Fin 2) ℝ)).submatrix
        (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) := by
    rw [partSympBA_def, GaussianChannel.tensorId_lin, Matrix.transpose_submatrix,
      submatrix_equiv_mul, submatrix_equiv_mul, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.transpose_one, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    ext ⟨i | j, a⟩ ⟨k | l, b⟩ <;> simp
  intro w
  let wA : μ × Fin 2 → ℂ := fun p ↦ w (Sum.inl p.1, p.2)
  have hre : (star w ⬝ᵥ (ψ.tensorId ν).noise.map Complex.ofReal *ᵥ w).re =
      (star wA ⬝ᵥ ψ.noise.map Complex.ofReal *ᵥ wA).re := by
    rw [re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal]
    simp only [wA, GaussianChannel.tensorId_noise, dotProduct, Matrix.mulVec,
      Matrix.submatrix_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
      bipartitePhaseEquiv_inl, bipartitePhaseEquiv_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have hsk : ‖star w ⬝ᵥ
      (partSympBA μ ν - (ψ.tensorId ν).lin * partSympBA μ ν * (ψ.tensorId ν).linᵀ).map
        Complex.ofReal *ᵥ w‖ =
      ‖star wA ⬝ᵥ (sympForm μ - ψ.lin * sympForm μ * ψ.linᵀ).map Complex.ofReal *ᵥ wA‖ := by
    have hskψ := skew_sub_conj (sympForm_transpose μ) ψ.lin
    rw [norm_skew_quadForm_eq hskew, norm_skew_quadForm_eq hskψ]
    congr 2
    rw [hpart]
    simp only [wA, dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Fintype.sum_prod_type,
      Fintype.sum_sum_type, bipartitePhaseEquiv_inl, bipartitePhaseEquiv_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero]
  rw [hre, hsk]
  exact hψ wA

/-- Every $B \to A$ Gaussian unsteerable channel is maximal $B \to A$ Gaussian unsteerable. -/
theorem IsUnsteerableChannelBA.to_maxUnsteerableChannelBA {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {φ : GaussianChannel (μ ⊕ ν)} (hφ : IsUnsteerableChannelBA φ) :
    IsMaxUnsteerableChannelBA φ := by
  rw [isUnsteerableChannelBA_def] at hφ
  rw [isMaxUnsteerableChannelBA_def]
  intro ρ hρ
  rw [isUnsteerableBA_iff_quadForm] at hρ ⊢
  have hch := (posSemidef_ofReal_add_I_smul_iff φ.isSymm
    (skew_sub_conj (partSympBA_transpose μ ν) φ.lin)).mp hφ
  intro w
  have hw_ch := hch w
  have hw_ρ := hρ (φ.linᵀ.map Complex.ofReal *ᵥ w)
  have hquad_symp := quadForm_mul_transpose φ.lin (partSympBA μ ν) w
  have hsplit_symp : star w ⬝ᵥ (partSympBA μ ν).map Complex.ofReal *ᵥ w =
      star w ⬝ᵥ (φ.lin * partSympBA μ ν * φ.linᵀ).map Complex.ofReal *ᵥ w +
        star w ⬝ᵥ (partSympBA μ ν - φ.lin * partSympBA μ ν * φ.linᵀ).map Complex.ofReal *ᵥ w := by
    have hmap : (partSympBA μ ν).map Complex.ofReal =
        (φ.lin * partSympBA μ ν * φ.linᵀ).map Complex.ofReal +
          (partSympBA μ ν - φ.lin * partSympBA μ ν * φ.linᵀ).map Complex.ofReal := by
      ext p q; simp
    rw [hmap, Matrix.add_mulVec, dotProduct_add]
  have hnorm_le : ‖star w ⬝ᵥ (partSympBA μ ν).map Complex.ofReal *ᵥ w‖ ≤
      ‖star (φ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ
          (partSympBA μ ν).map Complex.ofReal *ᵥ (φ.linᵀ.map Complex.ofReal *ᵥ w)‖ +
        ‖star w ⬝ᵥ
          (partSympBA μ ν - φ.lin * partSympBA μ ν * φ.linᵀ).map Complex.ofReal *ᵥ w‖ := by
    rw [hsplit_symp, ← hquad_symp]; exact norm_add_le _ _
  rw [re_apply_cov_quadForm]
  linarith

theorem IsSteeringAnnihilatingAB.comp_right {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {φ : GaussianChannel (μ ⊕ ν)} (hφ : IsSteeringAnnihilatingAB φ)
    (ψ : GaussianChannel (μ ⊕ ν)) : IsSteeringAnnihilatingAB (φ.comp ψ) := by
  rw [isSteeringAnnihilatingAB_def] at hφ ⊢; intro ρ; rw [GaussianChannel.comp_apply]; exact hφ _

theorem IsSteeringAnnihilatingBA.comp_right {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {φ : GaussianChannel (μ ⊕ ν)} (hφ : IsSteeringAnnihilatingBA φ)
    (ψ : GaussianChannel (μ ⊕ ν)) : IsSteeringAnnihilatingBA (φ.comp ψ) := by
  rw [isSteeringAnnihilatingBA_def] at hφ ⊢; intro ρ; rw [GaussianChannel.comp_apply]; exact hφ _

theorem IsSteeringAnnihilating.comp_right {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {φ : GaussianChannel (μ ⊕ ν)} (hφ : IsSteeringAnnihilating φ)
    (ψ : GaussianChannel (μ ⊕ ν)) : IsSteeringAnnihilating (φ.comp ψ) := by
  rw [isSteeringAnnihilating_def] at hφ ⊢
  rcases hφ with hAB | hBA
  · exact Or.inl (IsSteeringAnnihilatingAB.comp_right hAB ψ)
  · exact Or.inr (IsSteeringAnnihilatingBA.comp_right hBA ψ)

theorem IsSteeringBreakingAB.comp_right {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ : GaussianChannel μ} (hφ : IsSteeringBreakingAB φ) (ψ : GaussianChannel μ) :
    IsSteeringBreakingAB (φ.comp ψ) := by
  rw [isSteeringBreakingAB_def] at hφ ⊢
  intro n ρ; rw [← GaussianChannel.tensorId_comp, GaussianChannel.comp_apply]; exact hφ n _

theorem IsSteeringBreakingBA.comp_right {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ : GaussianChannel μ} (hφ : IsSteeringBreakingBA φ) (ψ : GaussianChannel μ) :
    IsSteeringBreakingBA (φ.comp ψ) := by
  rw [isSteeringBreakingBA_def] at hφ ⊢
  intro n ρ; rw [← GaussianChannel.tensorId_comp, GaussianChannel.comp_apply]; exact hφ n _

theorem IsSteeringBreaking.comp_right {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ : GaussianChannel μ} (hφ : IsSteeringBreaking φ) (ψ : GaussianChannel μ) :
    IsSteeringBreaking (φ.comp ψ) := by
  rw [isSteeringBreaking_def] at hφ ⊢
  rcases hφ with hAB | hBA
  · exact Or.inl (IsSteeringBreakingAB.comp_right hAB ψ)
  · exact Or.inr (IsSteeringBreakingBA.comp_right hBA ψ)

theorem IsSteeringBreakingAB.comp_left {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ : GaussianChannel μ} (hφ : IsSteeringBreakingAB φ) (ψ : GaussianChannel μ) :
    IsSteeringBreakingAB (ψ.comp φ) := by
  rw [isSteeringBreakingAB_def] at hφ ⊢
  intro n ρ; rw [← GaussianChannel.tensorId_comp, GaussianChannel.comp_apply]
  exact (isMaxUnsteerableChannelAB_def _).mp
    (tensorId_isUnsteerableChannelAB ψ (Fin n)).to_maxUnsteerableChannelAB _ (hφ n ρ)

theorem IsSteeringBreakingBA.comp_left {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ : GaussianChannel μ} (hφ : IsSteeringBreakingBA φ) (ψ : GaussianChannel μ) :
    IsSteeringBreakingBA (ψ.comp φ) := by
  rw [isSteeringBreakingBA_def] at hφ ⊢
  intro n ρ; rw [← GaussianChannel.tensorId_comp, GaussianChannel.comp_apply]
  exact (isMaxUnsteerableChannelBA_def _).mp
    (tensorId_isUnsteerableChannelBA ψ (Fin n)).to_maxUnsteerableChannelBA _ (hφ n ρ)

theorem IsSteeringBreaking.comp_left {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ : GaussianChannel μ} (hφ : IsSteeringBreaking φ) (ψ : GaussianChannel μ) :
    IsSteeringBreaking (ψ.comp φ) := by
  rw [isSteeringBreaking_def] at hφ ⊢
  rcases hφ with hAB | hBA
  · exact Or.inl (IsSteeringBreakingAB.comp_left hAB ψ)
  · exact Or.inr (IsSteeringBreakingBA.comp_left hBA ψ)

/-- Proposition 3 (`\label{P1}`, Section III): $\mathcal{GC}^{(m,n)}_{\mathcal{SA}}$ is closed
under right composition with arbitrary Gaussian channels, and $\mathcal{GC}^{(N)}_{\mathcal{SB}}$
is a two-sided ideal under composition in $\mathcal{GC}^{(N)}$. -/
theorem proposition_3 (m n N : ℕ) :
    (∀ φ ∈ steeringAnnihilatingChannels m n, ∀ ψ : GaussianChannel (Fin m ⊕ Fin n),
      φ.comp ψ ∈ steeringAnnihilatingChannels m n) ∧
    (∀ φ ∈ steeringBreakingChannels (Fin N), ∀ ψ : GaussianChannel (Fin N),
      φ.comp ψ ∈ steeringBreakingChannels (Fin N) ∧
        ψ.comp φ ∈ steeringBreakingChannels (Fin N)) := by
  refine ⟨fun φ hφ ψ ↦ ?_, fun φ hφ ψ ↦ ?_⟩
  · simp only [mem_steeringAnnihilatingChannels_iff] at hφ ⊢
    exact IsSteeringAnnihilating.comp_right hφ ψ
  · simp only [mem_steeringBreakingChannels_iff] at hφ ⊢
    exact ⟨IsSteeringBreaking.comp_right hφ ψ, IsSteeringBreaking.comp_left hφ ψ⟩

/-! ### Section III & Appendix: Theorem 7 (`\label{TH4}`) — Characterization of
$\mathcal{GC}_{\mathcal{SB}}$ -/

private lemma isUnsteerable_choi_of_relabel {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (r : ℝ)
    (PFin : GaussianState (μ ⊕ Fin (Fintype.card μ)) → Prop)
    (PMu : GaussianState (μ ⊕ μ) → Prop)
    (hcov_inv : ∀ {σ₁ σ₂ : GaussianState (μ ⊕ Fin (Fintype.card μ))},
      σ₁.cov = σ₂.cov → PFin σ₁ → PFin σ₂)
    (hrel : ∀ (σ : GaussianState (μ ⊕ μ)) (e : μ ≃ Fin (Fintype.card μ)),
      PFin (relabelState σ (Equiv.sumCongr (.refl μ) e)) → PMu σ)
    (h : PFin ((φ.tensorId (Fin (Fintype.card μ))).apply
      (relabelState (GaussianState.twoModeSqueezed μ r)
        (Equiv.sumCongr (.refl μ) (Fintype.equivFin μ))))) :
    PMu (choiSqueezedState φ r) := by
  let e : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
  have hcov : ((φ.tensorId (Fin (Fintype.card μ))).apply
      (relabelState (GaussianState.twoModeSqueezed μ r) (Equiv.sumCongr (.refl μ) e))).cov =
      (relabelState (choiSqueezedState φ r) (Equiv.sumCongr (.refl μ) e)).cov := by
    rw [choiSqueezedState_def]
    exact tensorId_relabelRight_cov φ (GaussianState.twoModeSqueezed μ r) e
  exact hrel (choiSqueezedState φ r) e (hcov_inv hcov h)

private lemma isUnsteerableAB_choi_of_isSteeringBreakingAB {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ : GaussianChannel μ} (hφ : IsSteeringBreakingAB φ) (r : ℝ) :
    IsUnsteerableAB (choiSqueezedState φ r) :=
  isUnsteerable_choi_of_relabel φ r IsUnsteerableAB IsUnsteerableAB
    (fun hcov h ↦ by rw [isUnsteerableAB_iff_quadForm] at h ⊢; intro w; rw [← hcov]; exact h w)
    (fun σ e h ↦ (isUnsteerableAB_relabelRight σ e).mp h)
    ((isSteeringBreakingAB_def φ).mp hφ _ _)

private lemma isUnsteerableBA_choi_of_isSteeringBreakingBA {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ : GaussianChannel μ} (hφ : IsSteeringBreakingBA φ) (r : ℝ) :
    IsUnsteerableBA (choiSqueezedState φ r) :=
  isUnsteerable_choi_of_relabel φ r IsUnsteerableBA IsUnsteerableBA
    (fun hcov h ↦ by rw [isUnsteerableBA_iff_quadForm] at h ⊢; intro w; rw [← hcov]; exact h w)
    (fun σ e h ↦ (isUnsteerableBA_relabelRight σ e).mp h)
    ((isSteeringBreakingBA_def φ).mp hφ _ _)

private lemma posSemidef_sub_I_of_choi_AB {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ : GaussianChannel μ} {r : ℝ} (hr : r ≠ 0) (hchoi : IsUnsteerableAB (choiSqueezedState φ r)) :
    (φ.noise.map Complex.ofReal -
      Complex.I • (φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal).PosSemidef := by
  have hskew : (-(φ.lin * sympForm μ * φ.linᵀ))ᵀ = -(-(φ.lin * sympForm μ * φ.linᵀ)) := by
    rw [Matrix.transpose_neg, skew_conj_sympForm]
  have heq : φ.noise.map Complex.ofReal -
      Complex.I • (φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal =
      φ.noise.map Complex.ofReal +
        Complex.I • (-(φ.lin * sympForm μ * φ.linᵀ)).map Complex.ofReal := by
    ext i j; simp [sub_eq_add_neg]
  rw [heq, posSemidef_ofReal_add_I_smul_iff φ.isSymm hskew]
  rw [isUnsteerableAB_iff_quadForm] at hchoi
  set s := Real.sinh (2 * r); set c := Real.cosh (2 * r)
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hex : Real.exp (2 * r) = Real.exp (-(2 * r)) := by
      have h := Real.sinh_eq (2 * r); change s = _ at h; linarith
    exact hr (by linarith [Real.exp_strictMono.injective hex])
  have hs_pos : 0 < s ^ 2 := sq_pos_of_ne_zero hs_ne
  have hcs : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (2 * r)
  have hbound : ∀ u : μ × Fin 2 → ℂ,
      2 * s ^ 2 * ((fun i ↦ (((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u) i).re) ⬝ᵥ
        sympForm μ *ᵥ (fun i ↦ (((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u) i).im)) ≤
      s ^ 2 * (star u ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ u).re := by
    intro u
    let v : μ × Fin 2 → ℂ := (timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u
    let Ωv : μ × Fin 2 → ℂ := (sympForm μ).map Complex.ofReal *ᵥ v
    let wA : μ × Fin 2 → ℂ := (s : ℂ) • u
    let wB : μ × Fin 2 → ℂ := ((-c : ℝ) : ℂ) • v + Complex.I • Ωv
    have htest := hchoi (joinVec wA wB)
    rw [joinVec_partSympAB_quadForm, choiSqueezedState_cov_quadForm] at htest
    have hc_def : Real.cosh (2 * r) = c := rfl
    have hs_def : Real.sinh (2 * r) = s := rfl
    rw [hc_def, hs_def] at htest
    set n : ℝ := (star v ⬝ᵥ v).re
    set a : ℝ := (fun i ↦ (v i).re) ⬝ᵥ sympForm μ *ᵥ (fun i ↦ (v i).im)
    have hv_norm : star v ⬝ᵥ v = (n : ℂ) := Complex.ext rfl (star_dotProduct_self_im v)
    have hΩ_sq : (sympForm μ).map Complex.ofReal *ᵥ Ωv = -v := by
      dsimp [Ωv]
      rw [Matrix.mulVec_mulVec, ← map_mul_ofReal, sympForm_mul_self, map_neg_ofReal,
        map_one_ofReal, Matrix.neg_mulVec, Matrix.one_mulVec]
    have hvΩ : star v ⬝ᵥ Ωv = ((2 * a : ℝ) : ℂ) * Complex.I :=
      dotProduct_mulVec_skew_complex (sympForm_transpose μ) v
    have hΩv_norm : star Ωv ⬝ᵥ Ωv = (n : ℂ) := by
      have hq := quadForm_mul_transpose (sympForm μ)ᵀ (1 : Matrix (μ × Fin 2) _ ℝ) v
      rw [Matrix.transpose_transpose, Matrix.mul_one, sympForm_transpose, Matrix.neg_mul,
        sympForm_mul_self, neg_neg] at hq
      simp only [map_one_ofReal, Matrix.one_mulVec] at hq
      dsimp [Ωv]; rw [← hq, hv_norm]
    have hΩv_v : star Ωv ⬝ᵥ v = -(((2 * a : ℝ) : ℂ) * Complex.I) := by
      dsimp [Ωv]
      rw [star_mulVec_dotProduct_ofReal, sympForm_transpose, map_neg_ofReal,
        Matrix.neg_mulVec, dotProduct_neg, hvΩ]
    have hswB : star wB = ((-c : ℝ) : ℂ) • star v + (-Complex.I) • star Ωv := by
      ext p; simp [wB]
    have hwB_norm : (star wB ⬝ᵥ wB).re = (c ^ 2 + 1) * n + 4 * c * a := by
      have hid : star wB ⬝ᵥ wB = (((c ^ 2 + 1) * n + 4 * c * a : ℝ) : ℂ) := by
        rw [hswB]
        simp only [wB, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hv_norm, hvΩ, hΩv_v, hΩv_norm]
        push_cast; linear_combination -4 * (c : ℂ) * (a : ℂ) * Complex.I_sq -
          (n : ℂ) * Complex.I_sq
      rw [hid, Complex.ofReal_re]
    have hvA_eq : (timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ wA = (s : ℂ) • v := by
      rw [show wA = (s : ℂ) • u from rfl, mulVec_ofReal_smul]
    have hvA_norm : (star ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ wA) ⬝ᵥ
        ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ wA)).re = s ^ 2 * n := by
      rw [hvA_eq, star_ofReal_smul_dotProduct, dotProduct_ofReal_smul, hv_norm]
      have hid : (s : ℂ) * ((s : ℂ) * (n : ℂ)) = ((s ^ 2 * n : ℝ) : ℂ) := by push_cast; ring
      rw [hid, Complex.ofReal_re]
    have hvA_wB : (star ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ wA) ⬝ᵥ wB).re =
        s * (-c * n - 2 * a) := by
      rw [hvA_eq, star_ofReal_smul_dotProduct]
      have hid : (s : ℂ) * (star v ⬝ᵥ wB) = ((s * (-c * n - 2 * a) : ℝ) : ℂ) := by
        simp only [wB, dotProduct_add, dotProduct_smul, smul_eq_mul, hv_norm, hvΩ]
        push_cast; linear_combination 2 * (s : ℂ) * (a : ℂ) * Complex.I_sq
      rw [hid, Complex.ofReal_re]
    have hwA_noise : (star wA ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ wA).re =
        s ^ 2 * (star u ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ u).re := by
      rw [show wA = (s : ℂ) • u from rfl, mulVec_ofReal_smul, star_ofReal_smul_dotProduct,
        dotProduct_ofReal_smul, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
    have hwB_symp : star wB ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ wB =
        ((2 * c * n + 2 * (c ^ 2 + 1) * a : ℝ) : ℂ) * Complex.I := by
      have hmw : (sympForm μ).map Complex.ofReal *ᵥ wB =
          ((-c : ℝ) : ℂ) • Ωv + (-Complex.I) • v := by
        rw [show wB = ((-c : ℝ) : ℂ) • v + Complex.I • Ωv from rfl, Matrix.mulVec_add,
          mulVec_ofReal_smul, Matrix.mulVec_smul, hΩ_sq, smul_neg, neg_smul]
      rw [hmw, hswB]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv_norm, hvΩ, hΩv_v, hΩv_norm]
      push_cast; linear_combination -2 * (a : ℂ) * Complex.I * Complex.I_sq
    have hnorm_symp : ‖star wB ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ wB‖ =
        |2 * c * n + 2 * (c ^ 2 + 1) * a| := by
      rw [hwB_symp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hwA_noise, hvA_norm, hwB_norm, hvA_wB, hnorm_symp] at htest
    have hle_abs := (le_abs_self (2 * c * n + 2 * (c ^ 2 + 1) * a)).trans htest
    have hcancel : c * (s ^ 2 * n) + c * ((c ^ 2 + 1) * n + 4 * c * a) +
        2 * s * (s * (-c * n - 2 * a)) = 2 * c * n + 4 * a := by
      linear_combination (c * n + 4 * a) * hcs
    have hdiff : 2 * (c ^ 2 - 1) * a ≤ s ^ 2 * (star u ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ u).re := by
      linarith
    have hs_eq : 2 * s ^ 2 * a = 2 * (c ^ 2 - 1) * a := by linear_combination -2 * a * hcs
    linarith
  intro u
  have h1 := hbound u; have h2 := hbound (star u)
  have hre_star : (star (star u) ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ star u).re =
      (star u ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ u).re := by
    rw [re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal]; simp [dotProduct, Matrix.mulVec]
  have hv_star : (timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ star u =
      star ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u) := by
    ext p; simp [Matrix.mulVec, dotProduct]
  have ha_star : (fun i ↦ ((star ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u)) i).re) ⬝ᵥ
      sympForm μ *ᵥ
      (fun i ↦ ((star ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u)) i).im) =
      -((fun i ↦ (((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u) i).re) ⬝ᵥ
        sympForm μ *ᵥ (fun i ↦ (((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u) i).im)) := by
    have hr : (fun i ↦ ((star ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u)) i).re) =
        fun i ↦ (((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u) i).re := by ext i; simp
    have hi : (fun i ↦ ((star ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u)) i).im) =
        -(fun i ↦ (((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u) i).im) := by ext i; simp
    rw [hr, hi, Matrix.mulVec_neg, dotProduct_neg]
  rw [hre_star, hv_star, ha_star] at h2
  have hneg : ‖star u ⬝ᵥ (-(φ.lin * sympForm μ * φ.linᵀ)).map Complex.ofReal *ᵥ u‖ =
      ‖star ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u) ⬝ᵥ
        (sympForm μ).map Complex.ofReal *ᵥ ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u)‖ := by
    have htr : (φ.lin * timeRev μ)ᵀ = timeRev μ * φ.linᵀ := by
      rw [Matrix.transpose_mul, timeRev_transpose]
    have hconj : -(φ.lin * sympForm μ * φ.linᵀ) =
        (φ.lin * timeRev μ) * sympForm μ * (φ.lin * timeRev μ)ᵀ := by
      rw [htr]
      calc -(φ.lin * sympForm μ * φ.linᵀ)
          = φ.lin * (-sympForm μ) * φ.linᵀ := by rw [Matrix.mul_neg, Matrix.neg_mul]
        _ = φ.lin * (timeRev μ * sympForm μ * timeRev μ) * φ.linᵀ := by
          rw [timeRev_mul_sympForm_mul_timeRev]
        _ = (φ.lin * timeRev μ) * sympForm μ * (timeRev μ * φ.linᵀ) := by
          simp only [Matrix.mul_assoc]
    rw [hconj, quadForm_mul_transpose, htr]
  rw [hneg, norm_skew_quadForm_eq (sympForm_transpose μ)]
  set x := (fun i ↦ (((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u) i).re) ⬝ᵥ
    sympForm μ *ᵥ (fun i ↦ (((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u) i).im)
  have h_abs : s ^ 2 * (2 * |x|) ≤ s ^ 2 * (star u ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ u).re := by
    rcases abs_choice x with hx | hx <;> rw [hx] <;> linarith
  exact le_of_mul_le_mul_left h_abs hs_pos

private lemma isSteeringBreakingAB_of_posSemidef {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ : GaussianChannel μ}
    (hφ : (φ.noise.map Complex.ofReal -
      Complex.I • (φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal).PosSemidef) :
    IsSteeringBreakingAB φ := by
  have hskew : (-(φ.lin * sympForm μ * φ.linᵀ))ᵀ = -(-(φ.lin * sympForm μ * φ.linᵀ)) := by
    rw [Matrix.transpose_neg, skew_conj_sympForm]
  have heq : φ.noise.map Complex.ofReal -
      Complex.I • (φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal =
      φ.noise.map Complex.ofReal +
        Complex.I • (-(φ.lin * sympForm μ * φ.linᵀ)).map Complex.ofReal := by
    ext i j; simp [sub_eq_add_neg]
  rw [heq, posSemidef_ofReal_add_I_smul_iff φ.isSymm hskew] at hφ
  rw [isSteeringBreakingAB_def]
  intro n ρ
  rw [isUnsteerableAB_iff_quadForm]
  intro w
  let wA : μ × Fin 2 → ℂ := fun p ↦ w (Sum.inl p.1, p.2)
  let wB : Fin n × Fin 2 → ℂ := fun q ↦ w (Sum.inr q.1, q.2)
  have hw_eq : w = joinVec wA wB := by ext ⟨i | j, a⟩ <;> rfl
  rw [hw_eq, joinVec_partSympAB_quadForm, re_apply_cov_quadForm,
    joinVec_tensorId_noise_quadForm, joinVec_tensorId_lin_transpose_mulVec]
  have hρ := ρ.le_quadForm (joinVec (φ.linᵀ.map Complex.ofReal *ᵥ wA) wB)
  rw [joinVec_sympForm_quadForm, ← quadForm_mul_transpose φ.lin (sympForm μ) wA] at hρ
  have hM := hφ wA
  rw [map_neg_ofReal, Matrix.neg_mulVec, dotProduct_neg, norm_neg] at hM
  have htri : ‖star wB ⬝ᵥ (sympForm (Fin n)).map Complex.ofReal *ᵥ wB‖ ≤
      ‖star wA ⬝ᵥ (φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal *ᵥ wA +
          star wB ⬝ᵥ (sympForm (Fin n)).map Complex.ofReal *ᵥ wB‖ +
        ‖star wA ⬝ᵥ (φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal *ᵥ wA‖ := by
    have hsub : star wB ⬝ᵥ (sympForm (Fin n)).map Complex.ofReal *ᵥ wB =
        (star wA ⬝ᵥ (φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal *ᵥ wA +
          star wB ⬝ᵥ (sympForm (Fin n)).map Complex.ofReal *ᵥ wB) -
          star wA ⬝ᵥ (φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal *ᵥ wA := by ring
    calc ‖star wB ⬝ᵥ (sympForm (Fin n)).map Complex.ofReal *ᵥ wB‖
        = ‖(star wA ⬝ᵥ (φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal *ᵥ wA +
            star wB ⬝ᵥ (sympForm (Fin n)).map Complex.ofReal *ᵥ wB) -
            star wA ⬝ᵥ (φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal *ᵥ wA‖ :=
          congrArg norm hsub
      _ ≤ _ := norm_sub_le _ _
  linarith

private lemma posSemidef_add_I_of_choi_BA {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ : GaussianChannel μ} (hchoi : ∀ r : ℝ, r ≠ 0 → IsUnsteerableBA (choiSqueezedState φ r)) :
    (φ.noise.map Complex.ofReal + Complex.I • (sympForm μ).map Complex.ofReal).PosSemidef := by
  rw [posSemidef_ofReal_add_I_smul_iff φ.isSymm (sympForm_transpose μ)]
  intro u
  let v : μ × Fin 2 → ℂ := (timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ u
  set q : ℝ := (star v ⬝ᵥ v).re
  have hq_nn : 0 ≤ q := by
    simpa [Matrix.one_mulVec] using re_quadForm_ofReal_nonneg
      (Matrix.PosSemidef.one (R := ℝ) (n := μ × Fin 2)) v
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let r : ℝ := max 1 (q / ε)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htest := (isUnsteerableBA_iff_quadForm (choiSqueezedState φ r)).mp (hchoi r hr_pos.ne')
    (joinVec ((Real.cosh (2 * r) : ℂ) • u) (((-Real.sinh (2 * r) : ℝ) : ℂ) • v))
  set c := Real.cosh (2 * r); set s := Real.sinh (2 * r)
  have hc_pos : 0 < c := Real.cosh_pos (2 * r)
  have hcs : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (2 * r)
  rw [joinVec_partSympBA_quadForm, choiSqueezedState_cov_quadForm] at htest
  have hc_def : Real.cosh (2 * r) = c := rfl
  have hs_def : Real.sinh (2 * r) = s := rfl
  rw [hc_def, hs_def] at htest
  have hL : ‖star ((c : ℂ) • u) ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ ((c : ℂ) • u)‖ =
      c ^ 2 * ‖star u ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ u‖ := by
    rw [mulVec_ofReal_smul, star_ofReal_smul_dotProduct, dotProduct_ofReal_smul,
      ← mul_assoc, norm_mul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc_pos.le, sq]
  have hM : (star ((c : ℂ) • u) ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ ((c : ℂ) • u)).re =
      c ^ 2 * (star u ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ u).re := by
    rw [mulVec_ofReal_smul, star_ofReal_smul_dotProduct, dotProduct_ofReal_smul,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
  have hv_norm : star v ⬝ᵥ v = (q : ℂ) := Complex.ext rfl (star_dotProduct_self_im v)
  have hvA : (star ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ ((c : ℂ) • u)) ⬝ᵥ
      ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ ((c : ℂ) • u))).re = c ^ 2 * q := by
    rw [mulVec_ofReal_smul]; change (star ((c : ℂ) • v) ⬝ᵥ ((c : ℂ) • v)).re = _
    rw [star_ofReal_smul_dotProduct, dotProduct_ofReal_smul, hv_norm]
    have hid : (c : ℂ) * ((c : ℂ) * (q : ℂ)) = ((c ^ 2 * q : ℝ) : ℂ) := by push_cast; ring
    rw [hid, Complex.ofReal_re]
  have hwB : (star (((-s : ℝ) : ℂ) • v) ⬝ᵥ (((-s : ℝ) : ℂ) • v)).re = s ^ 2 * q := by
    rw [star_ofReal_smul_dotProduct, dotProduct_ofReal_smul, hv_norm]
    have hid : ((-s : ℝ) : ℂ) * (((-s : ℝ) : ℂ) * (q : ℂ)) = ((s ^ 2 * q : ℝ) : ℂ) := by
      push_cast; ring
    rw [hid, Complex.ofReal_re]
  have hcr : (star ((timeRev μ * φ.linᵀ).map Complex.ofReal *ᵥ ((c : ℂ) • u)) ⬝ᵥ
      (((-s : ℝ) : ℂ) • v)).re = -(c * s * q) := by
    rw [mulVec_ofReal_smul]; change (star ((c : ℂ) • v) ⬝ᵥ (((-s : ℝ) : ℂ) • v)).re = _
    rw [star_ofReal_smul_dotProduct, dotProduct_ofReal_smul, hv_norm]
    have hid : (c : ℂ) * (((-s : ℝ) : ℂ) * (q : ℂ)) = ((-(c * s * q) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hid, Complex.ofReal_re]
  rw [hL, hM, hvA, hwB, hcr] at htest
  have hcancel : c * (c ^ 2 * q) + c * (s ^ 2 * q) + 2 * s * -(c * s * q) = c * q := by
    linear_combination c * q * hcs
  have hmain : c ^ 2 * ‖star u ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ u‖ ≤
      c ^ 2 * (star u ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ u).re + c * q := by linarith
  have hdiv : ‖star u ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ u‖ ≤
      (star u ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ u).re + q / c := by
    have hmul : c ^ 2 * ‖star u ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ u‖ ≤
        c ^ 2 * ((star u ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ u).re + q / c) := by
      have hid : c ^ 2 * ((star u ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ u).re + q / c) =
          c ^ 2 * (star u ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ u).re + c * q := by
        field_simp [hc_pos.ne']
      linarith
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hc_pos)
  have hexp_lt : r < c := by
    have hexp1 : 2 * r + 1 < Real.exp (2 * r) := by
      linarith [Real.add_one_lt_exp (by linarith : 2 * r ≠ 0)]
    have hexp2 : 0 < Real.exp (-(2 * r)) := Real.exp_pos _
    have hcosh_def : c = (Real.exp (2 * r) + Real.exp (-(2 * r))) / 2 := Real.cosh_eq (2 * r)
    linarith
  have hq_div : q / c < ε := by
    rcases eq_or_lt_of_le hq_nn with hq0 | _
    · rw [← hq0, zero_div]; exact hε
    · have hrc : q / ε < c := lt_of_le_of_lt (le_max_right _ _) hexp_lt
      exact (div_lt_iff₀ hc_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hrc])
  linarith

private lemma isSteeringBreakingBA_of_posSemidef {μ : Type*} [Fintype μ] [DecidableEq μ]
    {φ : GaussianChannel μ}
    (hφ : (φ.noise.map Complex.ofReal + Complex.I • (sympForm μ).map Complex.ofReal).PosSemidef) :
    IsSteeringBreakingBA φ := by
  rw [posSemidef_ofReal_add_I_smul_iff φ.isSymm (sympForm_transpose μ)] at hφ
  rw [isSteeringBreakingBA_def]
  intro n ρ; rw [isUnsteerableBA_iff_quadForm]; intro w
  let wA : μ × Fin 2 → ℂ := fun p ↦ w (Sum.inl p.1, p.2)
  let wB : Fin n × Fin 2 → ℂ := fun q ↦ w (Sum.inr q.1, q.2)
  have hw_eq : w = joinVec wA wB := by ext ⟨i | j, a⟩ <;> rfl
  rw [hw_eq, joinVec_partSympBA_quadForm, re_apply_cov_quadForm, joinVec_tensorId_noise_quadForm]
  have hpsd := re_quadForm_ofReal_nonneg ρ.cov_posSemidef
    ((φ.tensorId (Fin n)).linᵀ.map Complex.ofReal *ᵥ joinVec wA wB)
  linarith [hφ wA]

/-- Theorem 7(AB) (polymorphic): $A \to B$ Gaussian steering breaking is equivalent to
$M - i K \Omega_\mu K^{\mathrm{T}} \ge 0$. -/
theorem isSteeringBreakingAB_iff {μ : Type*} [Fintype μ] [DecidableEq μ] (φ : GaussianChannel μ) :
    IsSteeringBreakingAB φ ↔
      (φ.noise.map Complex.ofReal -
        Complex.I • (φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal).PosSemidef :=
  ⟨fun h ↦ posSemidef_sub_I_of_choi_AB one_ne_zero
      (isUnsteerableAB_choi_of_isSteeringBreakingAB h 1), isSteeringBreakingAB_of_posSemidef⟩

/-- Polymorphic $A \to B$ equivalence with $\forall r \in \mathbb{R},
\rho_{\phi, r} \in \mathcal{GS}_{\mathcal{US}(A \to B)}$. -/
theorem isSteeringBreakingAB_iff_choi {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) :
    IsSteeringBreakingAB φ ↔ ∀ r : ℝ, IsUnsteerableAB (choiSqueezedState φ r) :=
  ⟨isUnsteerableAB_choi_of_isSteeringBreakingAB, fun h ↦
    (isSteeringBreakingAB_iff φ).mpr (posSemidef_sub_I_of_choi_AB one_ne_zero (h 1))⟩

/-- Strong $A \to B$ equivalence: a single nonzero squeezing parameter $r \neq 0$ suffices for
$A \to B$ Gaussian steering breaking. -/
theorem isSteeringBreakingAB_iff_exists_ne_zero {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) :
    IsSteeringBreakingAB φ ↔ ∃ r : ℝ, r ≠ 0 ∧ IsUnsteerableAB (choiSqueezedState φ r) :=
  ⟨fun h ↦ ⟨1, one_ne_zero, isUnsteerableAB_choi_of_isSteeringBreakingAB h 1⟩,
    fun ⟨_, hr, h⟩ ↦ (isSteeringBreakingAB_iff φ).mpr (posSemidef_sub_I_of_choi_AB hr h)⟩

/-- Theorem 7(BA) (polymorphic): $B \to A$ Gaussian steering breaking is equivalent to
$M + i\Omega_\mu \ge 0$. -/
theorem isSteeringBreakingBA_iff {μ : Type*} [Fintype μ] [DecidableEq μ] (φ : GaussianChannel μ) :
    IsSteeringBreakingBA φ ↔
      (φ.noise.map Complex.ofReal + Complex.I • (sympForm μ).map Complex.ofReal).PosSemidef :=
  ⟨fun h ↦ posSemidef_add_I_of_choi_BA (fun r _ ↦ isUnsteerableBA_choi_of_isSteeringBreakingBA h r),
    isSteeringBreakingBA_of_posSemidef⟩

/-- Polymorphic $B \to A$ equivalence with $\forall r \in \mathbb{R},
\rho_{\phi, r} \in \mathcal{GS}_{\mathcal{US}(B \to A)}$. -/
theorem isSteeringBreakingBA_iff_choi {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) :
    IsSteeringBreakingBA φ ↔ ∀ r : ℝ, IsUnsteerableBA (choiSqueezedState φ r) :=
  ⟨isUnsteerableBA_choi_of_isSteeringBreakingBA, fun h ↦
    (isSteeringBreakingBA_iff φ).mpr (posSemidef_add_I_of_choi_BA (fun r _ ↦ h r))⟩

/-- Polymorphic two-way characterization of Gaussian steering-breaking channels (Theorem 7,
`\label{TH4}`): equivalence of `IsSteeringBreaking φ`, uniform Choi unsteerability, pointwise
Choi unsteerability for all $r \in \mathbb{R}$, and $(M - i K\Omega_\mu K^{\mathrm{T}} \ge 0) \lor
(M + i\Omega_\mu \ge 0)$. -/
theorem isSteeringBreaking_iff {μ : Type*} [Fintype μ] [DecidableEq μ] (φ : GaussianChannel μ) :
    (IsSteeringBreaking φ ↔
        (∀ r : ℝ, IsUnsteerableAB (choiSqueezedState φ r)) ∨
          (∀ r : ℝ, IsUnsteerableBA (choiSqueezedState φ r))) ∧
      (IsSteeringBreaking φ ↔
        ∀ r : ℝ, IsUnsteerableAB (choiSqueezedState φ r) ∨
          IsUnsteerableBA (choiSqueezedState φ r)) ∧
      (IsSteeringBreaking φ ↔
        (φ.noise.map Complex.ofReal -
            Complex.I • (φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal).PosSemidef ∨
          (φ.noise.map Complex.ofReal +
            Complex.I • (sympForm μ).map Complex.ofReal).PosSemidef) := by
  have h13 : IsSteeringBreaking φ ↔
      (φ.noise.map Complex.ofReal -
          Complex.I • (φ.lin * sympForm μ * φ.linᵀ).map Complex.ofReal).PosSemidef ∨
        (φ.noise.map Complex.ofReal +
          Complex.I • (sympForm μ).map Complex.ofReal).PosSemidef := by
    rw [isSteeringBreaking_def, isSteeringBreakingAB_iff, isSteeringBreakingBA_iff]
  have h12 : IsSteeringBreaking φ ↔
      (∀ r : ℝ, IsUnsteerableAB (choiSqueezedState φ r)) ∨
        (∀ r : ℝ, IsUnsteerableBA (choiSqueezedState φ r)) := by
    rw [isSteeringBreaking_def, isSteeringBreakingAB_iff_choi, isSteeringBreakingBA_iff_choi]
  have h1p : IsSteeringBreaking φ ↔
      ∀ r : ℝ, IsUnsteerableAB (choiSqueezedState φ r) ∨
        IsUnsteerableBA (choiSqueezedState φ r) := by
    constructor
    · intro h r
      rcases h12.mp h with hAB | hBA
      · exact Or.inl (hAB r)
      · exact Or.inr (hBA r)
    · intro h
      by_cases hAB : ∃ r : ℝ, r ≠ 0 ∧ IsUnsteerableAB (choiSqueezedState φ r)
      · rw [isSteeringBreaking_def]
        exact Or.inl ((isSteeringBreakingAB_iff_exists_ne_zero φ).mpr hAB)
      · push Not at hAB
        rw [isSteeringBreaking_def, isSteeringBreakingBA_iff]
        exact Or.inr (posSemidef_add_I_of_choi_BA fun r hr ↦ (h r).resolve_left (hAB r hr))
  exact ⟨h12, h1p, h13⟩

/-- Theorem 7 (`\label{TH4}`, Section III): equivalence of
(1) $\phi \in \mathcal{GC}^{(N)}_{\mathcal{SB}}$, (2) uniform unsteerability of the squeezed Choi
state $\rho_{\phi,r}$ (and pointwise unsteerability for all $r \in \mathbb{R}$), and
(3) $M - i K \Omega_N K^{\mathrm{T}} \ge 0 \lor M + i \Omega_N \ge 0$. -/
theorem theorem_7 (N : ℕ) (φ : GaussianChannel (Fin N)) :
    (φ ∈ steeringBreakingChannels (Fin N) ↔
        (∀ r : ℝ, choiSqueezedState φ r ∈ unsteerableABStates N N) ∨
          (∀ r : ℝ, choiSqueezedState φ r ∈ unsteerableBAStates N N)) ∧
      (φ ∈ steeringBreakingChannels (Fin N) ↔
        ∀ r : ℝ, choiSqueezedState φ r ∈ unsteerableABStates N N ∨
          choiSqueezedState φ r ∈ unsteerableBAStates N N) ∧
      (φ ∈ steeringBreakingChannels (Fin N) ↔
        (φ.noise.map Complex.ofReal -
            Complex.I • (φ.lin * sympForm (Fin N) * φ.linᵀ).map Complex.ofReal).PosSemidef ∨
          (φ.noise.map Complex.ofReal +
            Complex.I • (sympForm (Fin N)).map Complex.ofReal).PosSemidef) := by
  simpa only [mem_steeringBreakingChannels_iff, mem_unsteerableABStates_iff,
    mem_unsteerableBAStates_iff] using isSteeringBreaking_iff φ

/-- Equivalence between the uniform union definition `IsSteeringBreaking` (Section III, L573) and
the pointwise reading of Definition 2 (`\label{def41}`, L405–407). -/
theorem isSteeringBreaking_iff_pointwise {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) :
    IsSteeringBreaking φ ↔
      ∀ (n : ℕ) (ρ : GaussianState (μ ⊕ Fin n)),
        IsUnsteerableAB ((φ.tensorId (Fin n)).apply ρ) ∨
          IsUnsteerableBA ((φ.tensorId (Fin n)).apply ρ) := by
  constructor
  · intro h n ρ
    rw [isSteeringBreaking_def, isSteeringBreakingAB_def, isSteeringBreakingBA_def] at h
    rcases h with hAB | hBA
    · exact Or.inl (hAB n ρ)
    · exact Or.inr (hBA n ρ)
  · intro h
    refine (isSteeringBreaking_iff φ).2.1.mpr fun r ↦
      isUnsteerable_choi_of_relabel φ r
        (fun σ ↦ IsUnsteerableAB σ ∨ IsUnsteerableBA σ)
        (fun σ ↦ IsUnsteerableAB σ ∨ IsUnsteerableBA σ)
        (fun hcov ↦ Or.imp
          (fun hA ↦ by rw [isUnsteerableAB_iff_quadForm] at hA ⊢; intro w; rw [← hcov]; exact hA w)
          (fun hB ↦ by rw [isUnsteerableBA_iff_quadForm] at hB ⊢; intro w; rw [← hcov]; exact hB w))
        (fun σ e ↦ Or.imp
          (isUnsteerableAB_relabelRight σ e).mp
          (isUnsteerableBA_relabelRight σ e).mp)
        (h _ _)

end

end Papers.arxiv_2511_05003
