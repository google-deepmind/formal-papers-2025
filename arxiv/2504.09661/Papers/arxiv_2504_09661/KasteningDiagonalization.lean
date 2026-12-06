module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09661.KasteningSimplification

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kastening's Simplification: Real Special Orthogonal Diagonalizers `𝒮_± ∈ SO(2n, ℝ)`

Formalization of the second half of Subsection 7.3 (`chapter:6`, lines 5540–5690) of
"Ising 100: review of solutions" (`arXiv:2504.09661v1`):

1. **Block-diagonal $R_X$ and real $2 \times 2$ blocks $\tilde D_{kl}$**:
   - Elementary $2 \times 2$ unitary `kastRX2` ($\exp(-i\pi\sigma_x/4)$), `kastRX2_unitary`,
     `kastRX2_conj_diag`, and $2n \times 2n$ block-diagonal `kastRX` / `kastRXInv`
     (`kastRX_unitary`).
   - Real blocks `kastBlockDTilde` ($\tilde D_{kl}$) with `kastBlockD_mul_kastRX2Inv`.
2. **Real orthogonal matrices $\mathcal{S}_\pm = R_X R_\pm$ and $\mathcal{V}_{\mathcal S}^\pm$**:
   - Real matrices `kastSInvParam`, `kastSParam` with complexifications
     `kastSInvParam_map_ofReal`, `kastSParam_map_ofReal`, and orthogonality
     `kastSParam_orthogonal`.
   - Block-diagonal exponential `kastCalVDiag` matching `kaufmanDiagRot`
     (`kastCalVDiag_eq_kaufmanDiagRot`) and $\exp(\sum_\nu \gamma_\nu \mathcal{J}_{2\nu,2\nu-1})$
     (`kastCalVDiag_eq_exp`), together with `kastS_conj_kastCalV`.
3. **Exact determinant $\det \mathcal{S}_\pm = 1$**:
   - Zero-phase diagonal block $\bar D_{kl}$ (`kastRX2Inv_mul_kastBlockD_zero`), block-conjugate
     factorization $R_\pm^+ \oplus \overline{R_\pm^+}$ (`det_kastSInvParam_zero`), and continuous
     homotopy `det_kastSParam` proving $\mathcal{S}_\pm \in SO(2n, \mathbb{R}) \subseteq
     SO(2n, \mathbb{C})$.

## Source correspondence
- Section 7 (`chapter:6`), Subsection 7.3, lines 5540–5690 of `arXiv:2504.09661v1`.
-/

public section

namespace Papers.arxiv_2504_09661

open Complex Matrix QuantumInformation

private lemma sqrt2_inv_mul_self_C :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; rfl

private def blockEquivD (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ two_pos⟩)
  left_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv i := Fin.ext (by dsimp; omega)

private lemma matrix_ext_block {α : Type*} {n : ℕ} {A B : Matrix (Fin (2 * n)) (Fin (2 * n)) α}
    (h : ∀ (r t : Fin n) (p q : Fin 2),
      A ⟨2 * r.val + p.val, by omega⟩ ⟨2 * t.val + q.val, by omega⟩ =
        B ⟨2 * r.val + p.val, by omega⟩ ⟨2 * t.val + q.val, by omega⟩) : A = B := by
  ext i j
  let e := blockEquivD n
  obtain ⟨r, p, rfl⟩ : ∃ r : Fin n, ∃ p : Fin 2, i = e (r, p) :=
    ⟨(e.symm i).1, (e.symm i).2, (e.apply_symm_apply i).symm⟩
  obtain ⟨t, q, rfl⟩ : ∃ t : Fin n, ∃ q : Fin 2, j = e (t, q) :=
    ⟨(e.symm j).1, (e.symm j).2, (e.apply_symm_apply j).symm⟩
  exact h r t p q

/-- Elementary $2 \times 2$ unitary matrix $\exp(-i\pi\sigma_x / 4) =
\frac{1}{\sqrt{2}} \begin{pmatrix} 1 & -i \\ -i & 1 \end{pmatrix}$ (eq. 5550). -/
noncomputable def kastRX2 : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![(1 : ℂ), -I; -I, 1]

/-- Inverse $2 \times 2$ unitary matrix $\exp(+i\pi\sigma_x / 4) =
\frac{1}{\sqrt{2}} \begin{pmatrix} 1 & i \\ i & 1 \end{pmatrix}$ (eq. 5550). -/
noncomputable def kastRX2Inv : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![(1 : ℂ), I; I, 1]

/-- Definitional formula for `kastRX2`. -/
theorem kastRX2_def :
    kastRX2 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![(1 : ℂ), -I; -I, 1] := by rfl

/-- Definitional formula for `kastRX2Inv`. -/
theorem kastRX2Inv_def :
    kastRX2Inv = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![(1 : ℂ), I; I, 1] := by rfl

/-- Conjugate transpose of `kastRX2` is `kastRX2Inv`. -/
theorem kastRX2_conjTranspose : kastRX2ᴴ = kastRX2Inv := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [kastRX2_def, kastRX2Inv_def, Matrix.conjTranspose_apply]

/-- Unitarity of `kastRX2`: `kastRX2 * kastRX2Inv = 1` and `kastRX2Inv * kastRX2 = 1`. -/
theorem kastRX2_unitary : kastRX2 * kastRX2Inv = 1 ∧ kastRX2Inv * kastRX2 = 1 := by
  have h1 : kastRX2 * kastRX2Inv = 1 := by
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp only [kastRX2_def, kastRX2Inv_def, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply,
        zero_ne_one, one_ne_zero, ↓reduceIte]
    · calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (1 - I * I) := by ring
        _ = 1 := by rw [sqrt2_inv_mul_self_C, Complex.I_mul_I]; norm_num
    · ring
    · ring
    · calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (1 - I * I) := by ring
        _ = 1 := by rw [sqrt2_inv_mul_self_C, Complex.I_mul_I]; norm_num
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- Exact $2 \times 2$ conjugation $R_{X,2} \mathrm{diag}(e^\gamma, e^{-\gamma}) R_{X,2}^{-1} =
\exp(-\gamma \sigma_y)$ (eqs. 5557–5566). -/
theorem kastRX2_conj_diag (γ : ℝ) :
    kastRX2 * Matrix.diagonal ![(Real.exp γ : ℂ), (Real.exp (-γ) : ℂ)] * kastRX2Inv =
      kaufmanRot2 γ := by
  have hcosh : (Real.cosh γ : ℂ) = (2 : ℂ)⁻¹ * ((Real.exp γ : ℂ) + (Real.exp (-γ) : ℂ)) := by
    rw [Real.cosh_eq]; push_cast; ring
  have hsinh : (Real.sinh γ : ℂ) = (2 : ℂ)⁻¹ * ((Real.exp γ : ℂ) - (Real.exp (-γ) : ℂ)) := by
    rw [Real.sinh_eq]; push_cast; ring
  have hI2 : I * I = -1 := Complex.I_mul_I
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [kastRX2_def, kastRX2Inv_def, kaufmanRot2_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero, add_zero, zero_add, hcosh, hsinh]
  · calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          ((Real.exp γ : ℂ) - (I * I) * (Real.exp (-γ) : ℂ)) := by ring
      _ = _ := by rw [sqrt2_inv_mul_self_C, hI2]; ring
  · calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (I * ((Real.exp γ : ℂ) - (Real.exp (-γ) : ℂ))) := by ring
      _ = _ := by rw [sqrt2_inv_mul_self_C]; ring
  · calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (-I * ((Real.exp γ : ℂ) - (Real.exp (-γ) : ℂ))) := by ring
      _ = _ := by rw [sqrt2_inv_mul_self_C]; ring
  · calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (-(I * I) * (Real.exp γ : ℂ) + (Real.exp (-γ) : ℂ)) := by ring
      _ = _ := by rw [sqrt2_inv_mul_self_C, hI2]; ring

/-- Block-diagonal $2n \times 2n$ unitary matrix $R_X = \bigoplus_{\nu=1}^n \exp(-i\pi\sigma_x/4)$
(eqs. 5542–5547). -/
noncomputable def kastRX (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  Matrix.of fun i j ↦
    if i.val / 2 = j.val / 2 then
      kastRX2 ⟨i.val % 2, Nat.mod_lt _ two_pos⟩ ⟨j.val % 2, Nat.mod_lt _ two_pos⟩
    else 0

/-- Inverse block-diagonal unitary matrix $R_X^{-1} = \bigoplus_{\nu=1}^n \exp(+i\pi\sigma_x/4)$. -/
noncomputable def kastRXInv (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  Matrix.of fun i j ↦
    if i.val / 2 = j.val / 2 then
      kastRX2Inv ⟨i.val % 2, Nat.mod_lt _ two_pos⟩ ⟨j.val % 2, Nat.mod_lt _ two_pos⟩
    else 0

/-- Block-coordinate evaluation of `kastRX`. -/
theorem kastRX_block (n : ℕ) (r t : Fin n) (p q : Fin 2) :
    kastRX n ⟨2 * r.val + p.val, by omega⟩ ⟨2 * t.val + q.val, by omega⟩ =
      if r = t then kastRX2 p q else 0 := by
  have h1 : (2 * r.val + p.val) / 2 = r.val ∧ (2 * r.val + p.val) % 2 = p.val := by omega
  have h2 : (2 * t.val + q.val) / 2 = t.val ∧ (2 * t.val + q.val) % 2 = q.val := by omega
  simp only [kastRX, Matrix.of_apply, h1.1, h1.2, h2.1, h2.2, Fin.eta]
  by_cases h : r = t
  · subst h; simp
  · have hv : r.val ≠ t.val := fun hv ↦ h (Fin.ext hv)
    simp [h, hv]

/-- Block-coordinate evaluation of `kastRXInv`. -/
theorem kastRXInv_block (n : ℕ) (r t : Fin n) (p q : Fin 2) :
    kastRXInv n ⟨2 * r.val + p.val, by omega⟩ ⟨2 * t.val + q.val, by omega⟩ =
      if r = t then kastRX2Inv p q else 0 := by
  have h1 : (2 * r.val + p.val) / 2 = r.val ∧ (2 * r.val + p.val) % 2 = p.val := by omega
  have h2 : (2 * t.val + q.val) / 2 = t.val ∧ (2 * t.val + q.val) % 2 = q.val := by omega
  simp only [kastRXInv, Matrix.of_apply, h1.1, h1.2, h2.1, h2.2, Fin.eta]
  by_cases h : r = t
  · subst h; simp
  · have hv : r.val ≠ t.val := fun hv ↦ h (Fin.ext hv)
    simp [h, hv]

/-- Conjugate transpose of `kastRX n` is `kastRXInv n`. -/
theorem kastRX_conjTranspose (n : ℕ) : (kastRX n)ᴴ = kastRXInv n := by
  ext i j
  simp only [Matrix.conjTranspose_apply, kastRX, kastRXInv, Matrix.of_apply]
  split_ifs with h1 h2
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
      M ⟨i.val % 2, Nat.mod_lt _ two_pos⟩ ⟨j.val % 2, Nat.mod_lt _ two_pos⟩) kastRX2_conjTranspose
  · omega
  · omega
  · simp

/-- Unitarity of `kastRX n`: $R_X R_X^{-1} = I_{2n}$ and $R_X^{-1} R_X = I_{2n}$. -/
theorem kastRX_unitary (n : ℕ) :
    kastRX n * kastRXInv n = 1 ∧ kastRXInv n * kastRX n = 1 := by
  have h1 : kastRX n * kastRXInv n = 1 := by
    ext i j
    let e := blockEquivD n
    obtain ⟨r, p, rfl⟩ : ∃ r : Fin n, ∃ p : Fin 2, i = e (r, p) :=
      ⟨(e.symm i).1, (e.symm i).2, (e.apply_symm_apply i).symm⟩
    obtain ⟨t, q, rfl⟩ : ∃ t : Fin n, ∃ q : Fin 2, j = e (t, q) :=
      ⟨(e.symm j).1, (e.symm j).2, (e.apply_symm_apply j).symm⟩
    rw [Matrix.mul_apply, ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type,
      Matrix.one_apply]
    simp only [e.apply_eq_iff_eq, Prod.mk.injEq]
    dsimp only [e, blockEquivD, Equiv.coe_fn_mk]
    simp_rw [kastRX_block, kastRXInv_block]
    by_cases hrt : r = t
    · subst hrt
      have hterm : ∀ u : Fin n, (∑ v : Fin 2, (if r = u then kastRX2 p v else 0) *
          (if u = r then kastRX2Inv v q else 0)) =
          if u = r then (kastRX2 * kastRX2Inv) p q else 0 := fun u ↦ by
        by_cases hu : u = r
        · subst hu; simp [Matrix.mul_apply]
        · have hru : r ≠ u := Ne.symm hu
          simp [hu, hru]
      simp_rw [hterm]
      simp [kastRX2_unitary.1, Matrix.one_apply]
    · have hterm : ∀ u : Fin n, (∑ v : Fin 2, (if r = u then kastRX2 p v else 0) *
          (if u = t then kastRX2Inv v q else 0)) = 0 := fun u ↦ by
        by_cases hu : r = u
        · subst hu; simp [hrt]
        · simp [hu]
      simp_rw [hterm]
      simp [hrt]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- Real $2 \times 2$ block $\tilde D_{kl}(\delta)$ of $\mathcal{S}_\pm^{-1}$ (eq. 5608, with
$k = r + 1$):
$$\tilde D_{kl}(\delta) = \begin{pmatrix} \cos(\theta + \delta/2) & -\sin(\theta + \delta/2) \\
\sin(\theta - \delta/2) & \cos(\theta - \delta/2) \end{pmatrix},
\qquad \theta = \frac{(r + 1) l \pi}{n}.$$ -/
noncomputable def kastBlockDTilde (n : ℕ) (r : Fin n) (l : ℕ) (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (((r.val + 1 : ℕ) : ℝ) * (l : ℝ) * Real.pi / (n : ℝ) + δ / 2),
     -Real.sin (((r.val + 1 : ℕ) : ℝ) * (l : ℝ) * Real.pi / (n : ℝ) + δ / 2);
     Real.sin (((r.val + 1 : ℕ) : ℝ) * (l : ℝ) * Real.pi / (n : ℝ) - δ / 2),
     Real.cos (((r.val + 1 : ℕ) : ℝ) * (l : ℝ) * Real.pi / (n : ℝ) - δ / 2)]

/-- Definitional formula for `kastBlockDTilde`. -/
theorem kastBlockDTilde_def (n : ℕ) (r : Fin n) (l : ℕ) (δ : ℝ) :
    kastBlockDTilde n r l δ =
      !![Real.cos (((r.val + 1 : ℕ) : ℝ) * (l : ℝ) * Real.pi / (n : ℝ) + δ / 2),
         -Real.sin (((r.val + 1 : ℕ) : ℝ) * (l : ℝ) * Real.pi / (n : ℝ) + δ / 2);
         Real.sin (((r.val + 1 : ℕ) : ℝ) * (l : ℝ) * Real.pi / (n : ℝ) - δ / 2),
         Real.cos (((r.val + 1 : ℕ) : ℝ) * (l : ℝ) * Real.pi / (n : ℝ) - δ / 2)] := by rfl

/-- Exact block product $D_{kl}(\delta) R_{X,2}^{-1} = \tilde D_{kl}(\delta)$ (eqs. 5596–5609). -/
theorem kastBlockD_mul_kastRX2Inv (n : ℕ) (r : Fin n) (l : ℕ) (δ : ℝ) :
    kastBlockD n r l δ * kastRX2Inv = (kastBlockDTilde n r l δ).map Complex.ofReal := by
  set α : ℝ := ((r.val + 1 : ℕ) : ℝ) * (l : ℝ) * Real.pi / (n : ℝ) + δ / 2
  set β : ℝ := ((r.val + 1 : ℕ) : ℝ) * (l : ℝ) * Real.pi / (n : ℝ) - δ / 2
  have hα_pos : I * ((((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) +
      ((δ / 2 : ℝ) : ℂ)) = (α : ℂ) * I := by
    simp only [α]; push_cast; ring
  have hα_neg : I * (-(((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) -
      ((δ / 2 : ℝ) : ℂ)) = -((α : ℂ) * I) := by
    simp only [α]; push_cast; ring
  have hβ_pos : I * ((((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) -
      ((δ / 2 : ℝ) : ℂ)) = (β : ℂ) * I := by
    simp only [β]; push_cast; ring
  have hβ_neg : I * (-(((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) +
      ((δ / 2 : ℝ) : ℂ)) = -((β : ℂ) * I) := by
    simp only [β]; push_cast; ring
  have hcos : ∀ x : ℝ, (Real.cos x : ℂ) =
      (2 : ℂ)⁻¹ * (Complex.exp ((x : ℂ) * I) + Complex.exp (-((x : ℂ) * I))) := fun x ↦ by
    rw [Complex.ofReal_cos, Complex.cos]; ring
  have hsin : ∀ x : ℝ, (Real.sin x : ℂ) =
      (2 : ℂ)⁻¹ * (-I * (Complex.exp ((x : ℂ) * I) - Complex.exp (-((x : ℂ) * I)))) := fun x ↦ by
    rw [Complex.ofReal_sin, Complex.sin]
    field_simp [Complex.I_ne_zero]
    ring
  have hI2 : I * I = -1 := Complex.I_mul_I
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [kastBlockD_def, kastRX2Inv_def, kastBlockDTilde_def, Matrix.map_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta,
      Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hα_pos, hα_neg, hβ_pos, hβ_neg, Complex.ofReal_neg]
  · change _ = (Real.cos α : ℂ)
    rw [hcos α]
    calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (Complex.exp ((α : ℂ) * I) - (I * I) * Complex.exp (-((α : ℂ) * I))) := by ring
      _ = _ := by rw [sqrt2_inv_mul_self_C, hI2]; ring
  · change _ = -(Real.sin α : ℂ)
    rw [hsin α]
    calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (I * (Complex.exp ((α : ℂ) * I) - Complex.exp (-((α : ℂ) * I)))) := by ring
      _ = _ := by rw [sqrt2_inv_mul_self_C]; ring
  · change _ = (Real.sin β : ℂ)
    rw [hsin β]
    calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (-I * (Complex.exp ((β : ℂ) * I) - Complex.exp (-((β : ℂ) * I)))) := by ring
      _ = _ := by rw [sqrt2_inv_mul_self_C]
  · change _ = (Real.cos β : ℂ)
    rw [hcos β]
    calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (-(I * I) * Complex.exp ((β : ℂ) * I) + Complex.exp (-((β : ℂ) * I))) := by ring
      _ = _ := by rw [sqrt2_inv_mul_self_C, hI2]; ring

/-- Real $2n \times 2n$ inverse diagonalizer $\mathcal{S}_\pm^{-1}(\delta)$ built from real blocks
$\frac{1}{\sqrt{n}} \tilde D_{k, l_\nu^\pm}(\delta_{l_\nu^\pm})$ (eqs. 5613–5620). -/
noncomputable def kastSInvParam (n : ℕ) (s : Bool) (δ : ℕ → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val / 2 < n then
      if hj : j.val / 2 < n then
        (Real.sqrt (n : ℝ))⁻¹ *
          kastBlockDTilde n ⟨i.val / 2, hi⟩ (kastModeIdx s ⟨j.val / 2, hj⟩)
            (δ (kastModeIdx s ⟨j.val / 2, hj⟩))
            ⟨i.val % 2, Nat.mod_lt _ two_pos⟩ ⟨j.val % 2, Nat.mod_lt _ two_pos⟩
      else 0
    else 0

/-- Real $2n \times 2n$ diagonalizer $\mathcal{S}_\pm(\delta) =
(\mathcal{S}_\pm^{-1}(\delta))^{\mathsf T}$ (eqs. 5557, 5622). -/
noncomputable def kastSParam (n : ℕ) (s : Bool) (δ : ℕ → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  (kastSInvParam n s δ)ᵀ

/-- Definitional formula for `kastSParam`. -/
theorem kastSParam_def (n : ℕ) (s : Bool) (δ : ℕ → ℝ) :
    kastSParam n s δ = (kastSInvParam n s δ)ᵀ := by rfl

/-- Block-coordinate evaluation of `kastSInvParam`. -/
theorem kastSInvParam_block (n : ℕ) (s : Bool) (δ : ℕ → ℝ) (r ν : Fin n) (p q : Fin 2) :
    kastSInvParam n s δ ⟨2 * r.val + p.val, by omega⟩ ⟨2 * ν.val + q.val, by omega⟩ =
      (Real.sqrt (n : ℝ))⁻¹ *
        kastBlockDTilde n r (kastModeIdx s ν) (δ (kastModeIdx s ν)) p q := by
  have h1 : (2 * r.val + p.val) / 2 = r.val ∧ (2 * r.val + p.val) % 2 = p.val := by omega
  have h2 : (2 * ν.val + q.val) / 2 = ν.val ∧ (2 * ν.val + q.val) % 2 = q.val := by omega
  simp only [kastSInvParam, Matrix.of_apply, h1.1, h1.2, h2.1, h2.2, r.isLt, ν.isLt, ↓reduceDIte,
    Fin.eta]

/-- Exact complexification $\mathcal{S}_\pm^{-1} = R_\pm^{-1} R_X^{-1}$ (eqs. 5613–5620). -/
theorem kastSInvParam_map_ofReal (n : ℕ) (s : Bool) (δ : ℕ → ℝ) :
    (kastSInvParam n s δ).map Complex.ofReal = kastRInvParam n s δ * kastRXInv n := by
  refine matrix_ext_block fun r ν p q ↦ ?_
  rw [Matrix.map_apply, Matrix.mul_apply, ← Fintype.sum_equiv (blockEquivD n) _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  dsimp only [blockEquivD, Equiv.coe_fn_mk]
  simp_rw [kastSInvParam_block, kastRInvParam_block, kastRXInv_block]
  have hterm : ∀ u : Fin n,
      (∑ v : Fin 2, ((((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
          kastBlockD n r (kastModeIdx s u) (δ (kastModeIdx s u)) p v) *
          (if u = ν then kastRX2Inv v q else 0)) =
        if u = ν then
          (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
            (kastBlockD n r (kastModeIdx s ν) (δ (kastModeIdx s ν)) * kastRX2Inv) p q
        else 0 := fun u ↦ by
    by_cases hu : u = ν
    · subst hu
      simp only [↓reduceIte, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    · simp [hu]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, kastBlockD_mul_kastRX2Inv,
    Matrix.map_apply, Complex.ofReal_mul]

/-- Exact complexification $\mathcal{S}_\pm = R_X R_\pm$ (eq. 5557). -/
theorem kastSParam_map_ofReal (n : ℕ) (s : Bool) (δ : ℕ → ℝ) :
    (kastSParam n s δ).map Complex.ofReal = kastRX n * kastRParam n s δ := by
  have hct : ((kastSInvParam n s δ).map Complex.ofReal)ᴴ =
      (kastSParam n s δ).map Complex.ofReal := by
    ext i j
    simp [kastSParam_def, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [← hct, kastSInvParam_map_ofReal, Matrix.conjTranspose_mul, kastRParam_def,
    ← kastRX_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- **Real orthogonality of $\mathcal{S}_\pm(\delta)$** (L5622): for all $n \ge 1$ and any real
phase function $\delta$ with $\delta_0 = 0$ and $\delta_{2n-k} = -\delta_k$,
$$\mathcal{S}_\pm(\delta)\,\mathcal{S}_\pm(\delta)^{\mathsf T} = I_{2n} \quad \text{and} \quad
\mathcal{S}_\pm(\delta)^{\mathsf T}\,\mathcal{S}_\pm(\delta) = I_{2n}.$$ -/
theorem kastSParam_orthogonal {n : ℕ} (hn : 1 ≤ n) (s : Bool) {δ : ℕ → ℝ}
    (hδ0 : δ 0 = 0) (hδs : ∀ k, 1 ≤ k → k < 2 * n → δ (2 * n - k) = -δ k) :
    kastSParam n s δ * kastSInvParam n s δ = 1 ∧
    kastSInvParam n s δ * kastSParam n s δ = 1 := by
  have hR := kastRParam_unitary hn s hδ0 hδs
  have hX := kastRX_unitary n
  have hmul : (kastSParam n s δ * kastSInvParam n s δ).map Complex.ofReal =
      (kastSParam n s δ).map Complex.ofReal * (kastSInvParam n s δ).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  have hC : (kastSParam n s δ * kastSInvParam n s δ).map Complex.ofReal =
      (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ).map Complex.ofReal := by
    rw [hmul, kastSParam_map_ofReal, kastSInvParam_map_ofReal]
    have h1 : (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ).map Complex.ofReal = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [h1]
    calc kastRX n * kastRParam n s δ * (kastRInvParam n s δ * kastRXInv n) =
          kastRX n * (kastRParam n s δ * kastRInvParam n s δ) * kastRXInv n := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR.1, Matrix.mul_one, hX.1]
  have h1 : kastSParam n s δ * kastSInvParam n s δ = 1 := by
    ext i j
    exact Complex.ofReal_injective (congrArg (fun M ↦ M i j) hC)
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- Block-diagonal exponential $\mathcal{V}_{\mathcal S}(\gamma) = \prod_{\nu=1}^n
\exp(\gamma_\nu \mathcal{J}_{2\nu, 2\nu-1})$ (eqs. 5561–5578). -/
noncomputable def kastCalVDiag (n : ℕ) (γ : Fin n → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  (List.ofFn fun ν : Fin n ↦
    fundJExp n ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩ (γ ν : ℂ)).prod

private lemma fundJExp_pair_block {n : ℕ} (ν r t : Fin n) (θ : ℝ) (p q : Fin 2) :
    fundJExp n ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩ (θ : ℂ)
      ⟨2 * r.val + p.val, by omega⟩ ⟨2 * t.val + q.val, by omega⟩ =
      if r = t then
        if r = ν then kaufmanRot2 θ p q else if p = q then 1 else 0
      else 0 := by
  have hne : (⟨2 * ν.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * ν.val, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  rw [fundJExp_apply_of_ne hne, fundJ_apply]
  have heq_iff : (⟨2 * r.val + p.val, by omega⟩ : Fin (2 * n)) = ⟨2 * t.val + q.val, by omega⟩ ↔
      r = t ∧ p = q := by
    constructor
    · intro h; have hv := congrArg Fin.val h; dsimp only at hv
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases hrt : r = t
  · subst hrt
    by_cases hrν : r = ν
    · subst hrν
      fin_cases p <;> fin_cases q <;>
        simp [kaufmanRot2_def, Complex.ofReal_cosh, Complex.ofReal_sinh, Fin.ext_iff] <;>
        ring
    · have hv : r.val ≠ ν.val := fun h ↦ hrν (Fin.ext h)
      have h1 : ¬((⟨2 * r.val + p.val, by omega⟩ : Fin (2 * n)) = ⟨2 * ν.val + 1, by omega⟩) := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have h2 : ¬((⟨2 * r.val + p.val, by omega⟩ : Fin (2 * n)) = ⟨2 * ν.val, by omega⟩) := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have h3 : ¬((⟨2 * ν.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * r.val + p.val, by omega⟩) :=
        Ne.symm h1
      have h4 : ¬((⟨2 * ν.val, by omega⟩ : Fin (2 * n)) = ⟨2 * r.val + p.val, by omega⟩) :=
        Ne.symm h2
      simp only [hrν, ↓reduceIte, heq_iff, true_and, h1, h2, h3, h4, or_self, false_and, sub_self,
        mul_zero, add_zero]
  · have hv : r.val ≠ t.val := fun h ↦ hrt (Fin.ext h)
    have hneq : ¬((⟨2 * r.val + p.val, by omega⟩ : Fin (2 * n)) = ⟨2 * t.val + q.val, by omega⟩) :=
      fun h ↦ hrt ((heq_iff.mp h).1)
    have h1 : ¬((⟨2 * ν.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * r.val + p.val, by omega⟩ ∧
        (⟨2 * ν.val, by omega⟩ : Fin (2 * n)) = ⟨2 * t.val + q.val, by omega⟩) := by
      rintro ⟨ha, hb⟩
      have hva := congrArg Fin.val ha; have hvb := congrArg Fin.val hb; dsimp only at hva hvb; omega
    have h2 : ¬((⟨2 * ν.val, by omega⟩ : Fin (2 * n)) = ⟨2 * r.val + p.val, by omega⟩ ∧
        (⟨2 * ν.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * t.val + q.val, by omega⟩) := by
      rintro ⟨ha, hb⟩
      have hva := congrArg Fin.val ha; have hvb := congrArg Fin.val hb; dsimp only at hva hvb; omega
    simp only [hrt, hneq, h1, h2, ↓reduceIte, sub_self, mul_zero, add_zero]

/-- Equality $\mathcal{V}_{\mathcal S}(\gamma) = \bigoplus_{\nu=1}^n \exp(-\gamma_\nu \sigma_y)$
with `kaufmanDiagRot` (eqs. 5561–5566). -/
theorem kastCalVDiag_eq_kaufmanDiagRot (n : ℕ) (γ : Fin n → ℝ) :
    kastCalVDiag n γ = kaufmanDiagRot n γ := by
  have hlist : ∀ (l : List (Fin n)), l.Nodup →
      ∀ (r t : Fin n) (p q : Fin 2),
        (l.map fun ν : Fin n ↦
            fundJExp n ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩ (γ ν : ℂ)).prod
          ⟨2 * r.val + p.val, by omega⟩ ⟨2 * t.val + q.val, by omega⟩ =
        if r = t then
          if r ∈ l then kaufmanRot2 (γ r) p q else if p = q then 1 else 0
        else 0 := by
    intro l
    induction l with
    | nil =>
      intro _ r t p q
      simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ↓reduceIte, Matrix.one_apply]
      by_cases hrt : r = t
      · subst hrt
        simp [Fin.ext_iff]
      · have hne : (⟨2 * r.val + p.val, by omega⟩ : Fin (2 * n)) ≠
            ⟨2 * t.val + q.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; exact hrt (Fin.ext (by omega))
        simp [hrt, hne]
    | cons hd tl ih =>
      intro hnd r t p q
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply,
        ← Fintype.sum_equiv (blockEquivD n) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      dsimp only [blockEquivD, Equiv.coe_fn_mk]
      simp_rw [fundJExp_pair_block, ih hnd.2]
      by_cases hrt : r = t
      · subst hrt
        have hterm : ∀ u : Fin n,
            (∑ v : Fin 2, (if r = u then if r = hd then kaufmanRot2 (γ hd) p v
                else if p = v then 1 else 0 else 0) *
              (if u = r then if u ∈ tl then kaufmanRot2 (γ u) v q
                else if v = q then 1 else 0 else 0)) =
              if u = r then
                if r = hd then kaufmanRot2 (γ hd) p q
                else if r ∈ tl then kaufmanRot2 (γ r) p q else if p = q then 1 else 0
              else 0 := fun u ↦ by
          by_cases hu : u = r
          · subst hu
            simp only [↓reduceIte]
            by_cases hhd : u = hd
            · subst hhd
              have hnot : u ∉ tl := hnd.1
              simp [hnot]
            · simp [hhd]
          · have hru : r ≠ u := Ne.symm hu
            simp [hu, hru]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, List.mem_cons]
        by_cases hhd : r = hd
        · subst hhd; simp
        · simp [hhd]
      · have hterm : ∀ u : Fin n,
            (∑ v : Fin 2, (if r = u then if r = hd then kaufmanRot2 (γ hd) p v
                else if p = v then 1 else 0 else 0) *
              (if u = t then if u ∈ tl then kaufmanRot2 (γ u) v q
                else if v = q then 1 else 0 else 0)) = 0 := fun u ↦ by
          by_cases hu : r = u
          · subst hu; simp [hrt]
          · simp [hu]
        simp_rw [hterm]
        simp [hrt]
  refine matrix_ext_block fun r t p q ↦ ?_
  rw [kastCalVDiag, List.ofFn_eq_map, hlist (List.finRange n) (List.nodup_finRange n),
    kaufmanDiagRot_block]
  simp [List.mem_finRange]

/-- Matrix-exponential identity
$\mathcal{V}_{\mathcal S}(\gamma) = \exp\!\left(\sum_{\nu=1}^n \gamma_\nu
\mathcal{J}_{2\nu, 2\nu-1}\right)$ (eqs. 5573, 5577). -/
theorem kastCalVDiag_eq_exp (n : ℕ) (γ : Fin n → ℝ) :
    kastCalVDiag n γ =
      NormedSpace.exp (∑ ν : Fin n,
        (γ ν : ℂ) • fundJ n ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩) := by
  let f : Fin n → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := fun ν ↦
    (γ ν : ℂ) • fundJ n ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩
  have hcomm : ∀ ν μ : Fin n, Commute (f ν) (f μ) := by
    intro ν μ
    by_cases h : ν = μ
    · subst h; exact Commute.refl _
    · have hv : ν.val ≠ μ.val := fun hv ↦ h (Fin.ext hv)
      have hJ : Commute (fundJ n ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩)
          (fundJ n ⟨2 * μ.val + 1, by omega⟩ ⟨2 * μ.val, by omega⟩) := by
        rw [Commute, SemiconjBy, ← sub_eq_zero, commutator_fundJ]
        have h1 : (⟨2 * ν.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * μ.val + 1, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have h2 : (⟨2 * ν.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * μ.val, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have h3 : (⟨2 * ν.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * μ.val, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have h4 : (⟨2 * ν.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * μ.val + 1, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        simp [h1, h2, h3, h4]
      exact (hJ.smul_left _).smul_right _
  have hlist : ∀ l : List (Fin n),
      NormedSpace.exp (l.map f).sum = (l.map fun ν ↦ NormedSpace.exp (f ν)).prod := by
    intro l
    induction l with
    | nil => simp [NormedSpace.exp_zero]
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, ← ih]
      have hc : Commute (f hd) (tl.map f).sum :=
        Commute.list_sum_right _ _ fun A hA ↦ by
          rcases List.mem_map.mp hA with ⟨μ, _, rfl⟩; exact hcomm hd μ
      exact Matrix.exp_add_of_commute (f hd) (tl.map f).sum hc
  have hsum : (∑ ν : Fin n, f ν) = ((List.finRange n).map f).sum := by
    rw [Fin.sum_univ_def]
  rw [kastCalVDiag, List.ofFn_eq_map]
  change ((List.finRange n).map fun ν : Fin n ↦
      fundJExp n ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩ (γ ν : ℂ)).prod =
    NormedSpace.exp (∑ ν : Fin n, f ν)
  rw [hsum, hlist]
  refine congrArg List.prod (List.map_congr_left fun ν _ ↦ ?_)
  exact fundJExp_eq_exp n _ _ (γ ν : ℂ)

/-- **Block-diagonalization of $\mathcal{V}^\pm$ by $\mathcal{S}_\pm$** (eqs. 5557–5578):
for $n \ge 1$ and $\bar a + b \ge 0$,
$$\mathcal{S}_\pm \mathcal{V}^\pm \mathcal{S}_\pm^{-1} = \mathcal{V}_{\mathcal S}^\pm =
\exp\!\left(\sum_{\nu=1}^n \gamma_\nu^\pm \mathcal{J}_{2\nu, 2\nu-1}\right).$$ -/
theorem kastS_conj_kastCalV {n : ℕ} (hn : 1 ≤ n) (s : Bool) {aDual b : ℝ} (hab : 0 ≤ aDual + b) :
    (kastSParam n s (kastDelta n aDual b)).map Complex.ofReal * kastCalV n s aDual b *
        (kastSInvParam n s (kastDelta n aDual b)).map Complex.ofReal =
      kastCalVDiag n (kaufmanSectorGamma n s aDual b) := by
  set γ := kaufmanSectorGamma n s aDual b
  set D := Matrix.diagonal fun j : Fin (2 * n) ↦
    if j.val % 2 = 0 then (Real.exp (γ ⟨j.val / 2, by omega⟩) : ℂ)
    else (Real.exp (-γ ⟨j.val / 2, by omega⟩) : ℂ)
  rw [kastSParam_map_ofReal, kastSInvParam_map_ofReal, kastCalVDiag_eq_kaufmanDiagRot]
  have hstep : kastRX n * kastRParam n s (kastDelta n aDual b) * kastCalV n s aDual b *
      (kastRInvParam n s (kastDelta n aDual b) * kastRXInv n) =
      kastRX n * D * kastRXInv n := by
    calc _ = kastRX n * (kastRParam n s (kastDelta n aDual b) * kastCalV n s aDual b *
              kastRInvParam n s (kastDelta n aDual b)) * kastRXInv n := by
            simp only [Matrix.mul_assoc]
      _ = kastRX n * D * kastRXInv n := by rw [kastR_conj_kastCalV hn s hab]
  rw [hstep]
  refine matrix_ext_block fun r t p q ↦ ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply, ← Fintype.sum_equiv (blockEquivD n) _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  dsimp only [blockEquivD, Equiv.coe_fn_mk]
  rw [kaufmanDiagRot_block]
  simp_rw [D, kastRX_block, Matrix.diagonal_mul, kastRXInv_block]
  by_cases hrt : r = t
  · subst hrt
    have hterm : ∀ u : Fin n,
        (∑ v : Fin 2, (if r = u then kastRX2 p v else 0) *
          ((if (2 * u.val + v.val) % 2 = 0 then
              (Real.exp (γ ⟨(2 * u.val + v.val) / 2, by omega⟩) : ℂ)
            else (Real.exp (-γ ⟨(2 * u.val + v.val) / 2, by omega⟩) : ℂ)) *
            if u = r then kastRX2Inv v q else 0)) =
          if u = r then (kastRX2 * Matrix.diagonal ![(Real.exp (γ r) : ℂ), (Real.exp (-γ r) : ℂ)] *
            kastRX2Inv) p q else 0 := fun u ↦ by
      by_cases hu : u = r
      · subst hu
        simp only [↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two]
        have hd1 : (2 * u.val + 1) / 2 = u.val ∧ (2 * u.val + 1) % 2 = 1 := by omega
        simp [hd1.1, hd1.2, mul_assoc]
      · have hru : r ≠ u := Ne.symm hu
        simp [hu, hru]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, kastRX2_conj_diag]
  · have hterm : ∀ u : Fin n,
        (∑ v : Fin 2, (if r = u then kastRX2 p v else 0) *
          ((if (2 * u.val + v.val) % 2 = 0 then
              (Real.exp (γ ⟨(2 * u.val + v.val) / 2, by omega⟩) : ℂ)
            else (Real.exp (-γ ⟨(2 * u.val + v.val) / 2, by omega⟩) : ℂ)) *
            if u = t then kastRX2Inv v q else 0)) = 0 := fun u ↦ by
      by_cases hu : r = u
      · subst hu; simp [hrt]
      · simp [hu]
    simp_rw [hterm]
    simp [hrt]

/-- Diagonalized block $\bar D_{kl} = R_{X,2}^{-1} D_{kl}(0) =
\mathrm{diag}(e^{i(r+1)l\pi/n}, e^{-i(r+1)l\pi/n})$ at $\delta = 0$ (eqs. 5644–5657). -/
theorem kastRX2Inv_mul_kastBlockD_zero (n : ℕ) (r : Fin n) (l : ℕ) :
    kastRX2Inv * kastBlockD n r l 0 =
      !![Complex.exp (I * (((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ))), 0;
         0, Complex.exp (-(I * (((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ))))] := by
  set w : ℂ := I * (((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ))
  have hpos : I * ((((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) +
      ((0 / 2 : ℝ) : ℂ)) = w := by simp [w]
  have hneg : I * (-(((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) -
      ((0 / 2 : ℝ) : ℂ)) = -w := by simp [w]
  have hpos2 : I * ((((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) -
      ((0 / 2 : ℝ) : ℂ)) = w := by simp [w]
  have hneg2 : I * (-(((r.val + 1 : ℕ) : ℂ) * (l : ℂ) * (Real.pi : ℂ) / (n : ℂ)) +
      ((0 / 2 : ℝ) : ℂ)) = -w := by simp [w]
  have hI2 : I * I = -1 := Complex.I_mul_I
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [kastRX2Inv_def, kastBlockD_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hpos, hneg, hpos2, hneg2]
  · calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (1 - I * I) * Complex.exp w := by ring
      _ = Complex.exp w := by rw [sqrt2_inv_mul_self_C, hI2]; norm_num
  · ring
  · ring
  · calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (1 - I * I) * Complex.exp (-w) := by ring
      _ = Complex.exp (-w) := by rw [sqrt2_inv_mul_self_C, hI2]; norm_num

private def paritySplitEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | Sum.inl r => ⟨2 * r.val, by omega⟩
    | Sum.inr r => ⟨2 * r.val + 1, by omega⟩
  invFun i :=
    if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
    else Sum.inr ⟨i.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl r =>
      have h : (2 * r.val) % 2 = 0 ∧ (2 * r.val) / 2 = r.val := by omega
      simp [h.1, h.2]
    | inr r =>
      have h : (2 * r.val + 1) % 2 = 1 ∧ (2 * r.val + 1) / 2 = r.val := by omega
      simp [h.1, h.2]
  right_inv i := by
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceIte]; exact Fin.ext (by dsimp only; omega)
    · simp only [h, ↓reduceIte]; exact Fin.ext (by dsimp only; omega)

/-- **Determinant at $\delta = 0$** (eqs. 5629–5683): $\det \mathcal{S}_\pm^{-1}(0) = 1$ via
block reorganization into $R_\pm^+ \oplus \overline{R_\pm^+}$. -/
theorem det_kastSInvParam_zero {n : ℕ} (hn : 1 ≤ n) (s : Bool) :
    (kastSInvParam n s fun _ ↦ 0).det = 1 := by
  have horth := kastSParam_orthogonal hn s (δ := fun _ ↦ 0) rfl (fun _ _ _ ↦ by simp)
  have hsq : (kastSInvParam n s fun _ ↦ 0).det * (kastSInvParam n s fun _ ↦ 0).det = 1 := by
    have h := congrArg Matrix.det horth.1
    rw [Matrix.det_mul, kastSParam_def, Matrix.det_transpose, Matrix.det_one] at h
    exact h
  have hpm : (kastSInvParam n s fun _ ↦ 0).det = 1 ∨ (kastSInvParam n s fun _ ↦ 0).det = -1 := by
    rcases mul_eq_zero.mp (by linarith :
      ((kastSInvParam n s fun _ ↦ 0).det - 1) * ((kastSInvParam n s fun _ ↦ 0).det + 1) = 0) with
      h1 | h2
    · left; linarith
    · right; linarith
  let Rplus : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun r ν ↦ (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (I * (((r.val + 1 : ℕ) : ℂ) * (kastModeIdx s ν : ℂ) * (Real.pi : ℂ) / (n : ℂ)))
  have hblock : (kastRXInv n * kastRInvParam n s (fun _ ↦ 0)).submatrix
      (paritySplitEquiv n) (paritySplitEquiv n) =
      Matrix.fromBlocks Rplus 0 0 (Rplus.map (starRingEnd ℂ)) := by
    have hprod_blk : ∀ (r ν : Fin n) (p q : Fin 2),
        (kastRXInv n * kastRInvParam n s (fun _ ↦ 0))
          ⟨2 * r.val + p.val, by omega⟩ ⟨2 * ν.val + q.val, by omega⟩ =
          (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
            (kastRX2Inv * kastBlockD n r (kastModeIdx s ν) 0) p q := by
      intro r ν p q
      rw [Matrix.mul_apply, ← Fintype.sum_equiv (blockEquivD n) _ _ (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      dsimp only [blockEquivD, Equiv.coe_fn_mk]
      simp_rw [kastRXInv_block, kastRInvParam_block]
      have hterm : ∀ u : Fin n,
          (∑ v : Fin 2, (if r = u then kastRX2Inv p v else 0) *
            ((((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
              kastBlockD n u (kastModeIdx s ν) 0 v q)) =
            if u = r then
              (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
                (kastRX2Inv * kastBlockD n r (kastModeIdx s ν) 0) p q
            else 0 := fun u ↦ by
        by_cases hu : u = r
        · subst hu
          simp only [↓reduceIte, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
        · have hru : r ≠ u := Ne.symm hu
          simp [hu, hru]
      simp_rw [hterm]
      simp
    ext x y
    cases x with
    | inl r =>
      cases y with
      | inl ν =>
        simpa [Matrix.submatrix_apply, paritySplitEquiv, Rplus,
          kastRX2Inv_mul_kastBlockD_zero] using hprod_blk r ν 0 0
      | inr ν =>
        simpa [Matrix.submatrix_apply, paritySplitEquiv, kastRX2Inv_mul_kastBlockD_zero] using
          hprod_blk r ν 0 1
    | inr r =>
      cases y with
      | inl ν =>
        simpa [Matrix.submatrix_apply, paritySplitEquiv, kastRX2Inv_mul_kastBlockD_zero] using
          hprod_blk r ν 1 0
      | inr ν =>
        have hconj : (starRingEnd ℂ) (Rplus r ν) =
            (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
              Complex.exp (-(I * (((r.val + 1 : ℕ) : ℂ) * (kastModeIdx s ν : ℂ) *
                (Real.pi : ℂ) / (n : ℂ)))) := by
          simp only [Rplus, Matrix.of_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          congr 2
          simp only [map_div₀, map_mul, Complex.conj_I, map_natCast, Complex.conj_ofReal]
          ring
        simpa [Matrix.submatrix_apply, paritySplitEquiv, hconj,
          kastRX2Inv_mul_kastBlockD_zero] using hprod_blk r ν 1 1
  have hmap_det : ((kastSInvParam n s fun _ ↦ 0).det : ℂ) =
      ((kastSInvParam n s fun _ ↦ 0).map Complex.ofReal).det :=
    RingHom.map_det Complex.ofRealHom (kastSInvParam n s fun _ ↦ 0)
  have hconj_det : (Rplus.map (starRingEnd ℂ)).det = (starRingEnd ℂ) Rplus.det := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (starRingEnd ℂ) Rplus).symm
  have hdetC : ((kastSInvParam n s fun _ ↦ 0).det : ℂ) = (Complex.normSq Rplus.det : ℂ) := by
    calc ((kastSInvParam n s fun _ ↦ 0).det : ℂ) =
          ((kastSInvParam n s fun _ ↦ 0).map Complex.ofReal).det := hmap_det
      _ = (kastRInvParam n s (fun _ ↦ 0) * kastRXInv n).det := by rw [kastSInvParam_map_ofReal]
      _ = (kastRXInv n * kastRInvParam n s (fun _ ↦ 0)).det := Matrix.det_mul_comm _ _
      _ = ((kastRXInv n * kastRInvParam n s (fun _ ↦ 0)).submatrix
            (paritySplitEquiv n) (paritySplitEquiv n)).det := by
            rw [Matrix.det_submatrix_equiv_self]
      _ = (Matrix.fromBlocks Rplus 0 0 (Rplus.map (starRingEnd ℂ))).det := by rw [hblock]
      _ = Rplus.det * (Rplus.map (starRingEnd ℂ)).det := Matrix.det_fromBlocks_zero₂₁ _ _ _
      _ = Rplus.det * (starRingEnd ℂ) Rplus.det := by rw [hconj_det]
      _ = (Complex.normSq Rplus.det : ℂ) := Complex.mul_conj Rplus.det
  have hnonneg : (0 : ℝ) ≤ (kastSInvParam n s fun _ ↦ 0).det := by
    have heq : (kastSInvParam n s fun _ ↦ 0).det = Complex.normSq Rplus.det :=
      Complex.ofReal_injective hdetC
    rw [heq]; exact Complex.normSq_nonneg _
  rcases hpm with h1 | hm1
  · exact h1
  · linarith

/-- **Exact special-orthogonal determinant $\det \mathcal{S}_\pm(\delta) = 1$** (eq. 5683):
for all $n \ge 1$, both sectors `s : Bool`, and every real phase function $\delta$ with
$\delta_0 = 0$ and $\delta_{2n - k} = -\delta_k$, $\det \mathcal{S}_\pm(\delta) = 1$
(so $\mathcal{S}_\pm \in SO(2n, \mathbb{R}) \subseteq SO(2n, \mathbb{C})$). -/
theorem det_kastSParam {n : ℕ} (hn : 1 ≤ n) (s : Bool) {δ : ℕ → ℝ}
    (hδ0 : δ 0 = 0) (hδs : ∀ k, 1 ≤ k → k < 2 * n → δ (2 * n - k) = -δ k) :
    (kastSParam n s δ).det = 1 := by
  let path : ℝ → ℕ → ℝ := fun t k ↦ t * δ k
  let f : ℝ → ℝ := fun t ↦ (kastSInvParam n s (path t)).det
  have hpath_orth : ∀ t : ℝ,
      kastSParam n s (path t) * kastSInvParam n s (path t) = 1 := fun t ↦
    (kastSParam_orthogonal hn s (by simp [path, hδ0])
      (fun k hk1 hk2 ↦ by simp [path, hδs k hk1 hk2])).1
  have hf_sq : ∀ t : ℝ, f t * f t = 1 := fun t ↦ by
    have h := congrArg Matrix.det (hpath_orth t)
    rw [Matrix.det_mul, kastSParam_def, Matrix.det_transpose, Matrix.det_one] at h
    exact h
  have hf_cases : ∀ t : ℝ, f t = 1 ∨ f t = -1 := fun t ↦ by
    have h := hf_sq t
    rcases mul_eq_zero.mp (by linarith : (f t - 1) * (f t + 1) = 0) with h1 | h2
    · left; linarith
    · right; linarith
  have hentry_cont : ∀ i j : Fin (2 * n),
      Continuous (fun t : ℝ ↦ kastSInvParam n s (path t) i j) := by
    intro i j
    let e := blockEquivD n
    obtain ⟨r, p, rfl⟩ : ∃ r : Fin n, ∃ p : Fin 2, i = e (r, p) :=
      ⟨(e.symm i).1, (e.symm i).2, (e.apply_symm_apply i).symm⟩
    obtain ⟨ν, q, rfl⟩ : ∃ ν : Fin n, ∃ q : Fin 2, j = e (ν, q) :=
      ⟨(e.symm j).1, (e.symm j).2, (e.apply_symm_apply j).symm⟩
    dsimp only [e, blockEquivD, Equiv.coe_fn_mk]
    simp_rw [kastSInvParam_block, kastBlockDTilde_def]
    fin_cases p <;> fin_cases q <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, path] <;>
      fun_prop
  have hf_cont : Continuous f := by
    dsimp only [f]
    rw [show (fun t : ℝ ↦ (kastSInvParam n s (path t)).det) =
        fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin (2 * n)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin (2 * n),
            kastSInvParam n s (path t) (σ i) i by
      ext t; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
    fun_prop
  have hf0 : f 0 = 1 := by
    have hp0 : path 0 = fun _ ↦ 0 := by ext k; simp [path]
    simpa [f, hp0] using det_kastSInvParam_zero hn s
  have hf1 : f 1 = 1 := by
    rcases hf_cases 1 with h1 | hm1
    · exact h1
    · have h0mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by rw [hf0, hm1]; norm_num
      rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn h0mem with
        ⟨t, _, ht⟩
      have := hf_sq t; rw [ht] at this; norm_num at this
  have hp1 : path 1 = δ := by ext k; simp [path]
  rw [kastSParam_def, Matrix.det_transpose]
  simpa [f, hp1] using hf1

end Papers.arxiv_2504_09661
