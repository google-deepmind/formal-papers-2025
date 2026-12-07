module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicheng Tang, Pradip Kattel, J. H. Pixley,
   Natan Andrei, "Two Channel Kondo behavior in the quantum XX chain with a boundary defect",
   arXiv:2501.16415 (v2), https://arxiv.org/abs/2501.16415v2, DOI:
   https://doi.org/10.1103/t78z-pyfr. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic

/-!
# Boundary Conformal Field Theory and Ising Modular $S$-Matrix

This module formalizes the boundary conformal field theory (bCFT) data of the critical Ising
model used in Section II of Tang–Kattel–Pixley–Andrei (`arXiv:2501.16415v2`, Eqs. (10)–(11)) to
derive the universal $g$-function ratio $g = g_{\mathrm{UV}} / g_{\mathrm{IR}} = \sqrt{2}$
and impurity boundary entropy $S_{\mathrm{imp}} = \ln \sqrt{2} = \frac{1}{2} \ln 2$ for the
Neumann-to-Dirichlet boundary RG flow in the $J < \sqrt{2}$ overscreened Kondo regime.

All results are proved from Mathlib under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions and results

- `Papers.arxiv_2501_16415.IsingPrimary`: primary fields $\mathbb{I}, \epsilon, \sigma$ with
  `IsingPrimary.toFin : IsingPrimary ≃ Fin 3`, `Fintype`, and `conformalWeight` ($0, 1/2, 1/16$).
- `Papers.arxiv_2501_16415.isingModularS`: the $3 \times 3$ Ising modular $S$-matrix, with
  symmetry (`isingModularS_transpose`), involution (`isingModularS_mul_self`), determinant
  (`isingModularS_det`), and vacuum-row positivity (`isingModularS_idOp_pos`).
- `Papers.arxiv_2501_16415.cardyCoeff` and `Papers.arxiv_2501_16415.verlindeCoeff`: Cardy
  reflection coefficients $B_\alpha^j = S_{\alpha j} / \sqrt{S_{\mathbb{I} j}}$, boundary-state
  orthonormality (`cardyCoeff_overlap`), Cardy consistency (`cardyCoeff_verlinde`), and the
  Ising fusion ring (`verlindeCoeff_spin_spin`, etc.).
- `Papers.arxiv_2501_16415.isingBoundaryG`, `Papers.arxiv_2501_16415.isingBoundaryGRatio`,
  and `Papers.arxiv_2501_16415.isingBoundaryEntropy`: boundary $g$-factors, the RG flow ratio
  $g_{\mathrm{UV}} / g_{\mathrm{IR}} = S_{\mathbb{I},\sigma} / S_{\mathbb{I},\mathbb{I}}
  = \sqrt{2}$ (`isingBoundaryGRatio_eq_sMatrixRatio`, `isingBoundaryGRatio_eq_sqrt_two`),
  strict decrease $g_{\mathrm{IR}} < g_{\mathrm{UV}}$ (`isingBoundaryG_strict_decrease`), and
  the impurity entropy $S_{\mathrm{imp}} = \frac{1}{2} \ln 2$
  (`isingBoundaryEntropy_eq_half_log_two`).
-/

public section

namespace Papers.arxiv_2501_16415

open scoped Matrix

/-! ### Ising Primary Fields and Conformal Dimensions -/

/-- The three primary fields of the minimal-model Ising conformal field theory:
identity $\mathbb{I}$, energy density $\epsilon$, and spin $\sigma$. -/
inductive IsingPrimary : Type
  | idOp
  | energy
  | spin
  deriving DecidableEq, Repr

/-- Equivalence between `IsingPrimary` and `Fin 3` ordering
$(\mathbb{I}, \epsilon, \sigma) \leftrightarrow (0, 1, 2)$. -/
def IsingPrimary.toFin : IsingPrimary ≃ Fin 3 where
  toFun
    | .idOp => 0
    | .energy => 1
    | .spin => 2
  invFun
    | ⟨0, _⟩ => .idOp
    | ⟨1, _⟩ => .energy
    | ⟨2, _⟩ => .spin
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by
    rintro ⟨_ | _ | _ | k, hk⟩
    · rfl
    · rfl
    · rfl
    · omega

instance : Fintype IsingPrimary :=
  Fintype.ofEquiv (Fin 3) IsingPrimary.toFin.symm

/-- Expand a finite sum over `IsingPrimary` into its three primary components. -/
@[simp]
theorem sum_isingPrimary {M : Type*} [AddCommMonoid M] (f : IsingPrimary → M) :
    ∑ a : IsingPrimary, f a = f .idOp + f .energy + f .spin := by
  rw [← Equiv.sum_comp IsingPrimary.toFin.symm f, Fin.sum_univ_three]; rfl

/-- Holomorphic conformal weight $h_a \in \mathbb{Q}$ of an Ising primary field:
$h_{\mathbb{I}} = 0$, $h_\epsilon = 1/2$, and $h_\sigma = 1/16$. -/
def conformalWeight : IsingPrimary → ℚ
  | .idOp => 0
  | .energy => 1 / 2
  | .spin => 1 / 16

/-- Unapplied definitional equation for `conformalWeight`. -/
theorem conformalWeight_def :
    conformalWeight = fun a : IsingPrimary ↦
      match a with
      | .idOp => (0 : ℚ)
      | .energy => 1 / 2
      | .spin => 1 / 16 := by
  funext a; cases a <;> rfl

/-- The identity primary $\mathbb{I}$ has conformal weight $h_{\mathbb{I}} = 0$. -/
@[simp] theorem conformalWeight_idOp : conformalWeight .idOp = 0 := by rfl

/-- The energy primary $\epsilon$ has conformal weight $h_\epsilon = 1/2$. -/
@[simp] theorem conformalWeight_energy : conformalWeight .energy = 1 / 2 := by rfl

/-- The spin primary $\sigma$ has conformal weight $h_\sigma = 1/16$. -/
@[simp] theorem conformalWeight_spin : conformalWeight .spin = 1 / 16 := by rfl

/-- Every Ising primary field has non-negative conformal weight. -/
theorem conformalWeight_nonneg (a : IsingPrimary) : 0 ≤ conformalWeight a := by
  cases a <;> norm_num

/-- Only the identity primary has vanishing conformal weight. -/
theorem conformalWeight_eq_zero_iff (a : IsingPrimary) : conformalWeight a = 0 ↔ a = .idOp := by
  cases a <;> norm_num

/-! ### Ising Modular $S$-Matrix -/

/-- The modular $S$-matrix of the Ising CFT in the basis $(\mathbb{I}, \epsilon, \sigma)$. -/
noncomputable def isingModularS : Matrix IsingPrimary IsingPrimary ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | .idOp, .idOp => 1 / 2
    | .idOp, .energy => 1 / 2
    | .idOp, .spin => Real.sqrt 2 / 2
    | .energy, .idOp => 1 / 2
    | .energy, .energy => 1 / 2
    | .energy, .spin => -(Real.sqrt 2 / 2)
    | .spin, .idOp => Real.sqrt 2 / 2
    | .spin, .energy => -(Real.sqrt 2 / 2)
    | .spin, .spin => 0

/-- Unapplied definitional equation for `isingModularS`. -/
theorem isingModularS_def :
    isingModularS = Matrix.of fun a b ↦
      match a, b with
      | .idOp, .idOp => 1 / 2
      | .idOp, .energy => 1 / 2
      | .idOp, .spin => Real.sqrt 2 / 2
      | .energy, .idOp => 1 / 2
      | .energy, .energy => 1 / 2
      | .energy, .spin => -(Real.sqrt 2 / 2)
      | .spin, .idOp => Real.sqrt 2 / 2
      | .spin, .energy => -(Real.sqrt 2 / 2)
      | .spin, .spin => 0 := by rfl

/-- Entry $S_{\mathbb{I}, \mathbb{I}} = 1/2$. -/
@[simp] theorem isingModularS_idOp_idOp : isingModularS .idOp .idOp = 1 / 2 := by rfl

/-- Entry $S_{\mathbb{I}, \epsilon} = 1/2$. -/
@[simp] theorem isingModularS_idOp_energy : isingModularS .idOp .energy = 1 / 2 := by rfl

/-- Entry $S_{\mathbb{I}, \sigma} = \sqrt{2}/2$. -/
@[simp] theorem isingModularS_idOp_spin : isingModularS .idOp .spin = Real.sqrt 2 / 2 := by rfl

/-- Entry $S_{\epsilon, \mathbb{I}} = 1/2$. -/
@[simp] theorem isingModularS_energy_idOp : isingModularS .energy .idOp = 1 / 2 := by rfl

/-- Entry $S_{\epsilon, \epsilon} = 1/2$. -/
@[simp] theorem isingModularS_energy_energy : isingModularS .energy .energy = 1 / 2 := by rfl

/-- Entry $S_{\epsilon, \sigma} = -\sqrt{2}/2$. -/
@[simp]
theorem isingModularS_energy_spin : isingModularS .energy .spin = -(Real.sqrt 2 / 2) := by rfl

/-- Entry $S_{\sigma, \mathbb{I}} = \sqrt{2}/2$. -/
@[simp] theorem isingModularS_spin_idOp : isingModularS .spin .idOp = Real.sqrt 2 / 2 := by rfl

/-- Entry $S_{\sigma, \epsilon} = -\sqrt{2}/2$. -/
@[simp]
theorem isingModularS_spin_energy : isingModularS .spin .energy = -(Real.sqrt 2 / 2) := by rfl

/-- Entry $S_{\sigma, \sigma} = 0$. -/
@[simp] theorem isingModularS_spin_spin : isingModularS .spin .spin = 0 := by rfl

private lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- The Ising modular $S$-matrix is symmetric ($S^T = S$). -/
theorem isingModularS_transpose : isingModularSᵀ = isingModularS := by
  ext a b; cases a <;> cases b <;> rfl

/-- Entrywise symmetry $S_{a, b} = S_{b, a}$ of the Ising modular $S$-matrix. -/
theorem isingModularS_symm (a b : IsingPrimary) : isingModularS a b = isingModularS b a :=
  congrFun (congrFun isingModularS_transpose b) a

/-- The Ising modular $S$-matrix squares to the identity ($S^2 = I$). -/
theorem isingModularS_mul_self : isingModularS * isingModularS = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply, sum_isingPrimary]
  cases a <;> cases b <;> simp <;> ring_nf <;> norm_num [sqrt_two_sq]

/-- The Ising modular $S$-matrix is real orthogonal ($S^T S = I$). -/
theorem isingModularS_transpose_mul_self : isingModularSᵀ * isingModularS = 1 := by
  rw [isingModularS_transpose, isingModularS_mul_self]

/-- The determinant of the Ising modular $S$-matrix is $\det(S) = -1$. -/
theorem isingModularS_det : isingModularS.det = -1 := by
  rw [← Matrix.det_reindex_self IsingPrimary.toFin isingModularS, Matrix.det_fin_three]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, IsingPrimary.toFin,
    Equiv.coe_fn_symm_mk, isingModularS_idOp_idOp, isingModularS_idOp_energy,
    isingModularS_idOp_spin, isingModularS_energy_idOp, isingModularS_energy_energy,
    isingModularS_energy_spin, isingModularS_spin_idOp, isingModularS_spin_energy,
    isingModularS_spin_spin]
  ring_nf; norm_num [sqrt_two_sq]

/-- Every entry in the vacuum row $S_{\mathbb{I}, j}$ is strictly positive. -/
theorem isingModularS_idOp_pos (j : IsingPrimary) : 0 < isingModularS .idOp j := by
  cases j <;> simp

/-- Every entry in the vacuum row $S_{\mathbb{I}, j}$ is nonzero. -/
theorem isingModularS_idOp_ne_zero (j : IsingPrimary) : isingModularS .idOp j ≠ 0 :=
  (isingModularS_idOp_pos j).ne'

private lemma sq_sqrt_isingModularS_idOp (j : IsingPrimary) :
    Real.sqrt (isingModularS .idOp j) ^ 2 = isingModularS .idOp j :=
  Real.sq_sqrt (isingModularS_idOp_pos j).le

/-! ### Cardy Reflection Coefficients and Verlinde Fusion Rules -/

/-- Cardy reflection coefficient $B_\alpha^j = S_{\alpha j} / \sqrt{S_{\mathbb{I} j}}$
expanding $|B_\alpha\rangle = \sum_j B_\alpha^j |j\rangle\rangle$ in the Ishibashi basis. -/
noncomputable def cardyCoeff (α j : IsingPrimary) : ℝ :=
  isingModularS α j / Real.sqrt (isingModularS .idOp j)

/-- Definitional equation for `cardyCoeff`. -/
theorem cardyCoeff_def (α j : IsingPrimary) :
    cardyCoeff α j = isingModularS α j / Real.sqrt (isingModularS .idOp j) := by rfl

private lemma one_div_sqrt_half : (1 / 2 : ℝ) / Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
  have h1 : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [h1]; field_simp [hs]; linarith [sqrt_two_sq]

private lemma sqrt_half_div_sqrt_half :
    (Real.sqrt 2 / 2 : ℝ) / Real.sqrt (1 / 2 : ℝ) = 1 := by
  have h1 : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [h1]; field_simp [hs]; exact sqrt_two_sq

/-- Cardy reflection coefficient $B_{\mathbb{I}}^{\mathbb{I}} = 1 / \sqrt{2}$. -/
@[simp] theorem cardyCoeff_idOp_idOp : cardyCoeff .idOp .idOp = 1 / Real.sqrt 2 := by
  rw [cardyCoeff_def, isingModularS_idOp_idOp]; exact one_div_sqrt_half

/-- Cardy reflection coefficient $B_\epsilon^{\mathbb{I}} = 1 / \sqrt{2}$. -/
@[simp] theorem cardyCoeff_energy_idOp : cardyCoeff .energy .idOp = 1 / Real.sqrt 2 := by
  rw [cardyCoeff_def, isingModularS_energy_idOp, isingModularS_idOp_idOp]; exact one_div_sqrt_half

/-- Cardy reflection coefficient $B_\sigma^{\mathbb{I}} = 1$. -/
@[simp] theorem cardyCoeff_spin_idOp : cardyCoeff .spin .idOp = 1 := by
  rw [cardyCoeff_def, isingModularS_spin_idOp, isingModularS_idOp_idOp]
  exact sqrt_half_div_sqrt_half

/-- Cardy reflection coefficient $B_\sigma^\sigma = 0$. -/
@[simp] theorem cardyCoeff_spin_spin : cardyCoeff .spin .spin = 0 := by simp [cardyCoeff_def]

/-- Boundary-state overlap orthonormality:
$\sum_j B_\alpha^j B_\beta^j S_{\mathbb{I} j} = \delta_{\alpha \beta}$. -/
theorem cardyCoeff_overlap (α β : IsingPrimary) :
    ∑ j : IsingPrimary, cardyCoeff α j * cardyCoeff β j * isingModularS .idOp j =
      if α = β then 1 else 0 := by
  have hterm : ∀ j : IsingPrimary,
      cardyCoeff α j * cardyCoeff β j * isingModularS .idOp j =
        isingModularS α j * isingModularS j β := by
    intro j
    rw [cardyCoeff_def, cardyCoeff_def, div_mul_div_comm, ← sq, sq_sqrt_isingModularS_idOp,
      div_mul_cancel₀ _ (isingModularS_idOp_ne_zero j), isingModularS_symm β j]
  simp_rw [hterm]
  have hmul : (isingModularS * isingModularS) α β =
      (1 : Matrix IsingPrimary IsingPrimary ℝ) α β := by rw [isingModularS_mul_self]
  simpa [Matrix.mul_apply, Matrix.one_apply] using hmul

/-- Verlinde fusion coefficient $N_{ab}^c = \sum_j S_{aj} S_{bj} S_{cj} / S_{\mathbb{I} j}$. -/
noncomputable def verlindeCoeff (a b c : IsingPrimary) : ℝ :=
  ∑ j : IsingPrimary,
    isingModularS a j * isingModularS b j * isingModularS c j / isingModularS .idOp j

/-- Definitional equation for `verlindeCoeff`. -/
theorem verlindeCoeff_def (a b c : IsingPrimary) :
    verlindeCoeff a b c =
      ∑ j : IsingPrimary,
        isingModularS a j * isingModularS b j * isingModularS c j / isingModularS .idOp j := by
  rfl

/-- Cardy consistency condition: $\sum_j B_\alpha^j B_\beta^j S_{cj} = N_{\alpha\beta}^c$. -/
theorem cardyCoeff_verlinde (α β c : IsingPrimary) :
    ∑ j : IsingPrimary, cardyCoeff α j * cardyCoeff β j * isingModularS c j =
      verlindeCoeff α β c := by
  rw [verlindeCoeff_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cardyCoeff_def, cardyCoeff_def, div_mul_div_comm, ← sq, sq_sqrt_isingModularS_idOp,
    div_mul_eq_mul_div]

/-- Fusion with the identity primary: $N_{\mathbb{I}, b}^c = \delta_{b, c}$. -/
theorem verlindeCoeff_idOp_left (b c : IsingPrimary) :
    verlindeCoeff .idOp b c = if b = c then 1 else 0 := by
  have hterm : ∀ j : IsingPrimary,
      isingModularS .idOp j * isingModularS b j * isingModularS c j / isingModularS .idOp j =
        isingModularS b j * isingModularS j c := by
    intro j
    rw [mul_assoc, mul_div_cancel_left₀ _ (isingModularS_idOp_ne_zero j), isingModularS_symm c j]
  rw [verlindeCoeff_def]; simp_rw [hterm]
  have hmul : (isingModularS * isingModularS) b c =
      (1 : Matrix IsingPrimary IsingPrimary ℝ) b c := by rw [isingModularS_mul_self]
  simpa [Matrix.mul_apply, Matrix.one_apply] using hmul

/-- Energy–energy fusion rule $\epsilon \times \epsilon = \mathbb{I}$
($N_{\epsilon, \epsilon}^c = \delta_{c, \mathbb{I}}$). -/
theorem verlindeCoeff_energy_energy (c : IsingPrimary) :
    verlindeCoeff .energy .energy c = if c = .idOp then 1 else 0 := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [verlindeCoeff_def, sum_isingPrimary]
  cases c <;> simp <;> field_simp [hs] <;> ring_nf <;> norm_num [sqrt_two_sq]

/-- Energy–spin fusion rule $\epsilon \times \sigma = \sigma$
($N_{\epsilon, \sigma}^c = \delta_{c, \sigma}$). -/
theorem verlindeCoeff_energy_spin (c : IsingPrimary) :
    verlindeCoeff .energy .spin c = if c = .spin then 1 else 0 := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [verlindeCoeff_def, sum_isingPrimary]
  cases c <;> simp; field_simp [hs]; ring_nf; norm_num [sqrt_two_sq]

/-- Spin–spin fusion rule $\sigma \times \sigma = \mathbb{I} + \epsilon$
($N_{\sigma, \sigma}^{\mathbb{I}} = N_{\sigma, \sigma}^\epsilon = 1$,
$N_{\sigma, \sigma}^\sigma = 0$). -/
theorem verlindeCoeff_spin_spin (c : IsingPrimary) :
    verlindeCoeff .spin .spin c = if c = .spin then 0 else 1 := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [verlindeCoeff_def, sum_isingPrimary]
  cases c <;> simp <;> field_simp [hs] <;> ring_nf <;> norm_num [sqrt_two_sq]

/-! ### Boundary $g$-Function, RG Flow Ratio, and Impurity Entropy -/

/-- Affleck–Ludwig boundary degeneracy $g_\alpha = \langle \mathbb{I} | B_\alpha \rangle
= B_\alpha^{\mathbb{I}} = S_{\alpha, \mathbb{I}} / \sqrt{S_{\mathbb{I}, \mathbb{I}}}$. -/
noncomputable def isingBoundaryG (α : IsingPrimary) : ℝ := cardyCoeff α .idOp

/-- Definitional equation for `isingBoundaryG`. -/
theorem isingBoundaryG_def (α : IsingPrimary) : isingBoundaryG α = cardyCoeff α .idOp := by rfl

/-- Expression $g_\alpha = S_{\alpha, \mathbb{I}} / \sqrt{S_{\mathbb{I}, \mathbb{I}}}$. -/
theorem isingBoundaryG_eq_sMatrix_div_sqrt (α : IsingPrimary) :
    isingBoundaryG α = isingModularS α .idOp / Real.sqrt (isingModularS .idOp .idOp) := by rfl

/-- Dirichlet (fixed $+$) boundary condition: $g_{\mathbb{I}} = 1 / \sqrt{2}$. -/
@[simp] theorem isingBoundaryG_idOp : isingBoundaryG .idOp = 1 / Real.sqrt 2 := cardyCoeff_idOp_idOp

/-- Dirichlet (fixed $-$) boundary condition: $g_\epsilon = 1 / \sqrt{2}$. -/
@[simp]
theorem isingBoundaryG_energy : isingBoundaryG .energy = 1 / Real.sqrt 2 := cardyCoeff_energy_idOp

/-- Neumann (free) boundary condition: $g_\sigma = 1$. -/
@[simp] theorem isingBoundaryG_spin : isingBoundaryG .spin = 1 := cardyCoeff_spin_idOp

/-- Every Ising conformal boundary condition has strictly positive $g$-factor. -/
theorem isingBoundaryG_pos (α : IsingPrimary) : 0 < isingBoundaryG α := by cases α <;> simp

/-- The $g$-function ratio $g = g_{\mathrm{UV}} / g_{\mathrm{IR}} = g_\sigma / g_{\mathbb{I}}$
for the Neumann ($\sigma$) to Dirichlet ($\mathbb{I}$) boundary RG flow (Eq. (11)). -/
noncomputable def isingBoundaryGRatio : ℝ := isingBoundaryG .spin / isingBoundaryG .idOp

/-- Definitional equation for `isingBoundaryGRatio`. -/
theorem isingBoundaryGRatio_def :
    isingBoundaryGRatio = isingBoundaryG .spin / isingBoundaryG .idOp := by rfl

/-- Modular $S$-matrix ratio $g_{\mathrm{UV}} / g_{\mathrm{IR}} =
S_{\mathbb{I}, \sigma} / S_{\mathbb{I}, \mathbb{I}}$ (Eq. (11)). -/
theorem isingBoundaryGRatio_eq_sMatrixRatio :
    isingBoundaryGRatio = isingModularS .idOp .spin / isingModularS .idOp .idOp := by
  rw [isingBoundaryGRatio_def, isingBoundaryG_spin, isingBoundaryG_idOp,
    isingModularS_idOp_spin, isingModularS_idOp_idOp]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs]

/-- Exact evaluation $g = g_{\mathrm{UV}} / g_{\mathrm{IR}} = \sqrt{2}$ (Eq. (11)). -/
theorem isingBoundaryGRatio_eq_sqrt_two : isingBoundaryGRatio = Real.sqrt 2 := by
  rw [isingBoundaryGRatio_def, isingBoundaryG_spin, isingBoundaryG_idOp, one_div_div, div_one]

/-- Strict decrease $g_{\mathrm{IR}} = g_{\mathbb{I}} < g_\sigma = g_{\mathrm{UV}}$ along the
Neumann-to-Dirichlet boundary RG flow, consistent with the $g$-theorem for $J < \sqrt{2}$. -/
theorem isingBoundaryG_strict_decrease : isingBoundaryG .idOp < isingBoundaryG .spin := by
  rw [isingBoundaryG_idOp, isingBoundaryG_spin, div_lt_one (by positivity)]
  have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
  rw [h1]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Impurity boundary entropy $S_{\mathrm{imp}} = \ln g$ from the boundary RG flow. -/
noncomputable def isingBoundaryEntropy : ℝ := Real.log isingBoundaryGRatio

/-- Definitional equation for `isingBoundaryEntropy`. -/
theorem isingBoundaryEntropy_def : isingBoundaryEntropy = Real.log isingBoundaryGRatio := by rfl

/-- Boundary CFT derivation $S_{\mathrm{imp}} = \ln \sqrt{2}$. -/
theorem isingBoundaryEntropy_eq_log_sqrt_two :
    isingBoundaryEntropy = Real.log (Real.sqrt 2) := by
  rw [isingBoundaryEntropy_def, isingBoundaryGRatio_eq_sqrt_two]

/-- Equivalent form $S_{\mathrm{imp}} = \frac{1}{2} \ln 2$ matching the thermodynamic IR
residual entropy $S_{\mathrm{imp}}(T \to 0) = \ln \sqrt{2}$. -/
theorem isingBoundaryEntropy_eq_half_log_two :
    isingBoundaryEntropy = (1 / 2 : ℝ) * Real.log 2 := by
  rw [isingBoundaryEntropy_eq_log_sqrt_two, Real.log_sqrt (by norm_num)]; ring

/-- The impurity boundary entropy is strictly positive ($S_{\mathrm{imp}} > 0$). -/
theorem isingBoundaryEntropy_pos : 0 < isingBoundaryEntropy := by
  rw [isingBoundaryEntropy_eq_half_log_two]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end Papers.arxiv_2501_16415

end
