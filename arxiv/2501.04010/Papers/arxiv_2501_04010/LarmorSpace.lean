module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, Jun Zhang, "Pairs of Subspaces,
   Split Quaternions and the Modular Operator", arXiv:2501.04010 (v2),
   https://arxiv.org/abs/2501.04010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Larmor Precession Hilbert Space and Basis

Formalization of the real Hilbert space $\mathscr{V} = M_2(\mathbb{R})$, non-orthogonal basis
$\{\mathbf{e}_i\}_{i=1}^4$, complementary subspaces $\mathscr{K}$ and $\mathscr{L}$, and
metric tensor from Section 3.9 (`kms24v5.tex`, lines 2142--2200) of Jan
Naudts and Jun Zhang, *Pairs of Subspaces, Split Quaternions and the Modular Operator*
(`arXiv:2501.04010v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_04010.LarmorHilbert`: $M_2(\mathbb{R})$ equipped with the weighted trace
  inner product $s(x, y) = \mathrm{Tr}((1 - r \sigma_3) y^\top x)$ for $r \in (-1, 1)$.
* `Papers.arxiv_2501_04010.larmorE`, `larmorBasis`: the basis $\{\mathbf{e}_i\}_{i=1}^4$.
* `Papers.arxiv_2501_04010.larmorK`, `larmorL`, `isCompl_larmorK_larmorL`: complementary
  $3$- and $1$-dimensional subspaces $\mathscr{K}$ and $\mathscr{L}$.
* `Papers.arxiv_2501_04010.larmor_metric_tensor`, `larmor_metric_diag_ne_one`: exact $4 \times 4$
  metric tensor $s_{ij} = s(\mathbf{e}_i, \mathbf{e}_j)$ and counterexample showing
  $s_{11} = 1 - r \ne 1$ and $s_{22} = 1 + r \ne 1$ for $r \ne 0$.
* `Papers.arxiv_2501_04010.one_sub_pos`, `one_add_pos`, `one_sub_sq_pos`, `mat2_ext`,
  `larmor_ext`, `fin4_ext`, `fin4_forall`, `exists_larmor_param_nondegenerate`: parameter
  positivity and extensionality helpers on `LarmorHilbert r`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04010

open scoped InnerProduct InnerProductSpace

/-! ### Real Hilbert Space `LarmorHilbert r` on $M_2(\mathbb{R})$ -/

section LarmorHilbertSpace

/-- Explicit $2 \times 2$ real matrix constructor built via `Matrix.of`. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => a | ⟨0, _⟩, ⟨1, _⟩ => b
  | ⟨1, _⟩, ⟨0, _⟩ => c | ⟨1, _⟩, ⟨1, _⟩ => d
theorem mat2_def (a b c d : ℝ) : mat2 a b c d = Matrix.of (fun i j : Fin 2 ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => a | ⟨0, _⟩, ⟨1, _⟩ => b
    | ⟨1, _⟩, ⟨0, _⟩ => c | ⟨1, _⟩, ⟨1, _⟩ => d) := by rfl
@[simp] theorem mat2_zero_zero (a b c d : ℝ) : mat2 a b c d 0 0 = a := by rfl
@[simp] theorem mat2_zero_one (a b c d : ℝ) : mat2 a b c d 0 1 = b := by rfl
@[simp] theorem mat2_one_zero (a b c d : ℝ) : mat2 a b c d 1 0 = c := by rfl
@[simp] theorem mat2_one_one (a b c d : ℝ) : mat2 a b c d 1 1 = d := by rfl

/-- Entrywise extensionality for $2 \times 2$ real matrices. -/
theorem mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℝ} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- Pauli matrix $\sigma_3 = \mathrm{diag}(1, -1)$. -/
def larmorSigma3 : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 (-1)
/-- Raising spin matrix $\sigma_+$. -/
def larmorSigmaPlus : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 1 0 0
/-- Lowering spin matrix $\sigma_-$. -/
def larmorSigmaMinus : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 0 1 0
theorem larmorSigma3_def : larmorSigma3 = mat2 1 0 0 (-1) := by rfl
theorem larmorSigmaPlus_def : larmorSigmaPlus = mat2 0 1 0 0 := by rfl
theorem larmorSigmaMinus_def : larmorSigmaMinus = mat2 0 0 1 0 := by rfl
@[simp] theorem larmorSigma3_apply (i j : Fin 2) :
    larmorSigma3 i j = mat2 1 0 0 (-1) i j := by rfl
@[simp] theorem larmorSigmaPlus_apply (i j : Fin 2) :
    larmorSigmaPlus i j = mat2 0 1 0 0 i j := by rfl
@[simp] theorem larmorSigmaMinus_apply (i j : Fin 2) :
    larmorSigmaMinus i j = mat2 0 0 1 0 i j := by rfl

/-- The real Hilbert space $M_2(\mathbb{R})$ equipped with
$s(x, y) = \mathrm{Tr}((1 - r \sigma_3) y^\top x)$ for $r \in (-1, 1)$. -/
@[ext] structure LarmorHilbert (r : Set.Ioo (-1 : ℝ) 1) : Type where
  /-- Construct an element of `LarmorHilbert r` from a $2 \times 2$ real matrix. -/
  ofMatrix ::
  /-- Underlying $2 \times 2$ real matrix. -/
  toMatrix : Matrix (Fin 2) (Fin 2) ℝ

section LarmorInstances
variable {r : Set.Ioo (-1 : ℝ) 1}

@[simp] theorem toMatrix_ofMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (LarmorHilbert.ofMatrix (r := r) M).toMatrix = M := by rfl
@[simp] theorem ofMatrix_toMatrix (x : LarmorHilbert r) :
    LarmorHilbert.ofMatrix x.toMatrix = x := by rfl

/-- Entrywise extensionality for `LarmorHilbert r`. -/
theorem larmor_ext {x y : LarmorHilbert r} (h00 : x.toMatrix 0 0 = y.toMatrix 0 0)
    (h01 : x.toMatrix 0 1 = y.toMatrix 0 1) (h10 : x.toMatrix 1 0 = y.toMatrix 1 0)
    (h11 : x.toMatrix 1 1 = y.toMatrix 1 1) : x = y :=
  LarmorHilbert.ext (mat2_ext h00 h01 h10 h11)

/-- Positivity of $1 - r$ for $r \in (-1, 1)$. -/
theorem one_sub_pos (r : Set.Ioo (-1 : ℝ) 1) : 0 < 1 - (r : ℝ) := sub_pos.2 r.2.2

/-- Positivity of $1 + r$ for $r \in (-1, 1)$. -/
theorem one_add_pos (r : Set.Ioo (-1 : ℝ) 1) : 0 < 1 + (r : ℝ) := by linarith [r.2.1]

/-- Positivity of $1 - r^2$ for $r \in (-1, 1)$. -/
theorem one_sub_sq_pos (r : Set.Ioo (-1 : ℝ) 1) : 0 < 1 - (r : ℝ) ^ 2 := by
  rw [show 1 - (r : ℝ) ^ 2 = (1 - (r : ℝ)) * (1 + (r : ℝ)) by ring]
  exact mul_pos (one_sub_pos r) (one_add_pos r)

/-- Weighted trace formula $s(x, y) = \mathrm{Tr}((1 - r \sigma_3) y^\top x)$. -/
def larmorInner (r : Set.Ioo (-1 : ℝ) 1) (x y : LarmorHilbert r) : ℝ :=
  Matrix.trace ((1 - (r : ℝ) • larmorSigma3) * y.toMatrix.transpose * x.toMatrix)
theorem larmorInner_def (x y : LarmorHilbert r) : larmorInner r x y =
    Matrix.trace ((1 - (r : ℝ) • larmorSigma3) * y.toMatrix.transpose * x.toMatrix) := by rfl

private lemma larmorInner_eq_coords (x y : LarmorHilbert r) : larmorInner r x y =
    (1 - (r : ℝ)) * (x.toMatrix 0 0 * y.toMatrix 0 0 + x.toMatrix 1 0 * y.toMatrix 1 0) +
      (1 + (r : ℝ)) * (x.toMatrix 0 1 * y.toMatrix 0 1 + x.toMatrix 1 1 * y.toMatrix 1 1) := by
  rw [larmorInner_def]; simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; ring

/-- Entrywise additive commutative group structure on `LarmorHilbert r`. -/
@[instance_reducible]
def larmorAddCommGroup (r : Set.Ioo (-1 : ℝ) 1) : AddCommGroup (LarmorHilbert r) :=
  let : Zero (LarmorHilbert r) := ⟨LarmorHilbert.ofMatrix 0⟩
  let : Add (LarmorHilbert r) := ⟨fun x y ↦ LarmorHilbert.ofMatrix (x.toMatrix + y.toMatrix)⟩
  let : Neg (LarmorHilbert r) := ⟨fun x ↦ LarmorHilbert.ofMatrix (-x.toMatrix)⟩
  let : Sub (LarmorHilbert r) := ⟨fun x y ↦ LarmorHilbert.ofMatrix (x.toMatrix - y.toMatrix)⟩
  let : SMul ℕ (LarmorHilbert r) := ⟨fun n x ↦ LarmorHilbert.ofMatrix (n • x.toMatrix)⟩
  let : SMul ℤ (LarmorHilbert r) := ⟨fun n x ↦ LarmorHilbert.ofMatrix (n • x.toMatrix)⟩
  Function.Injective.addCommGroup LarmorHilbert.toMatrix (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Entrywise `ℝ`-module structure on `LarmorHilbert r`. -/
@[instance_reducible]
def larmorModuleReal (r : Set.Ioo (-1 : ℝ) 1) :
    @Module ℝ (LarmorHilbert r) _ (larmorAddCommGroup r).toAddCommMonoid :=
  let : AddCommGroup (LarmorHilbert r) := larmorAddCommGroup r
  let : SMul ℝ (LarmorHilbert r) := ⟨fun c x ↦ LarmorHilbert.ofMatrix (c • x.toMatrix)⟩
  Function.Injective.module ℝ
    ({ toFun := LarmorHilbert.toMatrix, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      LarmorHilbert r →+ Matrix (Fin 2) (Fin 2) ℝ)
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h) (fun _ _ ↦ rfl)

/-- Inner product core on `LarmorHilbert r` defined by `larmorInner r`. -/
@[instance_reducible]
def larmorInnerCore (r : Set.Ioo (-1 : ℝ) 1) :
    @InnerProductSpace.Core ℝ (LarmorHilbert r) _ (larmorAddCommGroup r) (larmorModuleReal r) :=
  let : AddCommGroup (LarmorHilbert r) := larmorAddCommGroup r
  let : Module ℝ (LarmorHilbert r) := larmorModuleReal r
  { inner := larmorInner r
    conj_inner_symm x y := by
      change larmorInner r y x = larmorInner r x y; simp only [larmorInner_eq_coords]; ring
    add_left x y z := by
      change larmorInner r (x + y) z = larmorInner r x z + larmorInner r y z
      have h (u v : LarmorHilbert r) : (u + v).toMatrix = u.toMatrix + v.toMatrix := rfl
      simp only [larmorInner_eq_coords, h, Matrix.add_apply]; ring
    smul_left x y c := by
      change larmorInner r (c • x) y = c * larmorInner r x y
      have h (a : ℝ) (u : LarmorHilbert r) : (a • u).toMatrix = a • u.toMatrix := rfl
      simp only [larmorInner_eq_coords, h, Matrix.smul_apply, smul_eq_mul]; ring
    re_inner_nonneg x := by
      change 0 ≤ larmorInner r x x; rw [larmorInner_eq_coords]
      exact add_nonneg (mul_nonneg (one_sub_pos r).le (add_nonneg (mul_self_nonneg _)
        (mul_self_nonneg _))) (mul_nonneg (one_add_pos r).le (add_nonneg (mul_self_nonneg _)
          (mul_self_nonneg _)))
    definite x hx := by
      change larmorInner r x x = 0 at hx; rw [larmorInner_eq_coords] at hx
      have hm := one_sub_pos r; have hp := one_add_pos r
      have hs (c a : ℝ) (hc : 0 < c) : 0 ≤ c * (a * a) := mul_nonneg hc.le (mul_self_nonneg _)
      have hz {a c : ℝ} (hc : c ≠ 0) (hac : c * (a * a) = 0) : a = 0 :=
        mul_self_eq_zero.1 ((mul_eq_zero.1 hac).resolve_left hc)
      have h1 := hs _ (x.toMatrix 0 0) hm; have h2 := hs _ (x.toMatrix 1 0) hm
      have h3 := hs _ (x.toMatrix 0 1) hp; have h4 := hs _ (x.toMatrix 1 1) hp
      exact larmor_ext (hz hm.ne' (by linarith)) (hz hp.ne' (by linarith))
        (hz hm.ne' (by linarith)) (hz hp.ne' (by linarith)) }

instance instNormedAddCommGroupLarmorHilbert (r : Set.Ioo (-1 : ℝ) 1) :
    NormedAddCommGroup (LarmorHilbert r) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (LarmorHilbert r) _
    (larmorAddCommGroup r) (larmorModuleReal r) (larmorInnerCore r)
instance instInnerProductSpaceLarmorHilbert (r : Set.Ioo (-1 : ℝ) 1) :
    InnerProductSpace ℝ (LarmorHilbert r) :=
  @InnerProductSpace.ofCore ℝ (LarmorHilbert r) _ (larmorAddCommGroup r) (larmorModuleReal r)
    (@InnerProductSpace.Core.toCore ℝ (LarmorHilbert r) _
      (larmorAddCommGroup r) (larmorModuleReal r) (larmorInnerCore r))

@[simp] theorem toMatrix_zero : (0 : LarmorHilbert r).toMatrix = 0 := by rfl
@[simp] theorem toMatrix_add (x y : LarmorHilbert r) : (x + y).toMatrix = x.toMatrix + y.toMatrix :=
  by rfl
@[simp] theorem toMatrix_neg (x : LarmorHilbert r) : (-x).toMatrix = -x.toMatrix := by rfl
@[simp] theorem toMatrix_sub (x y : LarmorHilbert r) : (x - y).toMatrix = x.toMatrix - y.toMatrix :=
  by rfl
@[simp] theorem toMatrix_smul (c : ℝ) (x : LarmorHilbert r) :
    (c • x).toMatrix = c • x.toMatrix := by rfl

/-- Trace definition of the inner product on `LarmorHilbert r`. -/
theorem larmor_inner_eq_trace (x y : LarmorHilbert r) : ⟪x, y⟫_ℝ =
    Matrix.trace ((1 - (r : ℝ) • larmorSigma3) * y.toMatrix.transpose * x.toMatrix) := by
  change larmorInner r x y = _; rw [larmorInner_def]

/-- Explicit entrywise expansion of the inner product on `LarmorHilbert r`. -/
theorem larmor_inner_eq (x y : LarmorHilbert r) : ⟪x, y⟫_ℝ =
    (1 - (r : ℝ)) * (x.toMatrix 0 0 * y.toMatrix 0 0 + x.toMatrix 1 0 * y.toMatrix 1 0) +
      (1 + (r : ℝ)) * (x.toMatrix 0 1 * y.toMatrix 0 1 + x.toMatrix 1 1 * y.toMatrix 1 1) :=
  larmorInner_eq_coords x y

/-- `ℝ`-linear equivalence `LarmorHilbert r ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ`. -/
def larmorEquivMatrix (r : Set.Ioo (-1 : ℝ) 1) :
    LarmorHilbert r ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun := LarmorHilbert.toMatrix; invFun := LarmorHilbert.ofMatrix
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
instance instFiniteDimensionalLarmorHilbert (r : Set.Ioo (-1 : ℝ) 1) :
    FiniteDimensional ℝ (LarmorHilbert r) := (larmorEquivMatrix r).symm.finiteDimensional
instance instCompleteSpaceLarmorHilbert (r : Set.Ioo (-1 : ℝ) 1) :
    CompleteSpace (LarmorHilbert r) := FiniteDimensional.completeSpace ℝ (LarmorHilbert r)

end LarmorInstances
end LarmorHilbertSpace

/-! ### Basis $\{\mathbf{e}_i\}_{i=1}^4$, Subspaces $\mathscr K, \mathscr L$, and Metric Tensor -/

section LarmorBasisAndSubspaces
variable (r : Set.Ioo (-1 : ℝ) 1)

/-- Extensionality for functions on `Fin 4`. -/
theorem fin4_ext {f g : Fin 4 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by ext i; fin_cases i <;> assumption

/-- Universal quantification over `Fin 4` from the four component cases. -/
theorem fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := fun i ↦ by fin_cases i <;> assumption

/-- Basis vector $\mathbf{e}_1 = \mathrm{mat2}\ 1\ 0\ 0\ 0$. -/
def larmorE1 : LarmorHilbert r := LarmorHilbert.ofMatrix (mat2 1 0 0 0)
/-- Basis vector $\mathbf{e}_2 = \mathrm{mat2}\ 0\ 0\ 0\ 1$. -/
def larmorE2 : LarmorHilbert r := LarmorHilbert.ofMatrix (mat2 0 0 0 1)
/-- Basis vector $\mathbf{e}_3 = \mathrm{mat2}\ 0\ (1-r)\ (1+r)\ 0$. -/
def larmorE3 : LarmorHilbert r := LarmorHilbert.ofMatrix (mat2 0 (1 - (r : ℝ)) (1 + (r : ℝ)) 0)
/-- Basis vector $\mathbf{e}_4 = \mathrm{mat2}\ 0\ (1-r)\ (-(1+r))\ 0$. -/
def larmorE4 : LarmorHilbert r := LarmorHilbert.ofMatrix (mat2 0 (1 - (r : ℝ)) (-(1 + (r : ℝ))) 0)
theorem larmorE1_def : larmorE1 r = LarmorHilbert.ofMatrix (mat2 1 0 0 0) := by rfl
theorem larmorE2_def : larmorE2 r = LarmorHilbert.ofMatrix (mat2 0 0 0 1) := by rfl
theorem larmorE3_def :
    larmorE3 r = LarmorHilbert.ofMatrix (mat2 0 (1 - (r : ℝ)) (1 + (r : ℝ)) 0) := by rfl
theorem larmorE4_def :
    larmorE4 r = LarmorHilbert.ofMatrix (mat2 0 (1 - (r : ℝ)) (-(1 + (r : ℝ))) 0) := by rfl
@[simp] theorem toMatrix_larmorE1 : (larmorE1 r).toMatrix = mat2 1 0 0 0 := by rfl
@[simp] theorem toMatrix_larmorE2 : (larmorE2 r).toMatrix = mat2 0 0 0 1 := by rfl
@[simp] theorem toMatrix_larmorE3 :
    (larmorE3 r).toMatrix = mat2 0 (1 - (r : ℝ)) (1 + (r : ℝ)) 0 := by rfl
@[simp] theorem toMatrix_larmorE4 :
    (larmorE4 r).toMatrix = mat2 0 (1 - (r : ℝ)) (-(1 + (r : ℝ))) 0 := by rfl

/-- Indexed family $\{\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3, \mathbf{e}_4\}$. -/
def larmorE : Fin 4 → LarmorHilbert r
  | ⟨0, _⟩ => larmorE1 r | ⟨1, _⟩ => larmorE2 r | ⟨2, _⟩ => larmorE3 r | ⟨3, _⟩ => larmorE4 r
theorem larmorE_def : larmorE r = fun i : Fin 4 ↦ match i with
    | ⟨0, _⟩ => larmorE1 r | ⟨1, _⟩ => larmorE2 r
    | ⟨2, _⟩ => larmorE3 r | ⟨3, _⟩ => larmorE4 r := by rfl
@[simp] theorem larmorE_zero : larmorE r 0 = larmorE1 r := by rfl
@[simp] theorem larmorE_one : larmorE r 1 = larmorE2 r := by rfl
@[simp] theorem larmorE_two : larmorE r 2 = larmorE3 r := by rfl
@[simp] theorem larmorE_three : larmorE r 3 = larmorE4 r := by rfl

private lemma larmor_linComb_e (a b c d : ℝ) :
    (a • larmorE1 r + b • larmorE2 r + c • larmorE3 r + d • larmorE4 r).toMatrix =
      mat2 a ((c + d) * (1 - (r : ℝ))) ((c - d) * (1 + (r : ℝ))) b :=
  mat2_ext (by simp) (by simp; ring) (by simp; ring) (by simp)

/-- Coordinate linear equivalence `LarmorHilbert r ≃ₗ[ℝ] (Fin 4 → ℝ)` for
$\{\mathbf{e}_i\}_{i=1}^4$. -/
def larmorEquivFin4 : LarmorHilbert r ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x i := match i with
    | ⟨0, _⟩ => x.toMatrix 0 0 | ⟨1, _⟩ => x.toMatrix 1 1
    | ⟨2, _⟩ => (x.toMatrix 0 1 / (1 - (r : ℝ)) + x.toMatrix 1 0 / (1 + (r : ℝ))) / 2
    | ⟨3, _⟩ => (x.toMatrix 0 1 / (1 - (r : ℝ)) - x.toMatrix 1 0 / (1 + (r : ℝ))) / 2
  invFun c := c 0 • larmorE1 r + c 1 • larmorE2 r + c 2 • larmorE3 r + c 3 • larmorE4 r
  map_add' _ _ := fin4_ext (by simp) (by simp) (by simp; ring) (by simp; ring)
  map_smul' _ _ := fin4_ext (by simp) (by simp) (by simp; ring) (by simp; ring)
  left_inv x := by
    have hm := (one_sub_pos r).ne'; have hp := (one_add_pos r).ne'
    refine LarmorHilbert.ext ?_; rw [larmor_linComb_e]
    exact mat2_ext (by simp) (by simp; field_simp; ring) (by simp; field_simp; ring) (by simp)
  right_inv c := by
    have hm := (one_sub_pos r).ne'; have hp := (one_add_pos r).ne'
    refine fin4_ext ?_ ?_ ?_ ?_ <;> dsimp only <;> rw [larmor_linComb_e] <;> simp
    · field_simp; ring
    · field_simp; ring

/-- Bundled basis $\{\mathbf{e}_i\}_{i=1}^4$ of `LarmorHilbert r`. -/
def larmorBasis : Module.Basis (Fin 4) ℝ (LarmorHilbert r) :=
  Module.Basis.ofEquivFun (larmorEquivFin4 r)
theorem larmorBasis_def : larmorBasis r = Module.Basis.ofEquivFun (larmorEquivFin4 r) := by rfl
@[simp] theorem larmorBasis_apply (i : Fin 4) : larmorBasis r i = larmorE r i := by
  fin_cases i <;> (dsimp [larmorBasis, larmorEquivFin4]; simp)

/-- Subspace $\mathscr K = \mathrm{span}\{\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3\}$. -/
def larmorK : Submodule ℝ (LarmorHilbert r) :=
  Submodule.span ℝ {larmorE1 r, larmorE2 r, larmorE3 r}
/-- Subspace $\mathscr L = \mathbb{R}\mathbf{e}_4$. -/
def larmorL : Submodule ℝ (LarmorHilbert r) := Submodule.span ℝ {larmorE4 r}
theorem larmorK_def : larmorK r = Submodule.span ℝ {larmorE1 r, larmorE2 r, larmorE3 r} := by rfl
theorem larmorL_def : larmorL r = Submodule.span ℝ {larmorE4 r} := by rfl
@[simp] theorem larmorE1_mem_larmorK : larmorE1 r ∈ larmorK r :=
  Submodule.subset_span (Set.mem_insert _ _)
@[simp] theorem larmorE2_mem_larmorK : larmorE2 r ∈ larmorK r :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
@[simp] theorem larmorE3_mem_larmorK : larmorE3 r ∈ larmorK r :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
@[simp] theorem larmorE4_mem_larmorL : larmorE4 r ∈ larmorL r := Submodule.subset_span rfl

/-- Coordinate characterization of membership in $\mathscr K$. -/
theorem mem_larmorK_iff {x : LarmorHilbert r} :
    x ∈ larmorK r ↔ (1 + (r : ℝ)) * x.toMatrix 0 1 = (1 - (r : ℝ)) * x.toMatrix 1 0 := by
  constructor
  · intro hx; rw [larmorK_def] at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with rfl | rfl | rfl
      · simp
      · simp
      · simp only [toMatrix_larmorE3, mat2_zero_one, mat2_one_zero]; ring
    | zero => simp
    | add u v _ _ hu hv => simp; linear_combination hu + hv
    | smul a u _ hu => simp; linear_combination a * hu
  · intro hbal; have hm := (one_sub_pos r).ne'
    have hx : x = x.toMatrix 0 0 • larmorE1 r + x.toMatrix 1 1 • larmorE2 r +
        (x.toMatrix 0 1 / (1 - (r : ℝ))) • larmorE3 r := by
      rw [← add_zero (_ + _ + _), ← zero_smul ℝ (larmorE4 r)]
      refine LarmorHilbert.ext ?_; rw [larmor_linComb_e, add_zero]
      exact mat2_ext (by simp) (by simp; field_simp) (by simp; field_simp; linarith [hbal])
        (by simp)
    rw [hx]; exact (larmorK r).add_mem ((larmorK r).add_mem ((larmorK r).smul_mem _
      (larmorE1_mem_larmorK r)) ((larmorK r).smul_mem _ (larmorE2_mem_larmorK r)))
      ((larmorK r).smul_mem _ (larmorE3_mem_larmorK r))

/-- Coordinate characterization of membership in $\mathscr L$. -/
theorem mem_larmorL_iff {x : LarmorHilbert r} : x ∈ larmorL r ↔
    x.toMatrix 0 0 = 0 ∧ x.toMatrix 1 1 = 0 ∧
      (1 + (r : ℝ)) * x.toMatrix 0 1 = -((1 - (r : ℝ)) * x.toMatrix 1 0) := by
  rw [larmorL_def, Submodule.mem_span_singleton]; constructor
  · rintro ⟨c, rfl⟩; exact ⟨by simp, by simp, by simp; ring⟩
  · rintro ⟨h00, h11, hbal⟩; have hm := (one_sub_pos r).ne'
    refine ⟨x.toMatrix 0 1 / (1 - (r : ℝ)), larmor_ext (by simp [h00]) ?_ ?_ (by simp [h11])⟩
    · simp; field_simp
    · simp; field_simp; linarith [hbal]

/-- Trivial intersection $\mathscr K \cap \mathscr L = \{0\}$. -/
theorem larmorK_inf_larmorL : larmorK r ⊓ larmorL r = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rcases Submodule.mem_inf.1 hx with ⟨hxK, hxL⟩
  rw [mem_larmorK_iff] at hxK; rcases (mem_larmorL_iff r).1 hxL with ⟨h00, h11, hbal⟩
  have h01 : x.toMatrix 0 1 = 0 :=
    (mul_eq_zero.1 (by linarith)).resolve_left (one_add_pos r).ne'
  have h10 : x.toMatrix 1 0 = 0 :=
    (mul_eq_zero.1 (by linarith)).resolve_left (one_sub_pos r).ne'
  exact (Submodule.mem_bot ℝ).2 (larmor_ext h00 h01 h10 h11)

/-- Total span $\mathscr K + \mathscr L = \mathscr V$. -/
theorem larmorK_sup_larmorL : larmorK r ⊔ larmorL r = ⊤ := by
  rw [eq_top_iff]; intro x _; let c := (larmorEquivFin4 r) x
  have hx : x = (c 0 • larmorE1 r + c 1 • larmorE2 r + c 2 • larmorE3 r) + c 3 • larmorE4 r :=
    ((larmorEquivFin4 r).left_inv x).symm
  rw [hx]; exact Submodule.add_mem_sup ((larmorK r).add_mem ((larmorK r).add_mem
    ((larmorK r).smul_mem _ (larmorE1_mem_larmorK r))
    ((larmorK r).smul_mem _ (larmorE2_mem_larmorK r)))
    ((larmorK r).smul_mem _ (larmorE3_mem_larmorK r)))
    ((larmorL r).smul_mem _ (larmorE4_mem_larmorL r))

/-- Complementarity of $\mathscr K$ and $\mathscr L$ (`IsCompl (larmorK r) (larmorL r)`). -/
theorem isCompl_larmorK_larmorL : IsCompl (larmorK r) (larmorL r) :=
  ⟨disjoint_iff.2 (larmorK_inf_larmorL r), codisjoint_iff.2 (larmorK_sup_larmorL r)⟩

/-- Dimension $\dim_{\mathbb{R}}(\mathscr V) = 4$. -/
theorem finrank_larmorHilbert : Module.finrank ℝ (LarmorHilbert r) = 4 := by
  rw [Module.finrank_eq_card_basis (larmorBasis r), Fintype.card_fin]
/-- Dimension $\dim_{\mathbb{R}}(\mathscr L) = 1$. -/
theorem finrank_larmorL : Module.finrank ℝ (larmorL r) = 1 := by
  have he4 : larmorE4 r ≠ 0 := fun h ↦
    (one_sub_pos r).ne' (by simpa using congrArg (fun z : LarmorHilbert r ↦ z.toMatrix 0 1) h)
  rw [larmorL_def, finrank_span_singleton he4]
/-- Dimension $\dim_{\mathbb{R}}(\mathscr K) = 3$. -/
theorem finrank_larmorK : Module.finrank ℝ (larmorK r) = 3 := by
  have htot := Submodule.finrank_sup_add_finrank_inf_eq (larmorK r) (larmorL r)
  rw [larmorK_sup_larmorL, larmorK_inf_larmorL, finrank_top, finrank_larmorHilbert,
    finrank_bot, add_zero, finrank_larmorL] at htot; omega

private lemma larmorE_val_apply (n : ℕ) (hn : n < 4) :
    (larmorE r ⟨n, hn⟩).toMatrix = match n with
      | 0 => mat2 1 0 0 0 | 1 => mat2 0 0 0 1
      | 2 => mat2 0 (1 - (r : ℝ)) (1 + (r : ℝ)) 0
      | _ => mat2 0 (1 - (r : ℝ)) (-(1 + (r : ℝ))) 0 := by
  rcases n with _ | _ | _ | _ | _ <;> first | rfl | omega

/-- Complete $4 \times 4$ metric tensor $s_{ij} = \langle \mathbf{e}_i, \mathbf{e}_j \rangle$. -/
theorem larmor_metric_tensor (i j : Fin 4) :
    ⟪larmorE r i, larmorE r j⟫_ℝ = match i.val, j.val with
      | 0, 0 => 1 - (r : ℝ) | 1, 1 => 1 + (r : ℝ)
      | 2, 2 => 2 * (1 - (r : ℝ) ^ 2) | 3, 3 => 2 * (1 - (r : ℝ) ^ 2)
      | 2, 3 => -2 * (r : ℝ) * (1 - (r : ℝ) ^ 2) | 3, 2 => -2 * (r : ℝ) * (1 - (r : ℝ) ^ 2)
      | _, _ => 0 := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  rw [larmor_inner_eq, larmorE_val_apply r i hi, larmorE_val_apply r j hj]
  rcases i with _ | _ | _ | _ | _ <;> try omega
  all_goals rcases j with _ | _ | _ | _ | _ <;> try omega
  all_goals
    (dsimp only; simp only [mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]; ring)

theorem inner_larmorE1_self : ⟪larmorE1 r, larmorE1 r⟫_ℝ = 1 - (r : ℝ) := larmor_metric_tensor r 0 0
theorem inner_larmorE2_self : ⟪larmorE2 r, larmorE2 r⟫_ℝ = 1 + (r : ℝ) := larmor_metric_tensor r 1 1
theorem inner_larmorE3_self : ⟪larmorE3 r, larmorE3 r⟫_ℝ = 2 * (1 - (r : ℝ) ^ 2) :=
  larmor_metric_tensor r 2 2
theorem inner_larmorE4_self : ⟪larmorE4 r, larmorE4 r⟫_ℝ = 2 * (1 - (r : ℝ) ^ 2) :=
  larmor_metric_tensor r 3 3
theorem inner_larmorE3_larmorE4 : ⟪larmorE3 r, larmorE4 r⟫_ℝ = -2 * (r : ℝ) * (1 - (r : ℝ) ^ 2) :=
  larmor_metric_tensor r 2 3
theorem inner_larmorE4_larmorE3 : ⟪larmorE4 r, larmorE3 r⟫_ℝ = -2 * (r : ℝ) * (1 - (r : ℝ) ^ 2) :=
  larmor_metric_tensor r 3 2

/-- For $r \ne 0$, the basis $\{\mathbf{e}_i\}_{i=1}^4$ is not orthogonal
(`kms24v5.tex`, Section 3.9, line 2188). -/
theorem inner_larmorE3_larmorE4_ne_zero (hr : (r : ℝ) ≠ 0) :
    ⟪larmorE3 r, larmorE4 r⟫_ℝ ≠ 0 := by
  rw [inner_larmorE3_larmorE4]
  have h1 : 1 - (r : ℝ) ^ 2 ≠ 0 := (one_sub_sq_pos r).ne'
  exact mul_ne_zero (mul_ne_zero (by norm_num) hr) h1

/-- Counterexample showing $s(\mathbf{e}_1, \mathbf{e}_1) = 1 - r \ne 1$ and
$s(\mathbf{e}_2, \mathbf{e}_2) = 1 + r \ne 1$ for every $r \ne 0$. -/
theorem larmor_metric_diag_ne_one (hr : (r : ℝ) ≠ 0) :
    ⟪larmorE1 r, larmorE1 r⟫_ℝ ≠ 1 ∧ ⟪larmorE2 r, larmorE2 r⟫_ℝ ≠ 1 := by
  rw [inner_larmorE1_self, inner_larmorE2_self]
  exact ⟨fun h ↦ hr (by linarith), fun h ↦ hr (by linarith)⟩

/-- Concrete witness at $r = 1 / 2$ of $s_{11} = 1 / 2 \ne 1$ and $s_{22} = 3 / 2 \ne 1$. -/
theorem larmor_metric_diag_ne_one_half :
    let r : Set.Ioo (-1 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    ⟪larmorE1 r, larmorE1 r⟫_ℝ = 1 / 2 ∧ ⟪larmorE2 r, larmorE2 r⟫_ℝ = 3 / 2 ∧
      ⟪larmorE1 r, larmorE1 r⟫_ℝ ≠ 1 ∧ ⟪larmorE2 r, larmorE2 r⟫_ℝ ≠ 1 := by
  intro r; rw [inner_larmorE1_self, inner_larmorE2_self]; norm_num [r]

/-- Non-degenerate parameter witness $r \in (-1, 1)$ with $r \ne 0$. -/
theorem exists_larmor_param_nondegenerate : ∃ r : Set.Ioo (-1 : ℝ) 1, (r : ℝ) ≠ 0 :=
  ⟨⟨1 / 2, by norm_num⟩, by norm_num⟩

end LarmorBasisAndSubspaces

end Papers.arxiv_2501_04010
