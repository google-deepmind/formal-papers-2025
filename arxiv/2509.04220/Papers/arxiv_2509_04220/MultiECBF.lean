module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max H. Cohen, Eugene Lavretsky, Aaron D.
   Ames, "Compatibility of Multiple Control Barrier Functions for Constrained Nonlinear
   Systems", arXiv:2509.04220 (v1), https://arxiv.org/abs/2509.04220. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04220.Preliminaries
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

/-!
# Multi-ECBF Output Box Constraints, Quadratic Program, and Compatibility (Lemma 2)

Formalizes the first half of Section 3.1 (lines 171–307) of Cohen,
Lavretsky, and Ames (`arXiv:2509.04220v1`):

1. **Output box constraints and paired ECBFs (Eqs. (14)–(17))**: `outputBoxSet`,
   `lowerOutputBarrier`, `upperOutputBarrier`, and the combined safe intersection
   `multiECBFSafeSet` together with inclusion `multiECBFSafeSet_subset_outputBoxSet`.
2. **Multi-ECBF quadratic program (Eqs. (18), (20), (21))**: drift coefficient
   `multiECBFDriftCoeff`, affine constraint vectors `multiECBFConstraintVec` and
   `multiECBFConstraintDir`, equivalence between the two QP formulations
   (`multiECBF_qp1_iff_qp2`), and QP optimality predicate `IsMultiECBFQPMinimizer`.
3. **Compatibility of multiple ECBFs (Lemma 2)**:
   `multiECBF_constraints_compatible` and explicit strict Slater interior point
   `exists_strictly_feasible_multiECBF`.
4. **Existence and uniqueness of the optimal multi-ECBF QP controller**:
   `existsUnique_isMultiECBFQPMinimizer`, `multiECBFQPController`, `multiECBFQPController_spec`,
   and `eq_multiECBFQPController_of_isMinimizer`.

## Source correspondence

- `main.tex` (Section 3.1, lines 171–313):
  - Eqs. (14)–(17): `outputBoxSet`, `lowerOutputBarrier`, `upperOutputBarrier`,
    `multiECBFSafeSet`, `multiECBFSafeSet_subset_outputBoxSet`.
  - Eqs. (18)–(21): `multiECBFDriftCoeff`, `multiECBFConstraintVec`,
    `multiECBFConstraintDir`, `multiECBF_qp1_iff_qp2`, `IsMultiECBFQPMinimizer`.
  - Lemma 2 (lines 270–307): `multiECBF_constraints_compatible`,
    `exists_strictly_feasible_multiECBF`.
  - Existence/uniqueness part of Lemma 3 (lines 311–317):
    `existsUnique_isMultiECBFQPMinimizer`, `multiECBFQPController`.

## Formalization Notes

- In Eq. (14) (`main.tex:187`), the upper bound underbrace is typeset
  as `\underline{\mathbf{y}}` instead of `\overline{\mathbf{y}}`; `outputBoxSet` uses
  `yMin i ≤ (y x).ofLp i ∧ (y x).ofLp i ≤ yMax i` as stated in the text.
- In `main.tex:225` and `248-251`, the order index `r_i` is occasionally written `r` without
  subscript; all definitions here use componentwise `r : Fin m → ℕ`.
-/

public section

open Dynamics Filter Matrix Optimization Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2509_04220

/-! ### 1. Output Box Constraints and Multi-ECBF Safe Set -/

section OutputBox

variable {n m : ℕ}

/-- Output box constraint set $\mathcal{C} = \{x \in \mathbb{R}^n : \underline{y} \le y(x) \le
\overline{y}\}$ (Eqs. (14), (16)). -/
@[expose] def outputBoxSet (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (yMin yMax : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin m, yMin i ≤ (y x).ofLp i ∧ (y x).ofLp i ≤ yMax i}

@[simp]
theorem mem_outputBoxSet_iff {y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {yMin yMax : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ outputBoxSet y yMin yMax ↔
      ∀ i : Fin m, yMin i ≤ (y x).ofLp i ∧ (y x).ofLp i ≤ yMax i := Iff.rfl

/-- Lower output barrier $\underline{h}_i(x) = y_i(x) - \underline{y}_i$ (Eq. (15)). -/
@[expose]
noncomputable def lowerOutputBarrier (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (yMin : Fin m → ℝ) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (y x).ofLp i - yMin i

@[simp]
theorem lowerOutputBarrier_apply (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (yMin : Fin m → ℝ) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    lowerOutputBarrier y yMin i x = (y x).ofLp i - yMin i := rfl

theorem lowerOutputBarrier_eq (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (yMin : Fin m → ℝ) (i : Fin m) :
    lowerOutputBarrier y yMin i = fun x ↦ (y x).ofLp i - yMin i := rfl

/-- Upper output barrier $\overline{h}_i(x) = \overline{y}_i - y_i(x)$ (Eq. (15)). -/
@[expose]
noncomputable def upperOutputBarrier (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (yMax : Fin m → ℝ) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  yMax i - (y x).ofLp i

@[simp]
theorem upperOutputBarrier_apply (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (yMax : Fin m → ℝ) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    upperOutputBarrier y yMax i x = yMax i - (y x).ofLp i := rfl

theorem upperOutputBarrier_eq (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (yMax : Fin m → ℝ) (i : Fin m) :
    upperOutputBarrier y yMax i = fun x ↦ yMax i - (y x).ofLp i := rfl

/-- Combined multi-ECBF safe set
$\mathcal{S} = \left(\bigcap_{i=1}^m \underline{\mathcal{S}}_i\right) \cap
\left(\bigcap_{i=1}^m \overline{\mathcal{S}}_i\right)$ (Eq. (17)). -/
@[expose] noncomputable def multiECBFSafeSet (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (ν : ∀ i : Fin m, Fin (r i) → ℝ)
    (yMin yMax : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (⋂ i : Fin m, ecbfSafeSet sys.f (r i) (ν i) (lowerOutputBarrier y yMin i)) ∩
    (⋂ i : Fin m, ecbfSafeSet sys.f (r i) (ν i) (upperOutputBarrier y yMax i))

theorem multiECBFSafeSet_def (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (ν : ∀ i : Fin m, Fin (r i) → ℝ)
    (yMin yMax : Fin m → ℝ) :
    multiECBFSafeSet sys y r ν yMin yMax =
      (⋂ i : Fin m, ecbfSafeSet sys.f (r i) (ν i) (lowerOutputBarrier y yMin i)) ∩
        (⋂ i : Fin m, ecbfSafeSet sys.f (r i) (ν i) (upperOutputBarrier y yMax i)) := rfl

theorem mem_multiECBFSafeSet_iff {sys : ControlAffineSystem n m}
    {y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {r : Fin m → ℕ} {ν : ∀ i : Fin m, Fin (r i) → ℝ}
    {yMin yMax : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ multiECBFSafeSet sys y r ν yMin yMax ↔
      (∀ i : Fin m, x ∈ ecbfSafeSet sys.f (r i) (ν i) (lowerOutputBarrier y yMin i)) ∧
        (∀ i : Fin m, x ∈ ecbfSafeSet sys.f (r i) (ν i) (upperOutputBarrier y yMax i)) := by
  simp [multiECBFSafeSet]

/-- Inclusion $\mathcal{S} \subseteq \mathcal{C}$ (Eq. (17)). -/
theorem multiECBFSafeSet_subset_outputBoxSet {sys : ControlAffineSystem n m}
    {y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {r : Fin m → ℕ} (hr : ∀ i : Fin m, 0 < r i) (ν : ∀ i : Fin m, Fin (r i) → ℝ)
    (yMin yMax : Fin m → ℝ) :
    multiECBFSafeSet sys y r ν yMin yMax ⊆ outputBoxSet y yMin yMax := by
  intro x hx
  rw [mem_multiECBFSafeSet_iff] at hx
  intro i
  have hlow := nonneg_of_mem_ecbfSafeSet (hr i) (hx.1 i)
  have hup := nonneg_of_mem_ecbfSafeSet (hr i) (hx.2 i)
  simp only [lowerOutputBarrier_apply, upperOutputBarrier_apply] at hlow hup
  exact ⟨by linarith, by linarith⟩

end OutputBox

/-! ### 2. Iterated Lie Derivatives of Shifted Outputs and Multi-ECBF QP Formulation -/

section QPFormulation

variable {n m : ℕ}

/-- Positive-order iterated Lie derivatives are invariant under additive constants. -/
theorem iteratedLieDeriv_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (φ : E → ℝ) (c : ℝ) :
    ∀ k : ℕ, 0 < k → iteratedLieDeriv v k (fun z ↦ φ z - c) = iteratedLieDeriv v k φ
  | 0, hk => by omega
  | 1, _ => by
    ext x
    simp only [iteratedLieDeriv_succ, iteratedLieDeriv_zero, lieDeriv_def]
    have hfderiv : fderiv ℝ (fun z ↦ φ z - c) x = fderiv ℝ φ x := by
      have hsub : (fun z ↦ φ z - c) = (fun z ↦ φ z + (-c)) := by ext z; ring
      rw [hsub, fderiv_add_const]
    rw [hfderiv]
  | k + 2, _ => by
    change lieDeriv v (iteratedLieDeriv v (k + 1) (fun z ↦ φ z - c)) =
      lieDeriv v (iteratedLieDeriv v (k + 1) φ)
    rw [iteratedLieDeriv_sub_const v φ c (k + 1) (Nat.succ_pos k)]

/-- Positive-order iterated Lie derivatives negate under `c - φ`. -/
theorem iteratedLieDeriv_const_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (φ : E → ℝ) (c : ℝ) :
    ∀ k : ℕ, 0 < k → iteratedLieDeriv v k (fun z ↦ c - φ z) = -iteratedLieDeriv v k φ
  | 0, hk => by omega
  | 1, _ => by
    ext x
    simp only [iteratedLieDeriv_succ, iteratedLieDeriv_zero, lieDeriv_def, Pi.neg_apply]
    have hfderiv : fderiv ℝ (fun z ↦ c - φ z) x = -fderiv ℝ φ x := by
      have hsub : (fun z ↦ c - φ z) = (fun z ↦ (-φ z) + c) := by ext z; ring
      rw [hsub, fderiv_add_const, fderiv_fun_neg]
    rw [hfderiv, neg_apply]
  | k + 2, _ => by
    change lieDeriv v (iteratedLieDeriv v (k + 1) (fun z ↦ c - φ z)) =
      -lieDeriv v (iteratedLieDeriv v (k + 1) φ)
    rw [iteratedLieDeriv_const_sub v φ c (k + 1) (Nat.succ_pos k)]
    ext x
    simp [lieDeriv_def, fderiv_neg]

/-- Control Lie derivative of $L_f^{r_i - 1} \underline{h}_i$ equals the decoupling row entry. -/
theorem lieDeriv_controlCol_lowerOutputBarrier (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i) (yMin : Fin m → ℝ)
    (i l : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv (sys.controlCol l)
        (iteratedLieDeriv sys.f (r i - 1) (lowerOutputBarrier y yMin i)) x =
      (decouplingRow sys y r x i).ofLp l := by
  by_cases hr1 : r i = 1
  · simp only [hr1, Nat.sub_self, iteratedLieDeriv_zero, decouplingRow_apply, lieDeriv_def]
    have hfderiv : fderiv ℝ (lowerOutputBarrier y yMin i) x =
        fderiv ℝ (fun z ↦ (y z).ofLp i) x := by
      have hsub : lowerOutputBarrier y yMin i = (fun z ↦ (y z).ofLp i + (-yMin i)) := by
        ext z; simp [sub_eq_add_neg]
      rw [hsub, fderiv_add_const]
    rw [hfderiv]
  · have hpos : 0 < r i - 1 := by have := hr i; omega
    unfold lowerOutputBarrier
    rw [iteratedLieDeriv_sub_const sys.f (fun z ↦ (y z).ofLp i) (yMin i) (r i - 1) hpos,
      decouplingRow_apply]

/-- Control Lie derivative of $L_f^{r_i - 1} \overline{h}_i$ equals minus the decoupling row
entry. -/
theorem lieDeriv_controlCol_upperOutputBarrier (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i) (yMax : Fin m → ℝ)
    (i l : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv (sys.controlCol l)
        (iteratedLieDeriv sys.f (r i - 1) (upperOutputBarrier y yMax i)) x =
      -(decouplingRow sys y r x i).ofLp l := by
  by_cases hr1 : r i = 1
  · simp only [hr1, Nat.sub_self, iteratedLieDeriv_zero, decouplingRow_apply, lieDeriv_def]
    have hfderiv : fderiv ℝ (upperOutputBarrier y yMax i) x =
        -fderiv ℝ (fun z ↦ (y z).ofLp i) x := by
      have hsub : upperOutputBarrier y yMax i = (fun z ↦ -(y z).ofLp i + yMax i) := by
        ext z; simp [sub_eq_add_neg, add_comm]
      rw [hsub, fderiv_add_const, fderiv_fun_neg]
    rw [hfderiv, neg_apply]
  · have hpos : 0 < r i - 1 := by have := hr i; omega
    unfold upperOutputBarrier
    rw [iteratedLieDeriv_const_sub sys.f (fun z ↦ (y z).ofLp i) (yMax i) (r i - 1) hpos,
      decouplingRow_apply]
    simp [lieDeriv_def, fderiv_neg]

/-- Drift term $a_i(x) := L_f^{r_i} y_i(x) + \sum_{j=1}^{r_i - 1} \alpha_{j+1}^i L_f^j y_i(x)$
(Eq. (21)). -/
@[expose] noncomputable def multiECBFDriftCoeff (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (α : ∀ i : Fin m, Fin (r i) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  iteratedLieDeriv sys.f (r i) (fun z ↦ (y z).ofLp i) x +
    ∑ j : Fin (r i - 1),
      α i ⟨j.1 + 1, by omega⟩ * iteratedLieDeriv sys.f (j.1 + 1) (fun z ↦ (y z).ofLp i) x

theorem multiECBFDriftCoeff_def (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (α : ∀ i : Fin m, Fin (r i) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    multiECBFDriftCoeff sys y r α x i =
      iteratedLieDeriv sys.f (r i) (fun z ↦ (y z).ofLp i) x +
        ∑ j : Fin (r i - 1),
          α i ⟨j.1 + 1, by omega⟩ *
            iteratedLieDeriv sys.f (j.1 + 1) (fun z ↦ (y z).ofLp i) x := rfl

/-- Affine constraint constant vector $c(x) \in \mathbb{R}^{m \oplus m}$
(Eqs. (20), (22)). -/
@[expose] noncomputable def multiECBFConstraintVec (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin m ⊕ Fin m → ℝ
  | Sum.inl i =>
      multiECBFDriftCoeff sys y r α x i + α i ⟨0, hr i⟩ * ((y x).ofLp i - yMin i)
  | Sum.inr i =>
      -multiECBFDriftCoeff sys y r α x i - α i ⟨0, hr i⟩ * ((y x).ofLp i - yMax i)

@[simp]
theorem multiECBFConstraintVec_inl (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    multiECBFConstraintVec sys y r hr α yMin yMax x (Sum.inl i) =
      multiECBFDriftCoeff sys y r α x i + α i ⟨0, hr i⟩ * ((y x).ofLp i - yMin i) := rfl

@[simp]
theorem multiECBFConstraintVec_inr (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    multiECBFConstraintVec sys y r hr α yMin yMax x (Sum.inr i) =
      -multiECBFDriftCoeff sys y r α x i - α i ⟨0, hr i⟩ * ((y x).ofLp i - yMax i) := rfl

/-- Affine constraint direction vectors $d(x) \in (\mathbb{R}^m)^{m \oplus m}$ (Eq. (22)). -/
@[expose] noncomputable def multiECBFConstraintDir (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Fin m ⊕ Fin m → EuclideanSpace ℝ (Fin m)
  | Sum.inl i => decouplingRow sys y r x i
  | Sum.inr i => -decouplingRow sys y r x i

@[simp]
theorem multiECBFConstraintDir_inl (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    multiECBFConstraintDir sys y r x (Sum.inl i) = decouplingRow sys y r x i := rfl

@[simp]
theorem multiECBFConstraintDir_inr (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    multiECBFConstraintDir sys y r x (Sum.inr i) = -decouplingRow sys y r x i := rfl

/-- Equivalence between the expanded ECBF QP constraints (Eq. (18)) and the
canonical form (Eq. (20)). -/
theorem multiECBF_qp1_iff_qp2 (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (∀ i : Fin m,
      (-(∑ k : Fin (r i), α i k * ecbfRegressors sys.f (r i) (lowerOutputBarrier y yMin i) x k) ≤
          iteratedLieDeriv sys.f (r i) (lowerOutputBarrier y yMin i) x +
            ∑ l : Fin m, u.ofLp l *
              lieDeriv (sys.controlCol l)
                (iteratedLieDeriv sys.f (r i - 1) (lowerOutputBarrier y yMin i)) x) ∧
      (-(∑ k : Fin (r i), α i k * ecbfRegressors sys.f (r i) (upperOutputBarrier y yMax i) x k) ≤
          iteratedLieDeriv sys.f (r i) (upperOutputBarrier y yMax i) x +
            ∑ l : Fin m, u.ofLp l *
              lieDeriv (sys.controlCol l)
                (iteratedLieDeriv sys.f (r i - 1) (upperOutputBarrier y yMax i)) x)) ↔
    ∀ j : Fin m ⊕ Fin m,
      0 ≤ multiECBFConstraintVec sys y r hr α yMin yMax x j +
        ⟪multiECBFConstraintDir sys y r x j, u⟫ := by
  have hsum_cast : ∀ (i : Fin m) (g : Fin (r i) → ℝ),
      ∑ k : Fin (r i), g k =
        g ⟨0, hr i⟩ + ∑ j : Fin (r i - 1), g ⟨j.1 + 1, by omega⟩ := by
    intro i g
    have hri : r i = (r i - 1) + 1 := (Nat.sub_add_cancel (hr i)).symm
    have hgen : ∀ (k : ℕ) (hk : r i = k) (f : Fin (r i) → ℝ),
        ∑ a : Fin (r i), f a = ∑ a : Fin k, f (a.cast hk.symm) := by
      rintro k rfl f; rfl
    rw [hgen ((r i - 1) + 1) hri g, Fin.sum_univ_succ]
    rfl
  have hsum_low : ∀ i : Fin m,
      ∑ k : Fin (r i), α i k * ecbfRegressors sys.f (r i) (lowerOutputBarrier y yMin i) x k =
        α i ⟨0, hr i⟩ * ((y x).ofLp i - yMin i) +
          ∑ j : Fin (r i - 1), α i ⟨j.1 + 1, by omega⟩ *
            iteratedLieDeriv sys.f (j.1 + 1) (fun z ↦ (y z).ofLp i) x := by
    intro i
    rw [hsum_cast i]
    simp only [ecbfRegressors_apply, iteratedLieDeriv_zero, lowerOutputBarrier_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold lowerOutputBarrier
    rw [congrFun (iteratedLieDeriv_sub_const sys.f (fun z ↦ (y z).ofLp i) (yMin i)
      (j.1 + 1) (Nat.succ_pos _)) x]
  have hsum_up : ∀ i : Fin m,
      ∑ k : Fin (r i), α i k * ecbfRegressors sys.f (r i) (upperOutputBarrier y yMax i) x k =
        α i ⟨0, hr i⟩ * (yMax i - (y x).ofLp i) -
          ∑ j : Fin (r i - 1), α i ⟨j.1 + 1, by omega⟩ *
            iteratedLieDeriv sys.f (j.1 + 1) (fun z ↦ (y z).ofLp i) x := by
    intro i
    rw [hsum_cast i, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [ecbfRegressors_apply, iteratedLieDeriv_zero, upperOutputBarrier_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold upperOutputBarrier
    rw [congrFun (iteratedLieDeriv_const_sub sys.f (fun z ↦ (y z).ofLp i) (yMax i)
      (j.1 + 1) (Nat.succ_pos _)) x]
    simp [mul_neg]
  have hinner_pos : ∀ i : Fin m,
      ∑ l : Fin m, u.ofLp l * (decouplingRow sys y r x i).ofLp l =
        ⟪decouplingRow sys y r x i, u⟫ := by
    intro i
    simp [PiLp.inner_apply]
  constructor
  · intro h j
    rcases j with i | i
    · obtain ⟨hlow, _⟩ := h i
      rw [hsum_low i] at hlow
      have htop : iteratedLieDeriv sys.f (r i) (lowerOutputBarrier y yMin i) x =
          iteratedLieDeriv sys.f (r i) (fun z ↦ (y z).ofLp i) x :=
        congrFun (iteratedLieDeriv_sub_const sys.f (fun z ↦ (y z).ofLp i)
          (yMin i) (r i) (hr i)) x
      rw [htop] at hlow
      simp only [lieDeriv_controlCol_lowerOutputBarrier sys y r hr yMin i _ x, hinner_pos i] at hlow
      simp only [multiECBFConstraintVec, multiECBFDriftCoeff, multiECBFConstraintDir]
      linarith
    · obtain ⟨_, hup⟩ := h i
      rw [hsum_up i] at hup
      have htop : iteratedLieDeriv sys.f (r i) (upperOutputBarrier y yMax i) x =
          -iteratedLieDeriv sys.f (r i) (fun z ↦ (y z).ofLp i) x :=
        congrFun (iteratedLieDeriv_const_sub sys.f (fun z ↦ (y z).ofLp i)
          (yMax i) (r i) (hr i)) x
      rw [htop] at hup
      simp only [lieDeriv_controlCol_upperOutputBarrier sys y r hr yMax i _ x,
        mul_neg, Finset.sum_neg_distrib, hinner_pos i] at hup
      simp only [multiECBFConstraintVec, multiECBFDriftCoeff, multiECBFConstraintDir,
        inner_neg_left]
      linarith
  · intro hall i
    refine ⟨?_, ?_⟩
    · have hlow := hall (Sum.inl i)
      simp only [multiECBFConstraintVec, multiECBFDriftCoeff, multiECBFConstraintDir] at hlow
      have htop : iteratedLieDeriv sys.f (r i) (lowerOutputBarrier y yMin i) x =
          iteratedLieDeriv sys.f (r i) (fun z ↦ (y z).ofLp i) x :=
        congrFun (iteratedLieDeriv_sub_const sys.f (fun z ↦ (y z).ofLp i)
          (yMin i) (r i) (hr i)) x
      rw [hsum_low i, htop]
      simp only [lieDeriv_controlCol_lowerOutputBarrier sys y r hr yMin i _ x, hinner_pos i]
      linarith
    · have hup := hall (Sum.inr i)
      simp only [multiECBFConstraintVec, multiECBFDriftCoeff, multiECBFConstraintDir,
        inner_neg_left] at hup
      have htop : iteratedLieDeriv sys.f (r i) (upperOutputBarrier y yMax i) x =
          -iteratedLieDeriv sys.f (r i) (fun z ↦ (y z).ofLp i) x :=
        congrFun (iteratedLieDeriv_const_sub sys.f (fun z ↦ (y z).ofLp i)
          (yMax i) (r i) (hr i)) x
      rw [hsum_up i, htop]
      simp only [lieDeriv_controlCol_upperOutputBarrier sys y r hr yMax i _ x,
        mul_neg, Finset.sum_neg_distrib, hinner_pos i]
      linarith

/-- Quadratic objective $\frac{1}{2} \|u - k_{\mathrm{d}}(x)\|_{G(x)}^2$ (Eq. (18)). -/
@[expose] noncomputable def multiECBFQPObj (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ((u.ofLp - (kd x).ofLp) ⬝ᵥ (G x *ᵥ (u.ofLp - (kd x).ofLp)))

theorem multiECBFQPObj_def (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    multiECBFQPObj G kd x u =
      (1 / 2 : ℝ) * ((u.ofLp - (kd x).ofLp) ⬝ᵥ (G x *ᵥ (u.ofLp - (kd x).ofLp))) := rfl

/-- Global primal optimality for the multi-ECBF QP at state `x` (Eq. (18)). -/
@[expose] def IsMultiECBFQPMinimizer (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ j : Fin m ⊕ Fin m,
      0 ≤ multiECBFConstraintVec sys y r hr α yMin yMax x j +
        ⟪multiECBFConstraintDir sys y r x j, u⟫) ∧
    ∀ v : EuclideanSpace ℝ (Fin m),
      (∀ j : Fin m ⊕ Fin m,
        0 ≤ multiECBFConstraintVec sys y r hr α yMin yMax x j +
          ⟪multiECBFConstraintDir sys y r x j, v⟫) →
      multiECBFQPObj G kd x u ≤ multiECBFQPObj G kd x v

/-- Constraint matrix $J(x) \in \mathbb{R}^{(m \oplus m) \times m}$ with rows
$d_j(x)^\top$ (`A = -J` in `Optimization.IsQPPrimalOpt`). -/
@[expose] noncomputable def multiECBFConstraintMatrix (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m ⊕ Fin m) (Fin m) ℝ :=
  Matrix.of fun j l ↦ (multiECBFConstraintDir sys y r x j).ofLp l

@[simp]
theorem multiECBFConstraintMatrix_apply (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin m ⊕ Fin m) (l : Fin m) :
    multiECBFConstraintMatrix sys y r x j l =
      (multiECBFConstraintDir sys y r x j).ofLp l := rfl

/-- Exact bridge between `IsMultiECBFQPMinimizer` and `Optimization.IsQPPrimalOpt`. -/
theorem isMultiECBFQPMinimizer_iff_isQPPrimalOpt (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hGsymm : (G x).IsSymm)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin m)) :
    IsMultiECBFQPMinimizer sys y r hr α yMin yMax G kd x u ↔
      IsQPPrimalOpt (G x) (-(G x *ᵥ (kd x).ofLp))
        (-multiECBFConstraintMatrix sys y r x)
        (multiECBFConstraintVec sys y r hr α yMin yMax x) u.ofLp := by
  let J := multiECBFConstraintMatrix sys y r x
  let c := multiECBFConstraintVec sys y r hr α yMin yMax x
  have hfeas : ∀ w : EuclideanSpace ℝ (Fin m),
      (∀ j, 0 ≤ c j + ⟪multiECBFConstraintDir sys y r x j, w⟫) ↔
        IsQPFeasible (-J) c w.ofLp := by
    intro w
    rw [isQPFeasible_neg_iff]
    refine forall_congr' fun j ↦ ?_
    have hdot : (J *ᵥ w.ofLp) j = ⟪multiECBFConstraintDir sys y r x j, w⟫ := by
      simp [J, multiECBFConstraintMatrix, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
    rw [hdot]
  have hobj : ∀ w : EuclideanSpace ℝ (Fin m),
      multiECBFQPObj G kd x w =
        qpObj (G x) (-(G x *ᵥ (kd x).ofLp)) w.ofLp +
          (1 / 2 : ℝ) * ((kd x).ofLp ⬝ᵥ (G x *ᵥ (kd x).ofLp)) := by
    intro w
    rw [multiECBFQPObj, qpObj_def, neg_dotProduct]
    have hquad : (w.ofLp - (kd x).ofLp) ⬝ᵥ (G x *ᵥ (w.ofLp - (kd x).ofLp)) =
        w.ofLp ⬝ᵥ (G x *ᵥ w.ofLp) - 2 * ((G x *ᵥ (kd x).ofLp) ⬝ᵥ w.ofLp) +
          (kd x).ofLp ⬝ᵥ (G x *ᵥ (kd x).ofLp) := by
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      have hcomm : w.ofLp ⬝ᵥ (G x *ᵥ (kd x).ofLp) = (G x *ᵥ (kd x).ofLp) ⬝ᵥ w.ofLp :=
        dotProduct_comm _ _
      have hsymm_term : (kd x).ofLp ⬝ᵥ (G x *ᵥ w.ofLp) = (G x *ᵥ (kd x).ofLp) ⬝ᵥ w.ofLp := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hGij : G x i j = G x j i := by
          simpa using congr_fun (congr_fun hGsymm.eq j) i
        rw [hGij]
        ring
      rw [hcomm, hsymm_term]
      ring
    rw [hquad]
    ring
  rw [IsMultiECBFQPMinimizer, isQPPrimalOpt_iff, hfeas u]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h q hq
    have hq' := h (WithLp.toLp 2 q) ((hfeas (WithLp.toLp 2 q)).mpr hq)
    rw [hobj u, hobj (WithLp.toLp 2 q)] at hq'
    linarith
  · intro h v hv
    have hv' := h v.ofLp ((hfeas v).mp hv)
    rw [hobj u, hobj v]
    linarith

end QPFormulation

/-! ### 3. Compatibility of Multiple ECBFs (Lemma 2) -/

section CompatibilityLemma

variable {n m : ℕ}

/-- **Lemma 2**:
If $y : \mathbb{R}^n \to \mathbb{R}^m$ has vector relative degree $r = (r_1, \dots, r_m)$ on
$E_{\mathrm{set}}$, $\alpha_1^i > 0$, and $\overline{y}_i > \underline{y}_i$ for all
$i \in \{1, \dots, m\}$, then the multi-ECBF QP constraints (Eqs. (18), (20))
are compatible at every $x \in E_{\mathrm{set}}$. -/
theorem multiECBF_constraints_compatible (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ E_set) :
    AreAffineConstraintsCompatible
      (multiECBFConstraintVec sys y r hr α yMin yMax x)
      (multiECBFConstraintDir sys y r x) := by
  rw [areAffineConstraintsCompatible_iff]
  intro lam hlam hsum
  have hB_unit : IsUnit (decouplingMatrix sys y r x).det := det_decouplingMatrix_isUnit hrel hx
  have hmu : ∀ i : Fin m, lam (Sum.inl i) - lam (Sum.inr i) = 0 := by
    let μ : Fin m → ℝ := fun i ↦ lam (Sum.inl i) - lam (Sum.inr i)
    have hvec : (decouplingMatrix sys y r x)ᵀ *ᵥ μ = 0 := by
      ext l
      have hl := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp l) hsum
      rw [Fintype.sum_sum_type] at hl
      simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_neg,
        Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply, multiECBFConstraintDir, decouplingRow_apply] at hl
      simp only [Matrix.mulVec, dotProduct, transpose_apply, decouplingMatrix_apply,
        Pi.zero_apply, μ]
      have hrewrite : ∑ i : Fin m,
          lieDeriv (sys.controlCol l)
            (iteratedLieDeriv sys.f (r i - 1) (fun z ↦ (y z).ofLp i)) x *
            (lam (Sum.inl i) - lam (Sum.inr i)) =
          ∑ i : Fin m, lam (Sum.inl i) *
            lieDeriv (sys.controlCol l)
              (iteratedLieDeriv sys.f (r i - 1) (fun z ↦ (y z).ofLp i)) x +
          ∑ i : Fin m, lam (Sum.inr i) *
            -lieDeriv (sys.controlCol l)
              (iteratedLieDeriv sys.f (r i - 1) (fun z ↦ (y z).ofLp i)) x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hrewrite]
      exact hl
    have hdetT : IsUnit (decouplingMatrix sys y r x)ᵀ.det := by
      simpa [Matrix.det_transpose] using hB_unit
    have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdetT.ne_zero hvec
    intro i
    exact congrFun hzero i
  rw [Fintype.sum_sum_type]
  have hcollapse : ∑ i : Fin m, lam (Sum.inl i) *
      multiECBFConstraintVec sys y r hr α yMin yMax x (Sum.inl i) +
      ∑ i : Fin m, lam (Sum.inr i) *
        multiECBFConstraintVec sys y r hr α yMin yMax x (Sum.inr i) =
      ∑ i : Fin m, lam (Sum.inl i) * (α i ⟨0, hr i⟩ * (yMax i - yMin i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq_lam : lam (Sum.inr i) = lam (Sum.inl i) := sub_eq_zero.mp (hmu i) |>.symm
    simp only [multiECBFConstraintVec, heq_lam]
    ring
  rw [hcollapse]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (hlam (Sum.inl i)) (mul_nonneg (hα1 i).le (sub_nonneg.mpr (hy i).le))

/-- Explicit strict Slater interior witness for the multi-ECBF constraints at `x ∈ E_set`:
solving $B(x) u = -a(x) - \alpha_1 \odot (y(x) - \frac{\underline{y}+\overline{y}}{2})$ yields
strict positive slack $\frac{1}{2} \alpha_1^i (\overline{y}_i - \underline{y}_i) > 0$ in every
constraint. -/
theorem exists_strictly_feasible_multiECBF (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ E_set) :
    ∃ u : EuclideanSpace ℝ (Fin m), ∀ j : Fin m ⊕ Fin m,
      (1 / 2 : ℝ) * (α (Sum.elim id id j) ⟨0, hr (Sum.elim id id j)⟩ *
        (yMax (Sum.elim id id j) - yMin (Sum.elim id id j))) ≤
        multiECBFConstraintVec sys y r hr α yMin yMax x j +
          ⟪multiECBFConstraintDir sys y r x j, u⟫ := by
  let B := decouplingMatrix sys y r x
  have hB : IsUnit B.det := det_decouplingMatrix_isUnit hrel hx
  let w : Fin m → ℝ := fun i ↦
    -multiECBFDriftCoeff sys y r α x i -
      α i ⟨0, hr i⟩ * ((y x).ofLp i - (yMin i + yMax i) / 2)
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (B⁻¹ *ᵥ w)
  have hBu : B *ᵥ u.ofLp = w := by
    change B *ᵥ (B⁻¹ *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]
  refine ⟨u, fun j ↦ ?_⟩
  rcases j with i | i
  · have hBi := congrFun hBu i
    simp only [multiECBFConstraintVec, multiECBFConstraintDir, inner_decouplingRow,
      Sum.elim_inl, id_eq]
    rw [hBi]
    simp only [w]
    have hpos : 0 < α i ⟨0, hr i⟩ * (yMax i - yMin i) :=
      mul_pos (hα1 i) (sub_pos.mpr (hy i))
    linarith
  · have hBi := congrFun hBu i
    simp only [multiECBFConstraintVec, multiECBFConstraintDir, inner_neg_left,
      inner_decouplingRow, Sum.elim_inr, id_eq]
    rw [hBi]
    simp only [w]
    have hpos : 0 < α i ⟨0, hr i⟩ * (yMax i - yMin i) :=
      mul_pos (hα1 i) (sub_pos.mpr (hy i))
    linarith

end CompatibilityLemma

/-! ### 4. Existence and Uniqueness of the Multi-ECBF QP Controller -/

section QPController

variable {n m : ℕ}

/-- Symmetry projection from positive definiteness for real matrices. -/
theorem isSymm_of_posDef {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosDef) : M.IsSymm := by
  ext i j
  simpa [Matrix.conjTranspose] using congr_fun (congr_fun hM.isHermitian.eq i) j

/-- Existence and uniqueness of the optimal multi-ECBF QP control input at every
$x \in E_{\mathrm{set}}$ when $G(x)$ is positive definite. -/
theorem existsUnique_isMultiECBFQPMinimizer (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ E_set) :
    ∃! u : EuclideanSpace ℝ (Fin m),
      IsMultiECBFQPMinimizer sys y r hr α yMin yMax G kd x u := by
  have hGsymm : (G x).IsSymm := isSymm_of_posDef (hG x hx)
  obtain ⟨u₀, hu₀⟩ := multiECBF_constraints_compatible sys y r hr hrel α hα1 yMin yMax hy hx
  let J := multiECBFConstraintMatrix sys y r x
  let c := multiECBFConstraintVec sys y r hr α yMin yMax x
  have hfeas₀ : IsQPFeasible (-J) c u₀.ofLp := by
    rw [isQPFeasible_neg_iff]
    intro j
    have hdot : (J *ᵥ u₀.ofLp) j = ⟪multiECBFConstraintDir sys y r x j, u₀⟫ := by
      simp [J, multiECBFConstraintMatrix, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
    rw [hdot]
    exact hu₀ j
  obtain ⟨pStar, hpStar, huniq⟩ := existsUnique_isQPPrimalOpt_of_posDef
    (hG x hx) (-(G x *ᵥ (kd x).ofLp)) (-J) c ⟨u₀.ofLp, hfeas₀⟩
  refine ⟨WithLp.toLp 2 pStar, ?_, ?_⟩
  · exact (isMultiECBFQPMinimizer_iff_isQPPrimalOpt sys y r hr α yMin yMax hGsymm kd _).mpr hpStar
  · intro v hv
    have hv' := (isMultiECBFQPMinimizer_iff_isQPPrimalOpt sys y r hr α yMin yMax hGsymm kd v).mp hv
    have hveq : v.ofLp = pStar := huniq v.ofLp hv'
    ext i
    exact congrFun hveq i

/-- Optimal multi-ECBF QP feedback controller $u^*(x)$ (Eq. (18)), defined via
`Classical.choose` on `E_set` and defaulting to `0` outside `E_set`. -/
noncomputable def multiECBFQPController (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (E_set : Set (EuclideanSpace ℝ (Fin n)))
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  by
    classical
    exact if hx : x ∈ E_set then
      (existsUnique_isMultiECBFQPMinimizer sys y r hr hrel α hα1 yMin yMax hy hG kd hx).choose
    else 0

/-- Optimality specification for `multiECBFQPController` at every $x \in E_{\mathrm{set}}$. -/
theorem multiECBFQPController_spec (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ E_set) :
    IsMultiECBFQPMinimizer sys y r hr α yMin yMax G kd x
      (multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd x) := by
  classical
  simp only [multiECBFQPController, hx, ↓reduceDIte]
  exact (existsUnique_isMultiECBFQPMinimizer
    sys y r hr hrel α hα1 yMin yMax hy hG kd hx).choose_spec.1

/-- Uniqueness characterization of `multiECBFQPController` on `E_set`. -/
theorem eq_multiECBFQPController_of_isMinimizer (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ E_set)
    {u : EuclideanSpace ℝ (Fin m)}
    (hu : IsMultiECBFQPMinimizer sys y r hr α yMin yMax G kd x u) :
    u = multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd x := by
  classical
  simp only [multiECBFQPController, hx, ↓reduceDIte]
  exact (existsUnique_isMultiECBFQPMinimizer
    sys y r hr hrel α hα1 yMin yMax hy hG kd hx).choose_spec.2 u hu

end QPController

end Papers.arxiv_2509_04220
