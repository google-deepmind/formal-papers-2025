module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Cornillault, Samuel Belliard,
   "Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
   thermodynamic limits", arXiv:2509.11797, https://arxiv.org/abs/2509.11797v3, DOI:
   https://doi.org/10.21468/SciPostPhys.20.3.076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11797.PartitionDeterminants

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix B: Correspondence with the Partial Domain Wall Boundary Conditions (pDWBC) Model

Formalizes Appendix B (`\label{pDWBC}`, `article_hiver_2024.tex:1426–1525`,
Figs `fig:correspondance`, `fig:six_vertex_arrow`) of Cornillault–Belliard (`arXiv:2509.11797`):
1. **Spin-to-arrow correspondence & conservation**: `HorizArrow`, `VertArrow`, `BoundaryDir`,
   explicit equivalences on `Fin 2`, `rMatrix2_arrow_flow_conservation`, `rMatrix2_two_in_two_out`,
   `rMatrix2_nonzero_cases`, `bulkTransferOp_spin_conservation`, and `_arrow_flow_conservation`.
2. **Definition `\label{defpDWBC}`**: `boundaryBasisKet`, `boundaryBasisBra`, `pdwbcPartitionFn`,
   and `Finset.powersetCard` equivalence (`pdwbcPartitionFn_eq_sum_powersetCard`).
3. **General-twist expansion & Proposition `\label{ZpDWBC}`**: `partitionFn_pdwbc_twist_expansion`,
   `pdwbcPartitionFn_eq_choose_mul_mixedIzerginFactor`, `k = 0`/`m - n` specializations, square
   DWBC match (`pdwbcPartitionFn_self_zero_eq_dwbc`, `_modIzerginK3`), and `nonvacuity_pdwbc_rect`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix TensorProduct

namespace Papers.arxiv_2509_11797

private lemma finTwo_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma fullTwistOp_eq_map {n m : ℕ} (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    fullTwistOp (n := n) (m := m) B Chat =
      PiTensorProduct.map (Sum.elim (fun _ ↦ B.toLin') (fun _ ↦ Chat.toLin')) := rfl

private lemma slotSwapOp_eq_slotPermOp {n m : ℕ} (i : Fin n) (j : Fin m) :
    slotSwapOp i j = slotPermOp (Sum.inl i) (Sum.inr j) := rfl

private lemma latticeBasis_eq (n m : ℕ) :
    latticeBasis n m = Basis.piTensorProduct fun _ ↦ Pi.basisFun ℂ (Fin 2) := rfl

private lemma list_foldr_comp_mem {α M : Type*} [AddCommMonoid M] [Module ℂ M]
    (S : Submodule ℂ M) (f : α → Module.End ℂ M) (hf : ∀ a x, x ∈ S → f a x ∈ S)
    (l : List α) {x : M} (hx : x ∈ S) :
    l.foldr (fun a acc ↦ f a ∘ₗ acc) LinearMap.id x ∈ S := by
  induction l with
  | nil => simpa using hx
  | cons a _ ih => simp only [List.foldr_cons, LinearMap.comp_apply]; exact hf a _ ih

private lemma list_foldr_comp_comm {α M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : α → Module.End ℂ M) (T : Module.End ℂ M) (hf : ∀ a, f a ∘ₗ T = T ∘ₗ f a)
    (l : List α) :
    l.foldr (fun a acc ↦ f a ∘ₗ acc) LinearMap.id ∘ₗ T =
      T ∘ₗ l.foldr (fun a acc ↦ f a ∘ₗ acc) LinearMap.id := by
  induction l with
  | nil => simp
  | cons a _ ih =>
    simp only [List.foldr_cons, LinearMap.comp_assoc, ih]
    rw [← LinearMap.comp_assoc, hf a, LinearMap.comp_assoc]

/-! ### Section 1: Spin-to-arrow correspondence and local vertex flow conservation -/

/-- Arrow direction on a horizontal lattice line (oriented right to left in QISM). -/
inductive HorizArrow : Type | left | right deriving DecidableEq

/-- Arrow direction on a vertical lattice line (oriented bottom to top in QISM). -/
inductive VertArrow : Type | up | down deriving DecidableEq

/-- Direction of a boundary edge arrow relative to the `n × m` lattice rectangle. -/
inductive BoundaryDir : Type | inward | outward deriving DecidableEq

/-- Bijection between horizontal spins (`0 = ketUp`, `1 = ketDown`) and horizontal arrows. -/
def spinToHorizArrow : Fin 2 ≃ HorizArrow where
  toFun s := if s = 0 then .left else .right
  invFun | .left => 0 | .right => 1
  left_inv s := by fin_cases s <;> rfl
  right_inv a := by cases a <;> rfl

theorem spinToHorizArrow_def :
    ⇑spinToHorizArrow = fun s : Fin 2 ↦ if s = 0 then HorizArrow.left else HorizArrow.right := by
  rfl
@[simp] theorem spinToHorizArrow_apply (s : Fin 2) :
    spinToHorizArrow s = if s = 0 then HorizArrow.left else HorizArrow.right := by rfl
@[simp] theorem spinToHorizArrow_symm_left : spinToHorizArrow.symm .left = 0 := by rfl
@[simp] theorem spinToHorizArrow_symm_right : spinToHorizArrow.symm .right = 1 := by rfl

/-- Bijection between vertical spins (`0 = ketUp`, `1 = ketDown`) and vertical arrows. -/
def spinToVertArrow : Fin 2 ≃ VertArrow where
  toFun s := if s = 0 then .up else .down
  invFun | .up => 0 | .down => 1
  left_inv s := by fin_cases s <;> rfl
  right_inv a := by cases a <;> rfl

theorem spinToVertArrow_def :
    ⇑spinToVertArrow = fun s : Fin 2 ↦ if s = 0 then VertArrow.up else VertArrow.down := by rfl
@[simp] theorem spinToVertArrow_apply (s : Fin 2) :
    spinToVertArrow s = if s = 0 then VertArrow.up else VertArrow.down := by rfl
@[simp] theorem spinToVertArrow_symm_up : spinToVertArrow.symm .up = 0 := by rfl
@[simp] theorem spinToVertArrow_symm_down : spinToVertArrow.symm .down = 1 := by rfl

/-- Horizontal arrow to boundary direction at East (`true`) or West (`false`). -/
def horizArrowToDir (atEast : Bool) : HorizArrow ≃ BoundaryDir where
  toFun a := if atEast then (match a with | .left => .inward | .right => .outward)
    else (match a with | .left => .outward | .right => .inward)
  invFun d := if atEast then (match d with | .inward => .left | .outward => .right)
    else (match d with | .inward => .right | .outward => .left)
  left_inv a := by cases atEast <;> cases a <;> rfl
  right_inv d := by cases atEast <;> cases d <;> rfl

theorem horizArrowToDir_def (atEast : Bool) :
    ⇑(horizArrowToDir atEast) = fun a ↦
      if atEast then (match a with | .left => .inward | .right => .outward)
      else (match a with | .left => .outward | .right => .inward) := by rfl
@[simp] theorem horizArrowToDir_apply (atEast : Bool) (a : HorizArrow) :
    horizArrowToDir atEast a =
      if atEast then (match a with | .left => .inward | .right => .outward)
      else (match a with | .left => .outward | .right => .inward) := by rfl

/-- Vertical arrow to boundary direction at South (`true`) or North (`false`). -/
def vertArrowToDir (atSouth : Bool) : VertArrow ≃ BoundaryDir where
  toFun a := if atSouth then (match a with | .up => .inward | .down => .outward)
    else (match a with | .up => .outward | .down => .inward)
  invFun d := if atSouth then (match d with | .inward => .up | .outward => .down)
    else (match d with | .inward => .down | .outward => .up)
  left_inv a := by cases atSouth <;> cases a <;> rfl
  right_inv d := by cases atSouth <;> cases d <;> rfl

theorem vertArrowToDir_def (atSouth : Bool) :
    ⇑(vertArrowToDir atSouth) = fun a ↦
      if atSouth then (match a with | .up => .inward | .down => .outward)
      else (match a with | .up => .outward | .down => .inward) := by rfl
@[simp] theorem vertArrowToDir_apply (atSouth : Bool) (a : VertArrow) :
    vertArrowToDir atSouth a =
      if atSouth then (match a with | .up => .inward | .down => .outward)
      else (match a with | .up => .outward | .down => .inward) := by rfl

/-- Eastern boundary spin to boundary arrow direction (`0 ↔ inward`). -/
def eastSpinToBoundaryDir : Fin 2 ≃ BoundaryDir := spinToHorizArrow.trans (horizArrowToDir true)
theorem eastSpinToBoundaryDir_def :
    eastSpinToBoundaryDir = spinToHorizArrow.trans (horizArrowToDir true) := by rfl
@[simp] theorem eastSpinToBoundaryDir_apply (s : Fin 2) :
    eastSpinToBoundaryDir s = if s = 0 then .inward else .outward := by fin_cases s <;> rfl
@[simp] theorem eastSpinToBoundaryDir_symm_apply (d : BoundaryDir) :
    eastSpinToBoundaryDir.symm d = match d with | .inward => 0 | .outward => 1 := by
  cases d <;> rfl

/-- Western boundary spin to boundary arrow direction (`1 ↔ inward`). -/
def westSpinToBoundaryDir : Fin 2 ≃ BoundaryDir := spinToHorizArrow.trans (horizArrowToDir false)
theorem westSpinToBoundaryDir_def :
    westSpinToBoundaryDir = spinToHorizArrow.trans (horizArrowToDir false) := by rfl
@[simp] theorem westSpinToBoundaryDir_apply (s : Fin 2) :
    westSpinToBoundaryDir s = if s = 0 then .outward else .inward := by fin_cases s <;> rfl
@[simp] theorem westSpinToBoundaryDir_symm_apply (d : BoundaryDir) :
    westSpinToBoundaryDir.symm d = match d with | .inward => 1 | .outward => 0 := by
  cases d <;> rfl

/-- Southern boundary spin to boundary arrow direction (`0 ↔ inward`). -/
def southSpinToBoundaryDir : Fin 2 ≃ BoundaryDir := spinToVertArrow.trans (vertArrowToDir true)
theorem southSpinToBoundaryDir_def :
    southSpinToBoundaryDir = spinToVertArrow.trans (vertArrowToDir true) := by rfl
@[simp] theorem southSpinToBoundaryDir_apply (s : Fin 2) :
    southSpinToBoundaryDir s = if s = 0 then .inward else .outward := by fin_cases s <;> rfl
@[simp] theorem southSpinToBoundaryDir_symm_apply (d : BoundaryDir) :
    southSpinToBoundaryDir.symm d = match d with | .inward => 0 | .outward => 1 := by
  cases d <;> rfl

/-- Northern boundary spin to boundary arrow direction (`1 ↔ inward`). -/
def northSpinToBoundaryDir : Fin 2 ≃ BoundaryDir := spinToVertArrow.trans (vertArrowToDir false)
theorem northSpinToBoundaryDir_def :
    northSpinToBoundaryDir = spinToVertArrow.trans (vertArrowToDir false) := by rfl
@[simp] theorem northSpinToBoundaryDir_apply (s : Fin 2) :
    northSpinToBoundaryDir s = if s = 0 then .outward else .inward := by fin_cases s <;> rfl
@[simp] theorem northSpinToBoundaryDir_symm_apply (d : BoundaryDir) :
    northSpinToBoundaryDir.symm d = match d with | .inward => 1 | .outward => 0 := by
  cases d <;> rfl

/-- Predicate expressing that an eastern edge spin `s` points inward (`s = 0`). -/
def isEastInward (s : Fin 2) : Prop := eastSpinToBoundaryDir s = .inward
theorem isEastInward_def : isEastInward = fun s ↦ eastSpinToBoundaryDir s = .inward := by rfl
@[simp] theorem isEastInward_iff (s : Fin 2) : isEastInward s ↔ s = 0 := by
  rw [isEastInward_def]; fin_cases s <;> simp

/-- Predicate expressing that a western edge spin `s` points inward (`s = 1`). -/
def isWestInward (s : Fin 2) : Prop := westSpinToBoundaryDir s = .inward
theorem isWestInward_def : isWestInward = fun s ↦ westSpinToBoundaryDir s = .inward := by rfl
@[simp] theorem isWestInward_iff (s : Fin 2) : isWestInward s ↔ s = 1 := by
  rw [isWestInward_def]; fin_cases s <;> simp

/-- Predicate expressing that a northern edge spin `s` points inward (`s = 1`). -/
def isNorthInward (s : Fin 2) : Prop := northSpinToBoundaryDir s = .inward
theorem isNorthInward_def : isNorthInward = fun s ↦ northSpinToBoundaryDir s = .inward := by rfl
@[simp] theorem isNorthInward_iff (s : Fin 2) : isNorthInward s ↔ s = 1 := by
  rw [isNorthInward_def]; fin_cases s <;> simp

/-- Predicate expressing that a southern edge spin `s` points inward (`s = 0`). -/
def isSouthInward (s : Fin 2) : Prop := southSpinToBoundaryDir s = .inward
theorem isSouthInward_def : isSouthInward = fun s ↦ southSpinToBoundaryDir s = .inward := by rfl
@[simp] theorem isSouthInward_iff (s : Fin 2) : isSouthInward s ↔ s = 0 := by
  rw [isSouthInward_def]; fin_cases s <;> simp

/-- Number of arrows pointing toward a vertex with West/North/East/South spins `(w, n, e, s)`. -/
def vertexInCount (w n e s : Fin 2) : ℕ :=
  (if w = 1 then 1 else 0) + (if n = 1 then 1 else 0) +
    (if e = 0 then 1 else 0) + (if s = 0 then 1 else 0)
theorem vertexInCount_def :
    vertexInCount = fun w n e s ↦ (if w = 1 then 1 else 0) + (if n = 1 then 1 else 0) +
      (if e = 0 then 1 else 0) + (if s = 0 then 1 else 0) := by rfl
@[simp] theorem vertexInCount_apply (w n e s : Fin 2) :
    vertexInCount w n e s = (if w = 1 then 1 else 0) + (if n = 1 then 1 else 0) +
      (if e = 0 then 1 else 0) + (if s = 0 then 1 else 0) := by rfl

/-- Number of arrows pointing away from a vertex with West/North/East/South spins `(w, n, e, s)`.
-/
def vertexOutCount (w n e s : Fin 2) : ℕ :=
  (if w = 0 then 1 else 0) + (if n = 0 then 1 else 0) +
    (if e = 1 then 1 else 0) + (if s = 1 then 1 else 0)
theorem vertexOutCount_def :
    vertexOutCount = fun w n e s ↦ (if w = 0 then 1 else 0) + (if n = 0 then 1 else 0) +
      (if e = 1 then 1 else 0) + (if s = 1 then 1 else 0) := by rfl
@[simp] theorem vertexOutCount_apply (w n e s : Fin 2) :
    vertexOutCount w n e s = (if w = 0 then 1 else 0) + (if n = 0 then 1 else 0) +
      (if e = 1 then 1 else 0) + (if s = 1 then 1 else 0) := by rfl

/-- Local ice-rule spin conservation at a vertex: any nonzero entry of `rMatrix2 c (u - v)`
preserves total up-spin count `(w = 0) + (n = 0) = (e = 0) + (s = 0)`. -/
theorem rMatrix2_arrow_flow_conservation (c u v : ℂ) (w n e s : Fin 2)
    (hne : rMatrix2 c (u - v) (w, n) (e, s) ≠ 0) :
    (if w = 0 then 1 else 0) + (if n = 0 then 1 else 0) =
      (if e = 0 then 1 else 0) + (if s = 0 then 1 else 0) := by
  fin_cases w <;> fin_cases n <;> fin_cases e <;> fin_cases s <;>
    simp_all [rMatrix2_def, permMatrix2_apply]

/-- Exact 2-in, 2-out arrow-flow conservation (`fig:six_vertex_arrow`) at every nonzero vertex. -/
theorem rMatrix2_two_in_two_out (c u v : ℂ) (w n e s : Fin 2)
    (hne : rMatrix2 c (u - v) (w, n) (e, s) ≠ 0) :
    vertexInCount w n e s = 2 ∧ vertexOutCount w n e s = 2 := by
  fin_cases w <;> fin_cases n <;> fin_cases e <;> fin_cases s <;>
    simp_all [rMatrix2_def, permMatrix2_apply]

/-- Every nonzero entry of `rMatrix2 c (u - v)` is one of the six allowed vertices in
`fig:six_vertex_arrow`. -/
theorem rMatrix2_nonzero_cases (c u v : ℂ) (w n e s : Fin 2)
    (hne : rMatrix2 c (u - v) (w, n) (e, s) ≠ 0) :
    (w = 0 ∧ n = 0 ∧ e = 0 ∧ s = 0) ∨ (w = 1 ∧ n = 1 ∧ e = 1 ∧ s = 1) ∨
    (w = 0 ∧ n = 1 ∧ e = 0 ∧ s = 1) ∨ (w = 1 ∧ n = 0 ∧ e = 1 ∧ s = 0) ∨
    (w = 1 ∧ n = 0 ∧ e = 0 ∧ s = 1) ∨ (w = 0 ∧ n = 1 ∧ e = 1 ∧ s = 0) := by
  fin_cases w <;> fin_cases n <;> fin_cases e <;> fin_cases s <;>
    simp_all [rMatrix2_def, permMatrix2_apply]

/-! ### Section 2: Computational boundary basis and global spin / arrow conservation -/

/-- Canonical basis vector `|1⟩` (`s = 0`) or `|2⟩` (`s = 1`) in `SpinSpace`. -/
noncomputable def spinKet (s : Fin 2) : SpinSpace := if s = 0 then ketUp else ketDown
theorem spinKet_def : spinKet = fun s : Fin 2 ↦ if s = 0 then ketUp else ketDown := by rfl
@[simp] theorem spinKet_apply (s : Fin 2) :
    spinKet s = if s = 0 then ketUp else ketDown := by rfl

theorem spinKet_eq_basisFun (s : Fin 2) : spinKet s = Pi.basisFun ℂ (Fin 2) s := by
  ext i; fin_cases s <;> fin_cases i <;> simp [Pi.basisFun_apply]

theorem spinPair_spinKet (w : SpinSpace) (s : Fin 2) : spinPair w (spinKet s) = w s := by
  fin_cases s <;> simp

theorem spinPair_spinKet_left (s : Fin 2) (e : SpinSpace) : spinPair (spinKet s) e = e s := by
  rw [spinPair_comm, spinPair_spinKet]

private lemma spinKet_eval (a b : Fin 2) : spinKet a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp

private lemma prod_spinKet_eq_ite {k : ℕ} (a b : Fin k → Fin 2) :
    (∏ i : Fin k, spinKet (a i) (b i)) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h; rw [ite_eq_left rfl]
    exact Finset.prod_eq_one fun i _ ↦ by rw [spinKet_eval, ite_eq_left rfl]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h; rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [spinKet_eval, ite_eq_right hi])

/-- Computational boundary basis ket `|σE⟩ ⊗ |σS⟩` in `LatticeTensor n m`. -/
noncomputable def boundaryBasisKet {n m : ℕ} (σE : Fin n → Fin 2) (σS : Fin m → Fin 2) :
    LatticeTensor n m :=
  PiTensorProduct.tprod ℂ (Sum.elim (fun i ↦ spinKet (σE i)) (fun j ↦ spinKet (σS j)))

theorem boundaryBasisKet_def {n m : ℕ} (σE : Fin n → Fin 2) :
    boundaryBasisKet (n := n) (m := m) σE = fun σS ↦ PiTensorProduct.tprod ℂ
      (Sum.elim (fun i ↦ spinKet (σE i)) (fun j ↦ spinKet (σS j))) := by rfl

theorem boundaryBasisKet_apply {n m : ℕ} (σE : Fin n → Fin 2) (σS : Fin m → Fin 2) :
    boundaryBasisKet σE σS = PiTensorProduct.tprod ℂ
      (Sum.elim (fun i ↦ spinKet (σE i)) (fun j ↦ spinKet (σS j))) := by rfl

theorem boundaryBasisKet_eq_latticeBasis {n m : ℕ} (σE : Fin n → Fin 2) (σS : Fin m → Fin 2) :
    boundaryBasisKet σE σS = latticeBasis n m (Sum.elim σE σS) := by
  rw [boundaryBasisKet_apply, latticeBasis_eq, Basis.piTensorProduct_apply]
  exact congrArg (PiTensorProduct.tprod ℂ)
    (funext fun k ↦ by rcases k with i | j <;> exact spinKet_eq_basisFun _)

/-- Computational boundary basis bra `⟨σW| ⊗ ⟨σN|` in `Module.Dual ℂ (LatticeTensor n m)`. -/
noncomputable def boundaryBasisBra {n m : ℕ} (σW : Fin n → Fin 2) (σN : Fin m → Fin 2) :
    Module.Dual ℂ (LatticeTensor n m) :=
  PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ
    (Sum.elim (fun i ↦ spinDual (spinKet (σW i))) (fun j ↦ spinDual (spinKet (σN j)))))

theorem boundaryBasisBra_def {n m : ℕ} (σW : Fin n → Fin 2) :
    boundaryBasisBra (n := n) (m := m) σW = fun σN ↦ PiTensorProduct.dualDistrib
      (PiTensorProduct.tprod ℂ (Sum.elim (fun i ↦ spinDual (spinKet (σW i)))
        (fun j ↦ spinDual (spinKet (σN j))))) := by rfl

/-- Evaluation of `boundaryBasisBra` on a pure tensor `⨂ₜ k, f k`. -/
@[simp] theorem boundaryBasisBra_apply {n m : ℕ} (σW : Fin n → Fin 2) (σN : Fin m → Fin 2)
    (f : Fin n ⊕ Fin m → SpinSpace) :
    boundaryBasisBra σW σN (PiTensorProduct.tprod ℂ f) =
      (∏ i : Fin n, f (Sum.inl i) (σW i)) * (∏ j : Fin m, f (Sum.inr j) (σN j)) := by
  rw [boundaryBasisBra_def, PiTensorProduct.dualDistrib_apply, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, spinDual_apply, spinPair_spinKet_left]

/-- Orthonormality of `boundaryBasisBra` and `boundaryBasisKet`. -/
@[simp] theorem boundaryBasisBra_boundaryBasisKet {n m : ℕ} (σW σE : Fin n → Fin 2)
    (σN σS : Fin m → Fin 2) :
    boundaryBasisBra σW σN (boundaryBasisKet σE σS) =
      if σW = σE ∧ σN = σS then 1 else 0 := by
  rw [boundaryBasisKet_apply, boundaryBasisBra_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, prod_spinKet_eq_ite]
  split_ifs <;> simp_all [eq_comm]

/-- Number of up spins (`0 : Fin 2`) in a finite spin assignment. -/
def spinUpCount {ι : Type*} [Fintype ι] (σ : ι → Fin 2) : ℕ :=
  (Finset.univ.filter fun i ↦ σ i = 0).card
theorem spinUpCount_def {ι : Type*} [Fintype ι] :
    (spinUpCount (ι := ι)) = fun σ ↦ (Finset.univ.filter fun i ↦ σ i = 0).card := by rfl
@[simp] theorem spinUpCount_apply {ι : Type*} [Fintype ι] (σ : ι → Fin 2) :
    spinUpCount σ = (Finset.univ.filter fun i ↦ σ i = 0).card := by rfl

/-- Number of down spins (`1 : Fin 2`) in a finite spin assignment. -/
def spinDownCount {ι : Type*} [Fintype ι] (σ : ι → Fin 2) : ℕ :=
  (Finset.univ.filter fun i ↦ σ i = 1).card
theorem spinDownCount_def {ι : Type*} [Fintype ι] :
    (spinDownCount (ι := ι)) = fun σ ↦ (Finset.univ.filter fun i ↦ σ i = 1).card := by rfl
@[simp] theorem spinDownCount_apply {ι : Type*} [Fintype ι] (σ : ι → Fin 2) :
    spinDownCount σ = (Finset.univ.filter fun i ↦ σ i = 1).card := by rfl

theorem spinUpCount_add_spinDownCount {ι : Type*} [Fintype ι] (σ : ι → Fin 2) :
    spinUpCount σ + spinDownCount σ = Fintype.card ι := by
  have hfilt : (Finset.univ.filter fun i : ι ↦ ¬ σ i = 0) =
      Finset.univ.filter fun i : ι ↦ σ i = 1 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases finTwo_cases (σ i) with h | h <;> simp [h]
  rw [spinUpCount_apply, spinDownCount_apply, ← hfilt,
    Finset.card_filter_add_card_filter_not, Finset.card_univ]

private lemma spinUpCount_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σ : ι → Fin 2) (e : κ ≃ ι) : spinUpCount (σ ∘ e) = spinUpCount σ := by
  simp only [spinUpCount_apply]
  refine Finset.card_bij (fun k _ ↦ e k) (fun k hk ↦ by simpa using hk)
    (fun _ _ _ _ hab ↦ e.injective hab) fun i hi ↦ ⟨e.symm i, by simpa using hi, by simp⟩

private lemma spinUpCount_sumElim {n m : ℕ} (σA : Fin n → Fin 2) (σB : Fin m → Fin 2) :
    spinUpCount (Sum.elim σA σB) = spinUpCount σA + spinUpCount σB := by
  rw [spinUpCount_apply, show (Finset.univ.filter fun k : Fin n ⊕ Fin m ↦ Sum.elim σA σB k = 0) =
    (Finset.univ.filter fun i : Fin n ↦ σA i = 0).disjSum
      (Finset.univ.filter fun j : Fin m ↦ σB j = 0) from by ext (i | j) <;> simp,
    Finset.card_disjSum, spinUpCount_apply, spinUpCount_apply]

/-- Total inward arrow count across the four boundaries (West, North, East, South). -/
def boundaryInwardCount {n m : ℕ} (σW σE : Fin n → Fin 2) (σN σS : Fin m → Fin 2) : ℕ :=
  spinDownCount σW + spinDownCount σN + spinUpCount σE + spinUpCount σS
theorem boundaryInwardCount_def {n m : ℕ} (σW σE : Fin n → Fin 2) (σN : Fin m → Fin 2) :
    boundaryInwardCount σW σE σN = fun σS ↦
      spinDownCount σW + spinDownCount σN + spinUpCount σE + spinUpCount σS := by rfl
@[simp] theorem boundaryInwardCount_apply {n m : ℕ} (σW σE : Fin n → Fin 2)
    (σN σS : Fin m → Fin 2) :
    boundaryInwardCount σW σE σN σS =
      spinDownCount σW + spinDownCount σN + spinUpCount σE + spinUpCount σS := by rfl

/-- Total outward arrow count across the four boundaries (West, North, East, South). -/
def boundaryOutwardCount {n m : ℕ} (σW σE : Fin n → Fin 2) (σN σS : Fin m → Fin 2) : ℕ :=
  spinUpCount σW + spinUpCount σN + spinDownCount σE + spinDownCount σS
theorem boundaryOutwardCount_def {n m : ℕ} (σW σE : Fin n → Fin 2) (σN : Fin m → Fin 2) :
    boundaryOutwardCount σW σE σN = fun σS ↦
      spinUpCount σW + spinUpCount σN + spinDownCount σE + spinDownCount σS := by rfl
@[simp] theorem boundaryOutwardCount_apply {n m : ℕ} (σW σE : Fin n → Fin 2)
    (σN σS : Fin m → Fin 2) :
    boundaryOutwardCount σW σE σN σS =
      spinUpCount σW + spinUpCount σN + spinDownCount σE + spinDownCount σS := by rfl

private noncomputable def spinWeightSubmodule (n m r : ℕ) : Submodule ℂ (LatticeTensor n m) :=
  Submodule.span ℂ
    {x | ∃ (σE : Fin n → Fin 2) (σS : Fin m → Fin 2),
      spinUpCount σE + spinUpCount σS = r ∧ x = boundaryBasisKet σE σS}

private lemma slotPermOp_mem_spinWeightSubmodule {n m r : ℕ} (p q : Fin n ⊕ Fin m)
    {x : LatticeTensor n m} (hx : x ∈ spinWeightSubmodule n m r) :
    slotPermOp p q x ∈ spinWeightSubmodule n m r := by
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨σE, σS, hcnt, rfl⟩ := hy
    let τ := Sum.elim σE σS; let τ' := τ ∘ Equiv.swap p q
    have hact : slotPermOp p q (boundaryBasisKet σE σS) =
        boundaryBasisKet (τ' ∘ Sum.inl) (τ' ∘ Sum.inr) := by
      rw [boundaryBasisKet_apply, boundaryBasisKet_apply, slotPermOp_tprod]
      refine congrArg (PiTensorProduct.tprod ℂ) (funext fun k ↦ ?_)
      rcases k with i | j
      · cases h : Equiv.swap p q (Sum.inl i) <;> simp [τ', τ, h]
      · cases h : Equiv.swap p q (Sum.inr j) <;> simp [τ', τ, h]
    rw [hact]
    refine Submodule.subset_span ⟨τ' ∘ Sum.inl, τ' ∘ Sum.inr, ?_, rfl⟩
    rw [← spinUpCount_sumElim, show Sum.elim (τ' ∘ Sum.inl) (τ' ∘ Sum.inr) = τ' from by
      funext k; rcases k with i | j <;> rfl, spinUpCount_comp_equiv, spinUpCount_sumElim, hcnt]
  | zero => simp
  | add _ _ _ _ ha hb => simpa only [map_add] using add_mem ha hb
  | smul a _ _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx

private lemma vertexROp_mem_spinWeightSubmodule {n m r : ℕ} (c : ℂ) (i : Fin n) (j : Fin m)
    (z : ℂ) {x : LatticeTensor n m} (hx : x ∈ spinWeightSubmodule n m r) :
    vertexROp c i j z x ∈ spinWeightSubmodule n m r := by
  rw [vertexROp_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  exact add_mem (Submodule.smul_mem _ _ hx)
    (slotPermOp_mem_spinWeightSubmodule (Sum.inl i) (Sum.inr j) hx)

private lemma bulkTransferOp_mem_spinWeightSubmodule (c : ℂ) {n m r : ℕ} (u : Fin n → ℂ)
    (v : Fin m → ℂ) {x : LatticeTensor n m} (hx : x ∈ spinWeightSubmodule n m r) :
    bulkTransferOp c u v x ∈ spinWeightSubmodule n m r := by
  rw [bulkTransferOp_def]
  exact list_foldr_comp_mem _ _ (fun i _ hy ↦
    list_foldr_comp_mem _ _ (fun j _ hw ↦
      vertexROp_mem_spinWeightSubmodule c i j (u i - v j) hw) _ hy) _ hx

private lemma boundaryBasisBra_eq_zero_of_mem_spinWeightSubmodule {n m r : ℕ}
    (σW : Fin n → Fin 2) (σN : Fin m → Fin 2) (hne : spinUpCount σW + spinUpCount σN ≠ r)
    {x : LatticeTensor n m} (hx : x ∈ spinWeightSubmodule n m r) :
    boundaryBasisBra σW σN x = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨σE, σS, hcnt, rfl⟩ := hy
    rw [boundaryBasisBra_boundaryBasisKet]
    split_ifs with h
    · exact absurd (by rw [h.1, h.2, hcnt]) hne
    · rfl
  | zero => simp
  | add _ _ _ _ ha hb => simp [map_add, ha, hb]
  | smul a _ _ hx => simp [map_smul, hx]

/-- Global spin conservation of `bulkTransferOp c u v`: any nonzero transition amplitude between
computational boundary states preserves total up-spin count (`#{e = 0} + #{s = 0} = #{w = 0} +
#{n = 0}`). -/
theorem bulkTransferOp_spin_conservation (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (σW σE : Fin n → Fin 2) (σN σS : Fin m → Fin 2)
    (hne : boundaryBasisBra σW σN (bulkTransferOp c u v (boundaryBasisKet σE σS)) ≠ 0) :
    spinUpCount σE + spinUpCount σS = spinUpCount σW + spinUpCount σN := by
  by_contra hne_cnt
  exact hne (boundaryBasisBra_eq_zero_of_mem_spinWeightSubmodule σW σN (Ne.symm hne_cnt)
    (bulkTransferOp_mem_spinWeightSubmodule c u v (Submodule.subset_span ⟨σE, σS, rfl, rfl⟩)))

/-- Global arrow-flow conservation of `bulkTransferOp c u v`: any nonzero transition amplitude on an
`n × m` lattice has exactly `n + m` inward and `n + m` outward boundary arrows. -/
theorem bulkTransferOp_arrow_flow_conservation (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (σW σE : Fin n → Fin 2) (σN σS : Fin m → Fin 2)
    (hne : boundaryBasisBra σW σN (bulkTransferOp c u v (boundaryBasisKet σE σS)) ≠ 0) :
    boundaryInwardCount σW σE σN σS = n + m ∧ boundaryOutwardCount σW σE σN σS = n + m := by
  have hcons := bulkTransferOp_spin_conservation c u v σW σE σN σS hne
  have hW := spinUpCount_add_spinDownCount σW; have hN := spinUpCount_add_spinDownCount σN
  have hE := spinUpCount_add_spinDownCount σE; have hS := spinUpCount_add_spinDownCount σS
  simp only [Fintype.card_fin] at hW hN hE hS
  simp only [boundaryInwardCount_apply, boundaryOutwardCount_apply]; omega

/-! ### Section 3: Definition `\label{defpDWBC}` and boundary-sum partition function -/

/-- Number of inward-pointing arrows (down spins, `1 : Fin 2`) on the northern boundary. -/
def northInwardCount {m : ℕ} (σN : Fin m → Fin 2) : ℕ :=
  (Finset.univ.filter fun j ↦ σN j = 1).card
theorem northInwardCount_def {m : ℕ} :
    (northInwardCount (m := m)) = fun σN ↦ (Finset.univ.filter fun j ↦ σN j = 1).card := by rfl
@[simp] theorem northInwardCount_apply {m : ℕ} (σN : Fin m → Fin 2) :
    northInwardCount σN = (Finset.univ.filter fun j ↦ σN j = 1).card := by rfl
theorem northInwardCount_eq_spinDownCount {m : ℕ} (σN : Fin m → Fin 2) :
    northInwardCount σN = spinDownCount σN := by rfl
theorem northInwardCount_eq_card_isNorthInward {m : ℕ} (σN : Fin m → Fin 2) :
    northInwardCount σN = @Finset.card (Fin m)
      (@Finset.filter (Fin m) (fun j ↦ isNorthInward (σN j))
        (Classical.decPred _) Finset.univ) := by
  rw [northInwardCount_apply]; congr 1; ext j; simp
theorem northInwardCount_le {m : ℕ} (σN : Fin m → Fin 2) : northInwardCount σN ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)

/-- Number of inward-pointing arrows (up spins, `0 : Fin 2`) on the southern boundary. -/
def southInwardCount {m : ℕ} (σS : Fin m → Fin 2) : ℕ :=
  (Finset.univ.filter fun j ↦ σS j = 0).card
theorem southInwardCount_def {m : ℕ} :
    (southInwardCount (m := m)) = fun σS ↦ (Finset.univ.filter fun j ↦ σS j = 0).card := by rfl
@[simp] theorem southInwardCount_apply {m : ℕ} (σS : Fin m → Fin 2) :
    southInwardCount σS = (Finset.univ.filter fun j ↦ σS j = 0).card := by rfl
theorem southInwardCount_eq_spinUpCount {m : ℕ} (σS : Fin m → Fin 2) :
    southInwardCount σS = spinUpCount σS := by rfl
theorem southInwardCount_eq_card_isSouthInward {m : ℕ} (σS : Fin m → Fin 2) :
    southInwardCount σS = @Finset.card (Fin m)
      (@Finset.filter (Fin m) (fun j ↦ isSouthInward (σS j))
        (Classical.decPred _) Finset.univ) := by
  rw [southInwardCount_apply]; congr 1; ext j; simp
theorem southInwardCount_le {m : ℕ} (σS : Fin m → Fin 2) : southInwardCount σS ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)

/-- Partition function `Z_{nm}(ū | v̄ | k)` with West/East inward arrows,
`k` northern inward arrows, and `m - n - k` southern inward arrows. -/
noncomputable def pdwbcPartitionFn (c : ℂ) {n m : ℕ} (k : ℕ) (u : Fin n → ℂ)
    (v : Fin m → ℂ) : ℂ :=
  ∑ p ∈ (Finset.univ : Finset ((Fin m → Fin 2) × (Fin m → Fin 2))).filter
      (fun p ↦ northInwardCount p.1 = k ∧ southInwardCount p.2 + n + k = m),
    boundaryBasisBra (fun _ ↦ 1) p.1 (bulkTransferOp c u v (boundaryBasisKet (fun _ ↦ 0) p.2))

theorem pdwbcPartitionFn_def (c : ℂ) {n m : ℕ} (k : ℕ) (u : Fin n → ℂ) :
    pdwbcPartitionFn c k u = fun v ↦
      ∑ p ∈ (Finset.univ : Finset ((Fin m → Fin 2) × (Fin m → Fin 2))).filter
          (fun p ↦ northInwardCount p.1 = k ∧ southInwardCount p.2 + n + k = m),
        boundaryBasisBra (fun _ ↦ 1) p.1
          (bulkTransferOp c u v (boundaryBasisKet (fun _ ↦ 0) p.2)) := by rfl

theorem pdwbcPartitionFn_apply (c : ℂ) {n m : ℕ} (k : ℕ) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    pdwbcPartitionFn c k u v =
      ∑ p ∈ (Finset.univ : Finset ((Fin m → Fin 2) × (Fin m → Fin 2))).filter
          (fun p ↦ northInwardCount p.1 = k ∧ southInwardCount p.2 + n + k = m),
        boundaryBasisBra (fun _ ↦ 1) p.1
          (bulkTransferOp c u v (boundaryBasisKet (fun _ ↦ 0) p.2)) := by rfl

theorem pdwbcPartitionFn_eq_zero_of_not_le (c : ℂ) {n m k : ℕ} (h : ¬ (n ≤ m ∧ k ≤ m - n))
    (u : Fin n → ℂ) (v : Fin m → ℂ) : pdwbcPartitionFn c k u v = 0 := by
  rw [pdwbcPartitionFn_apply]
  exact Finset.sum_eq_zero fun p hp ↦ by
    have := (Finset.mem_filter.mp hp).2; exfalso; apply h; omega

theorem pdwbcPartitionFn_eq_sum_sub (c : ℂ) {n m k : ℕ} (hnm : n ≤ m) (hk : k ≤ m - n)
    (u : Fin n → ℂ) (v : Fin m → ℂ) :
    pdwbcPartitionFn c k u v =
      ∑ σN ∈ (Finset.univ : Finset (Fin m → Fin 2)).filter (fun σ ↦ northInwardCount σ = k),
        ∑ σS ∈ (Finset.univ : Finset (Fin m → Fin 2)).filter
            (fun σ ↦ southInwardCount σ = m - n - k),
          boundaryBasisBra (fun _ ↦ 1) σN
            (bulkTransferOp c u v (boundaryBasisKet (fun _ ↦ 0) σS)) := by
  rw [pdwbcPartitionFn_apply, show
    (Finset.univ : Finset ((Fin m → Fin 2) × (Fin m → Fin 2))).filter
      (fun p ↦ northInwardCount p.1 = k ∧ southInwardCount p.2 + n + k = m) =
      ((Finset.univ : Finset (Fin m → Fin 2)).filter (fun σ ↦ northInwardCount σ = k)) ×ˢ
        ((Finset.univ : Finset (Fin m → Fin 2)).filter
          (fun σ ↦ southInwardCount σ = m - n - k)) from by
    ext ⟨σN, σS⟩; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_product, true_and]
    omega, Finset.sum_product]

private lemma sum_filter_card_eq_powersetCard {m r : ℕ} (b c0 : Fin 2) (hbc : b ≠ c0)
    (F : (Fin m → Fin 2) → ℂ) :
    (∑ σ ∈ (Finset.univ : Finset (Fin m → Fin 2)).filter
        (fun σ ↦ (Finset.univ.filter fun j ↦ σ j = b).card = r), F σ) =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        F (fun j ↦ if j ∈ s then b else c0) := by
  have hcov : ∀ x : Fin 2, x = b ∨ x = c0 := fun x ↦ by
    fin_cases x <;> fin_cases b <;> fin_cases c0 <;> simp_all
  refine Finset.sum_bij (fun σ _ ↦ Finset.univ.filter fun j ↦ σ j = b) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hσ).2⟩
  · intro σ₁ _ σ₂ _ h; funext j
    have hj : (σ₁ j = b) ↔ (σ₂ j = b) := by simpa [Finset.ext_iff] using congr_arg (j ∈ ·) h
    rcases hcov (σ₁ j) with h1 | h1 <;> rcases hcov (σ₂ j) with h2 | h2
    · rw [h1, h2]
    · exact absurd (hj.mp h1) (by rw [h2]; exact hbc.symm)
    · exact absurd (hj.mpr h2) (by rw [h1]; exact hbc.symm)
    · rw [h1, h2]
  · intro s hs
    refine ⟨fun j ↦ if j ∈ s then b else c0, ?_, by
      ext j; by_cases hj : j ∈ s <;> [simp [hj]; simp [hj, hbc.symm]]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (Finset.univ.filter fun j ↦ (if j ∈ s then b else c0) = b) = s from by
      ext j; by_cases hj : j ∈ s <;> [simp [hj]; simp [hj, hbc.symm]]]
    exact (Finset.mem_powersetCard.mp hs).2
  · intro σ _; congr 1; funext j
    rcases hcov (σ j) with hj | hj <;> [simp [hj]; simp [hj, hbc.symm]]

/-- Equivalent `Finset.powersetCard` subset-sum expression for `pdwbcPartitionFn`. -/
theorem pdwbcPartitionFn_eq_sum_powersetCard (c : ℂ) {n m k : ℕ} (hnm : n ≤ m) (hk : k ≤ m - n)
    (u : Fin n → ℂ) (v : Fin m → ℂ) :
    pdwbcPartitionFn c k u v =
      ∑ sN ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        ∑ sS ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - n - k),
          boundaryBasisBra (fun _ ↦ 1) (fun j ↦ if j ∈ sN then 1 else 0)
            (bulkTransferOp c u v
              (boundaryBasisKet (fun _ ↦ 0) (fun j ↦ if j ∈ sS then 0 else 1))) := by
  rw [pdwbcPartitionFn_eq_sum_sub c hnm hk]
  simp_rw [northInwardCount_apply, southInwardCount_apply]
  rw [sum_filter_card_eq_powersetCard 1 0 (by decide)]
  exact Finset.sum_congr rfl fun _ _ ↦ sum_filter_card_eq_powersetCard 0 1 (by decide) _

/-! ### Section 4: Multilinear state-sum expansion and Proposition `\label{ZpDWBC}` -/

/-- Traces of `B = |1⟩⟨2|` and `Ĉ = |s⟩⟨n|` (`n = ![n₁, n₂]`, `s = ![s₁, s₂]`). -/
theorem pdwbcTwist_traces (s₁ s₂ n₁ n₂ : ℂ) :
    (rankOneTwist ketUp ketDown).trace = 0 ∧
    (rankOneTwist ![s₁, s₂] ![n₁, n₂]).trace = n₁ * s₁ + n₂ * s₂ ∧
    (rankOneTwist ketUp ketDown * rankOneTwist ![s₁, s₂] ![n₁, n₂]).trace = n₁ * s₂ := by
  refine ⟨by rw [trace_rankOneTwist, spinPair_ketDown_ketUp], ?_, ?_⟩ <;>
    simp [trace_rankOneTwist, trace_rankOneTwist_mul, spinPair_apply]

/-- Whenever `n₁ * s₂ ≠ 0`, `tr(B Ĉ) ≠ 0` and `twistBeta B Chat = 1`. -/
theorem twistBeta_pdwbcTwist {s₁ s₂ n₁ n₂ : ℂ} (hns : n₁ * s₂ ≠ 0) :
    (rankOneTwist ketUp ketDown * rankOneTwist ![s₁, s₂] ![n₁, n₂]).trace ≠ 0 ∧
    twistBeta (rankOneTwist ketUp ketDown) (rankOneTwist ![s₁, s₂] ![n₁, n₂]) = 1 := by
  obtain ⟨hB, _, hBC⟩ := pdwbcTwist_traces s₁ s₂ n₁ n₂
  exact ⟨by rw [hBC]; exact hns, by rw [twistBeta_def, hB, zero_mul, zero_div, sub_zero]⟩

private lemma piFunEquiv_boundaryBasisKet {n m : ℕ} (σE : Fin n → Fin 2) (σS : Fin m → Fin 2)
    (τ : Fin n ⊕ Fin m → Fin 2) :
    PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin n ⊕ Fin m ↦ Fin 2)
        (boundaryBasisKet σE σS) τ =
      if σE = τ ∘ Sum.inl ∧ σS = τ ∘ Sum.inr then 1 else 0 := by
  rw [boundaryBasisKet_apply, PiTensorProduct.piFunEquiv_tprod_apply, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  change (∏ i : Fin n, spinKet (σE i) ((τ ∘ Sum.inl) i)) *
      (∏ j : Fin m, spinKet (σS j) ((τ ∘ Sum.inr) j)) = _
  rw [prod_spinKet_eq_ite, prod_spinKet_eq_ite]
  split_ifs <;> simp_all

private lemma boundaryBasisBra_eq_piFunEquiv {n m : ℕ} (σW : Fin n → Fin 2)
    (σN : Fin m → Fin 2) (y : LatticeTensor n m) :
    boundaryBasisBra σW σN y =
      PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin n ⊕ Fin m ↦ Fin 2) y (Sum.elim σW σN) := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, smul_eq_mul, boundaryBasisBra_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      PiTensorProduct.piFunEquiv_tprod_apply, Fintype.prod_sum_type]; simp
  | add x y hx hy => simp [map_add, hx, hy]

private lemma latticeTensor_eq_sum_boundaryBasisKet {n m : ℕ} (y : LatticeTensor n m) :
    y = ∑ σW : Fin n → Fin 2, ∑ σN : Fin m → Fin 2,
      boundaryBasisBra σW σN y • boundaryBasisKet σW σN := by
  apply (PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin n ⊕ Fin m ↦ Fin 2)).injective
  funext τ
  simp only [map_sum, map_smul, Pi.smul_apply, smul_eq_mul, piFunEquiv_boundaryBasisKet,
    Finset.sum_apply, mul_ite, mul_one, mul_zero]
  have h1 : ∀ σW : Fin n → Fin 2,
      (∑ σN : Fin m → Fin 2, if σW = τ ∘ Sum.inl ∧ σN = τ ∘ Sum.inr then
        boundaryBasisBra σW σN y else 0) =
      if σW = τ ∘ Sum.inl then boundaryBasisBra σW (τ ∘ Sum.inr) y else 0 := fun σW ↦ by
    by_cases h : σW = τ ∘ Sum.inl
    · subst h; simp
    · simp [h]
  simp_rw [h1]
  rw [Finset.sum_ite_eq' Finset.univ (τ ∘ Sum.inl) fun σW ↦ boundaryBasisBra σW (τ ∘ Sum.inr) y]
  simp only [Finset.mem_univ, ↓reduceIte, boundaryBasisBra_eq_piFunEquiv]
  exact congrArg (PiTensorProduct.piFunEquiv (R := ℂ) (fun _ : Fin n ⊕ Fin m ↦ Fin 2) y)
    (funext fun k ↦ by rcases k with i | j <;> rfl)

private lemma boundaryKet_eq_sum {n m : ℕ} (e s : SpinSpace) :
    boundaryKet (n := n) (m := m) e s =
      ∑ σE : Fin n → Fin 2, ∑ σS : Fin m → Fin 2,
        ((∏ i : Fin n, e (σE i)) * (∏ j : Fin m, s (σS j))) • boundaryBasisKet σE σS := by
  conv_lhs => rw [latticeTensor_eq_sum_boundaryBasisKet (boundaryKet e s)]
  simp only [boundaryKet_def, boundaryBasisBra_apply, Sum.elim_inl, Sum.elim_inr]

private lemma boundaryBra_eq_sum {n m : ℕ} (w nVec : SpinSpace) (y : LatticeTensor n m) :
    boundaryBra w nVec y =
      ∑ σW : Fin n → Fin 2, ∑ σN : Fin m → Fin 2,
        ((∏ i : Fin n, w (σW i)) * (∏ j : Fin m, nVec (σN j))) * boundaryBasisBra σW σN y := by
  conv_lhs => rw [latticeTensor_eq_sum_boundaryBasisKet y]
  simp only [map_sum, map_smul, smul_eq_mul, boundaryBasisKet_apply, boundaryBra_tprod,
    Sum.elim_inl, Sum.elim_inr, spinPair_spinKet]
  exact Finset.sum_congr rfl fun σW _ ↦ Finset.sum_congr rfl fun σN _ ↦ by ring

/-- State-sum expansion of `partitionFn` for general rank-one twists `B = |e⟩⟨w|`, `Ĉ = |s⟩⟨n|`.
-/
theorem partitionFn_rankOneTwist_eq_spin_sum (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (e w s nVec : SpinSpace) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) =
      ∑ σW : Fin n → Fin 2, ∑ σN : Fin m → Fin 2, ∑ σE : Fin n → Fin 2, ∑ σS : Fin m → Fin 2,
        (∏ i : Fin n, w (σW i)) * (∏ j : Fin m, nVec (σN j)) *
          (∏ i : Fin n, e (σE i)) * (∏ j : Fin m, s (σS j)) *
          boundaryBasisBra σW σN (bulkTransferOp c u v (boundaryBasisKet σE σS)) := by
  rw [partitionFn_rankOneTwist, boundaryKet_eq_sum e s]
  simp_rw [map_sum, map_smul, smul_eq_mul, boundaryBra_eq_sum w nVec, Finset.mul_sum]
  have hswap1 : ∀ σE : Fin n → Fin 2,
      (∑ σS : Fin m → Fin 2, ∑ σW : Fin n → Fin 2, ∑ σN : Fin m → Fin 2,
        (∏ i : Fin n, e (σE i)) * (∏ j : Fin m, s (σS j)) *
          ((∏ i : Fin n, w (σW i)) * (∏ j : Fin m, nVec (σN j)) *
            boundaryBasisBra σW σN (bulkTransferOp c u v (boundaryBasisKet σE σS)))) =
      ∑ σW : Fin n → Fin 2, ∑ σN : Fin m → Fin 2, ∑ σS : Fin m → Fin 2,
        (∏ i : Fin n, w (σW i)) * (∏ j : Fin m, nVec (σN j)) *
          (∏ i : Fin n, e (σE i)) * (∏ j : Fin m, s (σS j)) *
          boundaryBasisBra σW σN (bulkTransferOp c u v (boundaryBasisKet σE σS)) := fun σE ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σW _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σN _ ↦ Finset.sum_congr rfl fun σS _ ↦ by ring
  simp_rw [hswap1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σW _ ↦ Finset.sum_comm

private lemma prod_basisVec_eq_ite {n : ℕ} (b : Fin 2) (v : SpinSpace) (hvb : v b = 1)
    (hvne : ∀ x : Fin 2, x ≠ b → v x = 0) (σ : Fin n → Fin 2) :
    (∏ i : Fin n, v (σ i)) = if σ = fun _ ↦ b then 1 else 0 := by
  by_cases h : σ = fun _ ↦ b
  · subst h; simp [hvb]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hvne (σ i) hi)

private lemma prod_finTwo_vec {m : ℕ} (a b : ℂ) (σ : Fin m → Fin 2) :
    (∏ j : Fin m, ![a, b] (σ j)) = a ^ spinUpCount σ * b ^ spinDownCount σ := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m ↦ σ j = 0)]
  rw [show (Finset.univ.filter fun j : Fin m ↦ ¬σ j = 0) =
      Finset.univ.filter fun j : Fin m ↦ σ j = 1 from by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases finTwo_cases (σ j) with hj | hj <;> simp [hj], spinUpCount_apply, spinDownCount_apply]
  congr 1 <;> rw [← Finset.prod_const] <;>
    exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]

/-- Multilinear state-sum expansion (lines 1506–1524) for `B = |1⟩⟨2|` and `Ĉ = |s⟩⟨n|`. -/
theorem partitionFn_pdwbc_twist_expansion (c : ℂ) {n m : ℕ} (hnm : n ≤ m)
    (u : Fin n → ℂ) (v : Fin m → ℂ) (s₁ s₂ n₁ n₂ : ℂ) :
    partitionFn c u v (rankOneTwist ketUp ketDown) (rankOneTwist ![s₁, s₂] ![n₁, n₂]) =
      ∑ k ∈ Finset.range (m - n + 1),
        n₁ ^ (m - k) * n₂ ^ k * s₁ ^ (m - n - k) * s₂ ^ (n + k) * pdwbcPartitionFn c k u v := by
  rw [partitionFn_rankOneTwist_eq_spin_sum, Finset.sum_eq_single (fun _ ↦ 1) (fun σW _ hne ↦ by
      simp [prod_basisVec_eq_ite 1 ketDown ketDown_one
        (fun x hx ↦ by fin_cases x <;> simp_all) σW, hne])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hcollapse : (∑ σN : Fin m → Fin 2, ∑ σE : Fin n → Fin 2, ∑ σS : Fin m → Fin 2,
      (∏ _ : Fin n, ketDown 1) * (∏ j : Fin m, ![n₁, n₂] (σN j)) *
        (∏ i : Fin n, ketUp (σE i)) * (∏ j : Fin m, ![s₁, s₂] (σS j)) *
        boundaryBasisBra (fun _ ↦ 1) σN (bulkTransferOp c u v (boundaryBasisKet σE σS))) =
      ∑ σN : Fin m → Fin 2, ∑ σS : Fin m → Fin 2,
        (∏ j : Fin m, ![n₁, n₂] (σN j)) * (∏ j : Fin m, ![s₁, s₂] (σS j)) *
          boundaryBasisBra (fun _ ↦ 1) σN
            (bulkTransferOp c u v (boundaryBasisKet (fun _ ↦ 0) σS)) := by
    refine Finset.sum_congr rfl fun σN _ ↦ ?_
    rw [Finset.sum_eq_single (fun _ ↦ 0) (fun σE _ hne ↦ by
        simp [prod_basisVec_eq_ite 0 ketUp ketUp_zero
          (fun x hx ↦ by fin_cases x <;> simp_all) σE, hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [ketDown_one, Finset.prod_const_one, one_mul, mul_one, ketUp_zero]
  rw [hcollapse, ← Fintype.sum_prod_type']
  let S : Finset ((Fin m → Fin 2) × (Fin m → Fin 2)) := Finset.univ.filter fun p ↦
    northInwardCount p.1 ≤ m - n ∧ southInwardCount p.2 + n + northInwardCount p.1 = m
  have hzero : ∀ p ∈ (Finset.univ : Finset ((Fin m → Fin 2) × (Fin m → Fin 2))), p ∉ S →
      (∏ j : Fin m, ![n₁, n₂] (p.1 j)) * (∏ j : Fin m, ![s₁, s₂] (p.2 j)) *
        boundaryBasisBra (fun _ ↦ 1) p.1
          (bulkTransferOp c u v (boundaryBasisKet (fun _ ↦ 0) p.2)) = 0 := by
    intro p _ hpS
    by_cases hme : boundaryBasisBra (fun _ ↦ 1) p.1
        (bulkTransferOp c u v (boundaryBasisKet (fun _ ↦ 0) p.2)) = 0
    · rw [hme, mul_zero]
    · exfalso; apply hpS
      have hcons := bulkTransferOp_spin_conservation c u v (fun _ ↦ 1) (fun _ ↦ 0) p.1 p.2 hme
      have hW0 : spinUpCount (fun _ : Fin n ↦ (1 : Fin 2)) = 0 := by simp [spinUpCount_apply]
      have hE0 : spinUpCount (fun _ : Fin n ↦ (0 : Fin 2)) = n := by simp [spinUpCount_apply]
      have hN := spinUpCount_add_spinDownCount p.1; simp only [Fintype.card_fin] at hN
      rw [hW0, hE0, zero_add] at hcons
      simp only [S, Finset.mem_filter, Finset.mem_univ, northInwardCount_eq_spinDownCount,
        southInwardCount_eq_spinUpCount, true_and]; omega
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  have hrhs : (∑ k ∈ Finset.range (m - n + 1),
      n₁ ^ (m - k) * n₂ ^ k * s₁ ^ (m - n - k) * s₂ ^ (n + k) * pdwbcPartitionFn c k u v) =
      ∑ k ∈ Finset.range (m - n + 1), ∑ p ∈ S with northInwardCount p.1 = k,
        (∏ j : Fin m, ![n₁, n₂] (p.1 j)) * (∏ j : Fin m, ![s₁, s₂] (p.2 j)) *
          boundaryBasisBra (fun _ ↦ 1) p.1
            (bulkTransferOp c u v (boundaryBasisKet (fun _ ↦ 0) p.2)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pdwbcPartitionFn_apply, Finset.mul_sum, show S.filter (fun p ↦ northInwardCount p.1 = k) =
        Finset.univ.filter (fun p ↦ northInwardCount p.1 = k ∧ southInwardCount p.2 + n + k = m)
      from by ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hk_p, hs_p⟩ := (Finset.mem_filter.mp hp).2
    have hN := spinUpCount_add_spinDownCount p.1; have hS := spinUpCount_add_spinDownCount p.2
    simp only [Fintype.card_fin] at hN hS
    rw [northInwardCount_eq_spinDownCount] at hk_p; rw [southInwardCount_eq_spinUpCount] at hs_p
    rw [prod_finTwo_vec, prod_finTwo_vec, show spinUpCount p.1 = m - k by omega, hk_p,
      show spinUpCount p.2 = m - n - k by omega, show spinDownCount p.2 = n + k by omega]; ring
  rw [hrhs]; symm
  exact Finset.sum_fiberwise_of_maps_to (fun _ hp ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2.1)) _

private lemma rankOnePrefactor_pdwbc {n m : ℕ} (hnm : n ≤ m) (s₁ s₂ n₁ n₂ : ℂ) :
    rankOnePrefactor n m (rankOneTwist ketUp ketDown) (rankOneTwist ![s₁, s₂] ![n₁, n₂]) =
      (n₁ * s₂) ^ n * (n₁ * s₁ + n₂ * s₂) ^ (m - n) := by
  obtain ⟨_, htrC, htrBC⟩ := pdwbcTwist_traces s₁ s₂ n₁ n₂
  rw [rankOnePrefactor_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hnm h), Nat.min_eq_left hnm,
    htrBC, htrC]

/-- Proposition `\label{ZpDWBC}` (`pdwbcPartitionFn_eq_choose_mul_mixedIzerginFactor`): for
`n ≤ m` and `k ≤ m - n`, `Z_{nm}(ū | v̄ | k) = \binom{m - n}{k} * mixedIzerginFactor c 1 u v`. -/
theorem pdwbcPartitionFn_eq_choose_mul_mixedIzerginFactor {c : ℂ} (hc : c ≠ 0)
    {n m k : ℕ} (hnm : n ≤ m) (hk : k ≤ m - n) {u : Fin n → ℂ} {v : Fin m → ℂ}
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0) :
    pdwbcPartitionFn c k u v = ((m - n).choose k : ℂ) * mixedIzerginFactor c 1 u v := by
  let P : Polynomial ℂ :=
    ∑ r ∈ Finset.range (m - n + 1), Polynomial.C (pdwbcPartitionFn c r u v) * Polynomial.X ^ r
  let Q : Polynomial ℂ := ∑ r ∈ Finset.range (m - n + 1),
    Polynomial.C (((m - n).choose r : ℂ) * mixedIzerginFactor c 1 u v) * Polynomial.X ^ r
  have heval : ∀ z : ℂ, P.eval z = Q.eval z := fun z ↦ by
    have hP : P.eval z =
        partitionFn c u v (rankOneTwist ketUp ketDown) (rankOneTwist ![1, 1] ![1, z]) := by
      rw [partitionFn_pdwbc_twist_expansion c hnm u v 1 1 1 z]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul, mul_one]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    have h11 : (1 : ℂ) * 1 ≠ 0 := by norm_num
    have hZ := partitionFn_rankOneTwist_eq_newformulaZ hc ketUp ketDown ![1, 1] ![1, z]
      (twistBeta_pdwbcTwist h11).1 hu hv huv huvc
    rw [rankOnePrefactor_pdwbc hnm, (twistBeta_pdwbcTwist h11).2] at hZ
    have hbin : (1 + z * 1) ^ (m - n) =
        ∑ r ∈ Finset.range (m - n + 1), ((m - n).choose r : ℂ) * z ^ r := by
      rw [show (1 + z * 1 : ℂ) = z + 1 by ring, add_pow]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
    have hQ : Q.eval z =
        partitionFn c u v (rankOneTwist ketUp ketDown) (rankOneTwist ![1, 1] ![1, z]) := by
      rw [hZ, one_mul, one_pow, one_mul, hbin, Finset.sum_mul]
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    exact hP.trans hQ.symm
  have hPQ : P = Q := by
    by_contra hne
    exact sub_ne_zero.mpr hne (Polynomial.eq_zero_of_infinite_isRoot (P - Q)
      (Set.infinite_univ.mono fun z _ ↦ by simp [Polynomial.IsRoot, heval z]))
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) hPQ
  have hk_mem : k ∈ Finset.range (m - n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  simp only [P, Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
  simpa [hk_mem] using hcoeff

/-- Coefficient proportionality `Z_{nm}(ū | v̄ | k) = \binom{m - n}{k} Z_{nm}(ū | v̄ | 0)`. -/
theorem pdwbcPartitionFn_eq_choose_mul_zero {c : ℂ} (hc : c ≠ 0) {n m k : ℕ}
    (hnm : n ≤ m) (hk : k ≤ m - n) {u : Fin n → ℂ} {v : Fin m → ℂ}
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0) :
    pdwbcPartitionFn c k u v = ((m - n).choose k : ℂ) * pdwbcPartitionFn c 0 u v := by
  rw [pdwbcPartitionFn_eq_choose_mul_mixedIzerginFactor hc hnm hk hu hv huv huvc,
    pdwbcPartitionFn_eq_choose_mul_mixedIzerginFactor hc hnm (Nat.zero_le _) hu hv huv huvc,
    Nat.choose_zero_right, Nat.cast_one, one_mul]

/-- Remark (line 1486): `Z_{nm}(ū | v̄ | m - n) = Z_{nm}(ū | v̄ | 0)`. -/
theorem pdwbcPartitionFn_sub_self_eq_zero {c : ℂ} (hc : c ≠ 0) {n m : ℕ} (hnm : n ≤ m)
    {u : Fin n → ℂ} {v : Fin m → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0) :
    pdwbcPartitionFn c (m - n) u v = pdwbcPartitionFn c 0 u v := by
  rw [pdwbcPartitionFn_eq_choose_mul_zero hc hnm (le_refl _) hu hv huv huvc,
    Nat.choose_self, Nat.cast_one, one_mul]

private noncomputable def spinFlipMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private lemma spinFlipMat_mul_self : spinFlipMat * spinFlipMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinFlipMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma spinFlipMat_conj_rankOneTwist (e w : SpinSpace) :
    spinFlipMat * rankOneTwist e w * spinFlipMat = rankOneTwist ![e 1, e 0] ![w 1, w 0] := by
  ext i j; rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_two, Matrix.mul_apply, spinFlipMat, Matrix.of_apply, rankOneTwist_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma fullTwistOp_comp_fullTwistOp {n m : ℕ} (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    fullTwistOp (n := n) (m := m) A₁ B₁ ∘ₗ fullTwistOp A₂ B₂ =
      fullTwistOp (A₁ * A₂) (B₁ * B₂) := by
  refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, fullTwistOp_eq_map,
    PiTensorProduct.map_tprod]
  exact congrArg (PiTensorProduct.tprod ℂ)
    (funext fun k ↦ by rcases k with i | j <;> simp [Matrix.toLin'_mul])

private lemma fullTwistOp_one {n m : ℕ} : fullTwistOp (n := n) (m := m) 1 1 = LinearMap.id := by
  refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
  simp only [LinearMap.compMultilinearMap_apply, fullTwistOp_eq_map, PiTensorProduct.map_tprod,
    LinearMap.id_apply]
  exact congrArg (PiTensorProduct.tprod ℂ) (funext fun k ↦ by rcases k with i | j <;> simp)

private lemma slotPermOp_comm_fullTwistOp_diag {n m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ)
    (p q : Fin n ⊕ Fin m) :
    slotPermOp p q ∘ₗ fullTwistOp (n := n) (m := m) M M = fullTwistOp M M ∘ₗ slotPermOp p q := by
  refine PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, fullTwistOp_eq_map,
    slotPermOp_tprod, PiTensorProduct.map_tprod]
  exact congrArg (PiTensorProduct.tprod ℂ) (funext fun k ↦ by
    cases k <;> cases Equiv.swap p q _ <;> rfl)

private lemma vertexROp_comm_fullTwistOp_diag (c : ℂ) {n m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin n) (j : Fin m) (x : ℂ) :
    vertexROp c i j x ∘ₗ fullTwistOp (n := n) (m := m) M M =
      fullTwistOp M M ∘ₗ vertexROp c i j x := by
  simp only [vertexROp_def, LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp,
    LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]
  rw [slotSwapOp_eq_slotPermOp, slotPermOp_comm_fullTwistOp_diag]

private lemma bulkTransferOp_comm_fullTwistOp_diag (c : ℂ) {n m : ℕ}
    (M : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    bulkTransferOp c u v ∘ₗ fullTwistOp (n := n) (m := m) M M =
      fullTwistOp M M ∘ₗ bulkTransferOp c u v := by
  rw [bulkTransferOp_def]
  exact list_foldr_comp_comm _ _ (fun i ↦
    list_foldr_comp_comm _ _ (fun j ↦ vertexROp_comm_fullTwistOp_diag c M i j (u i - v j)) _) _

/-- Spin-flip (`|1⟩ ↔ |2⟩`) invariance of the rank-one twisted partition function. -/
theorem partitionFn_spinFlip (c : ℂ) {n m : ℕ} (u : Fin n → ℂ) (v : Fin m → ℂ)
    (e w s nVec : SpinSpace) :
    partitionFn c u v (rankOneTwist ![e 1, e 0] ![w 1, w 0])
        (rankOneTwist ![s 1, s 0] ![nVec 1, nVec 0]) =
      partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) := by
  let U : Module.End ℂ (LatticeTensor n m) := fullTwistOp spinFlipMat spinFlipMat
  have hU_sq : U ∘ₗ U = LinearMap.id := by
    change fullTwistOp spinFlipMat spinFlipMat ∘ₗ fullTwistOp spinFlipMat spinFlipMat = LinearMap.id
    rw [fullTwistOp_comp_fullTwistOp, spinFlipMat_mul_self, fullTwistOp_one]
  let A : Module.End ℂ (LatticeTensor n m) :=
    fullTwistOp (rankOneTwist e w) (rankOneTwist s nVec) ∘ₗ bulkTransferOp c u v
  have hconj : U ∘ₗ A ∘ₗ U =
      fullTwistOp (rankOneTwist ![e 1, e 0] ![w 1, w 0])
        (rankOneTwist ![s 1, s 0] ![nVec 1, nVec 0]) ∘ₗ bulkTransferOp c u v := by
    change U ∘ₗ (fullTwistOp (rankOneTwist e w) (rankOneTwist s nVec) ∘ₗ
        bulkTransferOp c u v) ∘ₗ U = _
    rw [LinearMap.comp_assoc, bulkTransferOp_comm_fullTwistOp_diag, ← LinearMap.comp_assoc,
      ← LinearMap.comp_assoc, fullTwistOp_comp_fullTwistOp, fullTwistOp_comp_fullTwistOp,
      spinFlipMat_conj_rankOneTwist, spinFlipMat_conj_rankOneTwist]
  rw [partitionFn_eq_trace_fullTwistOp, partitionFn_eq_trace_fullTwistOp, ← hconj]
  change LinearMap.trace ℂ _ (U * (A * U)) = LinearMap.trace ℂ _ A
  rw [LinearMap.trace_mul_comm, mul_assoc,
    show U * U = (1 : Module.End ℂ _) from hU_sq, mul_one]

/-- Square-lattice (`n = m`, `k = 0`) match between `pdwbcPartitionFn` and the DWBC partition
function `partitionFn c u v (rankOneTwist ketDown ketUp) (rankOneTwist ketUp ketDown)`. -/
theorem pdwbcPartitionFn_self_zero_eq_dwbc (c : ℂ) {n : ℕ} (u v : Fin n → ℂ) :
    pdwbcPartitionFn c 0 u v =
      partitionFn c u v (rankOneTwist ketDown ketUp) (rankOneTwist ketUp ketDown) := by
  have hexp := partitionFn_pdwbc_twist_expansion c (le_refl n) u v 0 1 1 0
  rw [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton] at hexp
  simp only [Nat.sub_zero, one_pow, pow_zero, mul_one, one_mul] at hexp
  rw [show (![0, 1] : SpinSpace) = ketDown from by ext i; fin_cases i <;> simp,
    show (![1, 0] : SpinSpace) = ketUp from by ext i; fin_cases i <;> simp] at hexp
  have hflip := partitionFn_spinFlip c u v ketDown ketUp ketUp ketDown
  rw [show (![ketDown 1, ketDown 0] : SpinSpace) = ketUp from by ext i; fin_cases i <;> simp,
    show (![ketUp 1, ketUp 0] : SpinSpace) = ketDown from by ext i; fin_cases i <;> simp] at hflip
  exact hexp.symm.trans hflip

/-- Square-lattice (`n = m`, `k = 0`) match identifying `pdwbcPartitionFn c 0 u v` with the DWBC
partition function and `(prodPair (ratG c) u v)⁻¹ * modIzerginK3 c 1 u v`. -/
theorem pdwbcPartitionFn_self_zero_eq_modIzerginK3 {c : ℂ} (hc : c ≠ 0) {n : ℕ}
    {u v : Fin n → ℂ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0) :
    pdwbcPartitionFn c 0 u v =
        partitionFn c u v (rankOneTwist ketDown ketUp) (rankOneTwist ketUp ketDown) ∧
      partitionFn c u v (rankOneTwist ketDown ketUp) (rankOneTwist ketUp ketDown) =
        (prodPair (ratG c) u v)⁻¹ * modIzerginK3 c 1 u v :=
  ⟨pdwbcPartitionFn_self_zero_eq_dwbc c u v, partitionFn_dwbc_eq_modIzerginK3 hc hu hv huv huvc⟩

/-- Non-vacuity witness (`n = 1`, `m = 3`, `k = 1`, `c = 1`): joint satisfiability of the
non-pole hypotheses at `u = ![0]`, `v = ![2, 3, 4]` with nonzero exact value `36`. -/
theorem nonvacuity_pdwbc_rect :
    let c : ℂ := 1
    let u : Fin 1 → ℂ := ![0]
    let v : Fin 3 → ℂ := ![2, 3, 4]
    c ≠ 0 ∧ (1 : ℕ) ≤ 3 ∧ (1 : ℕ) ≤ 3 - 1 ∧
      Function.Injective u ∧ Function.Injective v ∧
      (∀ i j, u i ≠ v j) ∧ (∀ i j, u i - v j + c ≠ 0) ∧
      pdwbcPartitionFn c 1 u v = 36 ∧ pdwbcPartitionFn c 1 u v ≠ 0 := by
  let c : ℂ := 1; let u : Fin 1 → ℂ := ![0]; let v : Fin 3 → ℂ := ![2, 3, 4]
  have hc : c ≠ 0 := one_ne_zero
  have hu : Function.Injective u := fun i j _ ↦ Fin.ext (by omega)
  have hv : Function.Injective v := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [v]
  have huv : ∀ i j, u i ≠ v j := fun i j ↦ by fin_cases i; fin_cases j <;> norm_num [u, v]
  have huvc : ∀ i j, u i - v j + c ≠ 0 := fun i j ↦ by
    fin_cases i; fin_cases j <;> norm_num [c, u, v]
  have heq := pdwbcPartitionFn_eq_choose_mul_mixedIzerginFactor hc (by omega : (1 : ℕ) ≤ 3)
    (by omega : (1 : ℕ) ≤ 3 - 1) hu hv huv huvc
  have hval : ((3 - 1 : ℕ).choose 1 : ℂ) * mixedIzerginFactor c 1 u v = 36 := by
    rw [mixedIzerginFactor_eq_le c 1 (by omega : (1 : ℕ) ≤ 3) u v, prodPair_apply,
      vdmDelta_eq_prod_sub_div, vdmDeltaPrime_eq_prod_sub_div]
    simp_rw [Fin.prod_univ_one, Fin.prod_univ_three]
    rw [show Finset.Ioi (0 : Fin 1) = ∅ from by ext j; fin_cases j; simp,
      show Finset.Ioi (0 : Fin 3) = {1, 2} from by ext j; fin_cases j <;> simp,
      show Finset.Ioi (1 : Fin 3) = {2} from by ext j; fin_cases j <;> simp,
      show Finset.Ioi (2 : Fin 3) = ∅ from by ext j; fin_cases j <;> simp,
      show (mixedIzerginMatLe c 1 (by omega : (1 : ℕ) ≤ 3) u v).det = -1 / 4 from by
        rw [Matrix.det_fin_three]
        simp only [mixedIzerginMatLe_apply, Fin.isValue, Fin.val_zero, Nat.zero_lt_succ,
          ↓reduceDIte, Fin.val_one, lt_self_iff_false, Fin.val_two, Nat.reduceLeDiff,
          not_lt_of_ge]
        norm_num [c, u, v, phiBeta_def, psiPoly_def]]
    norm_num [c, u, v, ratH_def, ratG_def, Fin.prod_univ_three]
  rw [hval] at heq
  exact ⟨hc, by omega, by omega, hu, hv, huv, huvc, heq, by rw [heq]; norm_num⟩

end Papers.arxiv_2509_11797
