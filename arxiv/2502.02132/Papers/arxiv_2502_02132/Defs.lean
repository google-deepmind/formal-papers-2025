module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias D. Cattaneo, Boris Shigida, "How
   Memory in Optimization Algorithms Implicitly Modifies the Loss", arXiv:2502.02132 (v3),
   https://arxiv.org/abs/2502.02132v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Core Definitions for Optimization Algorithms with Memory

Fundamental definitions and coordinate-calculus API for first-order optimization algorithms with
history dependence on an open convex domain `D ⊆ Fin d → ℝ` (equipped with the canonical `ℓ_∞`
norm `‖·‖` on `Fin d → ℝ`, alongside `EuclideanSpace ℝ (Fin d)` for Euclidean `ℓ_2` gradient
norms), following Cattaneo and Shigida (`arXiv:2502.02132v3`).

## Main declarations

- `historyVec`, `constHistory`, `historyDomain`: lag-indexed trajectory history
  `(θ^{(n)}, …, θ^{(0)})` and product domain `D^{n+1}`.
- `coordBasis`, `lagBasis`, `coordPartial`, `coordGrad`, `coordGradL2`, `coordHess`,
  `lagPartial`, `lagPartial2`: standard basis vectors, coordinate gradients/Hessians, and
  lag-indexed first and second partial derivatives `∂F_r^{(n)} / ∂θ_i^{(n-k)}` and
  `∂²F_r^{(n)} / (∂θ_i^{(n-k₁)} ∂θ_j^{(n-k₂)})`.
- `memoryIter`, `correctionTerm`, `memorylessIter`: the memoryful iteration
  (`eq:general-iteration`), linear-in-`h` memory correction `M^{(n)}(θ)`
  (`eq:correction-function-general-def`), and second-order memoryless iteration
  (`eq:memoryless-iteration`).
- `HasMemoryDecayBounds`, `IsMemoryDecaying`: the uniform `C^2` memory-decay and weighted
  summability assumption (`ass:form-of-fn`, `eq:summability`).

## Source correspondence

- `momentum.tex:460-463`: `memoryIter`.
- `momentum.tex:538-566`: `memorylessIter`.
- `momentum.tex:634-645`:
  `HasMemoryDecayBounds`, `IsMemoryDecaying`.
- `momentum.tex:676-680`: `correctionTerm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02132

open Filter Set Topology

/-! ### History vectors, constant histories, and product domains -/

section History

variable {d : ℕ}

/-- Lag-indexed history vector `(θ^{(n)}, θ^{(n-1)}, …, θ^{(0)})` in `Fin (n + 1) → Fin d → ℝ`,
where coordinate `k : Fin (n + 1)` accesses `θ (n - k)`. -/
def historyVec (θ : ℕ → Fin d → ℝ) (n : ℕ) : Fin (n + 1) → Fin d → ℝ :=
  fun k ↦ θ (n - k.1)

/-- Definitional unfolding of `historyVec`. -/
theorem historyVec_def (θ : ℕ → Fin d → ℝ) (n : ℕ) :
    historyVec θ n = fun k ↦ θ (n - k.1) := by
  ext k j; rw [historyVec]

/-- Coordinate evaluation of `historyVec`. -/
@[simp, grind =]
theorem historyVec_apply (θ : ℕ → Fin d → ℝ) (n : ℕ) (k : Fin (n + 1)) :
    historyVec θ n k = θ (n - k.1) := by
  rw [historyVec]

/-- At lag `0`, `historyVec θ n` evaluates to the current iterate `θ n`. -/
theorem historyVec_zero (θ : ℕ → Fin d → ℝ) (n : ℕ) :
    historyVec θ n 0 = θ n := by
  simp [historyVec_apply]

/-- Constant history vector `(θ, …, θ)` of length `n + 1`. -/
def constHistory (n : ℕ) (θ : Fin d → ℝ) : Fin (n + 1) → Fin d → ℝ :=
  fun _ ↦ θ

/-- Definitional unfolding of `constHistory`. -/
theorem constHistory_def (n : ℕ) (θ : Fin d → ℝ) :
    constHistory n θ = fun _ ↦ θ := by
  ext k j; rw [constHistory]

/-- Coordinate evaluation of `constHistory`. -/
@[simp, grind =]
theorem constHistory_apply (n : ℕ) (θ : Fin d → ℝ) (k : Fin (n + 1)) :
    constHistory n θ k = θ := by
  rw [constHistory]

/-- Constant sequence produces a constant history vector. -/
theorem historyVec_const (θ : Fin d → ℝ) (n : ℕ) :
    historyVec (fun _ ↦ θ) n = constHistory n θ := by
  rw [historyVec_def, constHistory_def]

/-- Product domain `D^{n+1} ⊆ Fin (n + 1) → Fin d → ℝ` on which `F^{(n)}` is defined. -/
def historyDomain (D : Set (Fin d → ℝ)) (n : ℕ) : Set (Fin (n + 1) → Fin d → ℝ) :=
  {u | ∀ k, u k ∈ D}

/-- Definitional unfolding of `historyDomain`. -/
theorem historyDomain_def (D : Set (Fin d → ℝ)) (n : ℕ) :
    historyDomain D n = {u | ∀ k, u k ∈ D} := by
  rw [historyDomain]

/-- Membership characterization for `historyDomain`. -/
@[simp, grind =]
theorem mem_historyDomain_iff (D : Set (Fin d → ℝ)) (n : ℕ)
    (u : Fin (n + 1) → Fin d → ℝ) :
    u ∈ historyDomain D n ↔ ∀ k, u k ∈ D := by
  rw [historyDomain_def]; rfl

/-- Constant history lies in `historyDomain D n` iff the point lies in `D`. -/
theorem constHistory_mem_historyDomain_iff (D : Set (Fin d → ℝ)) (n : ℕ) (θ : Fin d → ℝ) :
    constHistory n θ ∈ historyDomain D n ↔ θ ∈ D := by
  simp [mem_historyDomain_iff, constHistory_apply]

/-- Trajectory history lies in `historyDomain D n` iff all iterates up to `n` lie in `D`. -/
theorem historyVec_mem_historyDomain_iff (D : Set (Fin d → ℝ)) (θ : ℕ → Fin d → ℝ) (n : ℕ) :
    historyVec θ n ∈ historyDomain D n ↔ ∀ m ≤ n, θ m ∈ D := by
  constructor
  · intro hu m hm
    have hk : (⟨n - m, Nat.lt_succ_of_le (Nat.sub_le n m)⟩ : Fin (n + 1)).1 = n - m := rfl
    have hmem := (mem_historyDomain_iff D n _).mp hu
      ⟨n - m, Nat.lt_succ_of_le (Nat.sub_le n m)⟩
    rw [historyVec_apply, hk, Nat.sub_sub_self hm] at hmem
    exact hmem
  · intro hmem
    rw [mem_historyDomain_iff]
    intro k
    exact hmem (n - k.1) (Nat.sub_le n k.1)

/-- `historyDomain D n` is open whenever `D` is open. -/
theorem isOpen_historyDomain {D : Set (Fin d → ℝ)} (hD : IsOpen D) (n : ℕ) :
    IsOpen (historyDomain D n) := by
  have heq : historyDomain D n = Set.pi Set.univ (fun _ : Fin (n + 1) ↦ D) := by
    ext u
    simp [mem_historyDomain_iff]
  rw [heq]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ hD

/-- `historyDomain D n` is convex whenever `D` is convex. -/
theorem convex_historyDomain {D : Set (Fin d → ℝ)} (hD : Convex ℝ D) (n : ℕ) :
    Convex ℝ (historyDomain D n) := by
  have heq : historyDomain D n = Set.pi Set.univ (fun _ : Fin (n + 1) ↦ D) := by
    ext u
    simp [mem_historyDomain_iff]
  rw [heq]
  exact convex_pi fun _ _ ↦ hD

end History

/-! ### Coordinate bases, partial derivatives, gradients, and Hessians -/

section PartialCalculus

variable {d : ℕ}

/-- Standard `i`-th coordinate basis vector in `Fin d → ℝ`. -/
def coordBasis (i : Fin d) : Fin d → ℝ :=
  Pi.single i 1

/-- Definitional unfolding of `coordBasis`. -/
theorem coordBasis_def (i : Fin d) : coordBasis i = Pi.single i 1 := by
  rw [coordBasis]

/-- Coordinate evaluation of `coordBasis`. -/
@[simp, grind =]
theorem coordBasis_apply (i j : Fin d) :
    coordBasis i j = if j = i then 1 else 0 := by
  simp [coordBasis, Pi.single_apply]

/-- Norm of a standard basis vector in `(Fin d → ℝ)` (under `ℓ_∞`) is at most `1`. -/
theorem norm_coordBasis_le_one (i : Fin d) : ‖coordBasis i‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [coordBasis_apply]
  split_ifs <;> norm_num

/-- Coordinate expansion of a vector `v : Fin d → ℝ` in terms of `coordBasis`. -/
theorem sum_smul_coordBasis (v : Fin d → ℝ) :
    ∑ i : Fin d, v i • coordBasis i = v := by
  ext j
  simp [Finset.sum_apply, coordBasis_apply]

/-- Standard `(k, i)`-th lag-coordinate basis vector in `Fin (n + 1) → Fin d → ℝ`. -/
def lagBasis {n : ℕ} (k : Fin (n + 1)) (i : Fin d) : Fin (n + 1) → Fin d → ℝ :=
  Pi.single k (coordBasis i)

/-- Definitional unfolding of `lagBasis`. -/
theorem lagBasis_def {n : ℕ} (k : Fin (n + 1)) (i : Fin d) :
    lagBasis k i = Pi.single k (coordBasis i) := by
  rw [lagBasis]

/-- Coordinate evaluation of `lagBasis`. -/
@[simp, grind =]
theorem lagBasis_apply {n : ℕ} (k l : Fin (n + 1)) (i j : Fin d) :
    lagBasis k i l j = if l = k ∧ j = i then 1 else 0 := by
  rw [lagBasis_def, Pi.single_apply]
  split_ifs with h₁ h₂ <;> simp_all [coordBasis_apply]

/-- Norm of `lagBasis k i` is at most `1`. -/
theorem norm_lagBasis_le_one {n : ℕ} (k : Fin (n + 1)) (i : Fin d) :
    ‖lagBasis k i‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro l
  rw [lagBasis_def, Pi.single_apply]
  split_ifs
  · exact norm_coordBasis_le_one i
  · simp

/-- Coordinate expansion of a history vector `u : Fin (n + 1) → Fin d → ℝ` in `lagBasis`. -/
theorem sum_smul_lagBasis {n : ℕ} (u : Fin (n + 1) → Fin d → ℝ) :
    ∑ k : Fin (n + 1), ∑ i : Fin d, u k i • lagBasis k i = u := by
  ext l j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lagBasis_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro k _ hkl
    simp [hkl.symm]
  · intro hl; exact False.elim (hl (Finset.mem_univ l))

/-- `i`-th partial derivative `∂_i L(θ)` of a scalar objective `L : (Fin d → ℝ) → ℝ`. -/
noncomputable def coordPartial (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) (i : Fin d) : ℝ :=
  fderiv ℝ L θ (coordBasis i)

/-- Definitional unfolding of `coordPartial`. -/
theorem coordPartial_def (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) (i : Fin d) :
    coordPartial L θ i = fderiv ℝ L θ (coordBasis i) := by
  rw [coordPartial]

/-- Coordinate gradient vector `∇ L(θ) : Fin d → ℝ`. -/
noncomputable def coordGrad (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ coordPartial L θ i

/-- Definitional unfolding of `coordGrad`. -/
theorem coordGrad_def (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    coordGrad L θ = fun i ↦ coordPartial L θ i := by
  ext i; rw [coordGrad]

/-- Evaluation of `coordGrad`. -/
@[simp, grind =]
theorem coordGrad_apply (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) (i : Fin d) :
    coordGrad L θ i = coordPartial L θ i := by
  rw [coordGrad]

/-- Euclidean (`ℓ_2`) gradient vector in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordGradL2 (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (coordGrad L θ)

/-- Definitional unfolding of `coordGradL2`. -/
theorem coordGradL2_def (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    coordGradL2 L θ = WithLp.toLp 2 (coordGrad L θ) := by
  rw [coordGradL2]

/-- Squared Euclidean norm of `coordGradL2 L θ`. -/
theorem norm_sq_coordGradL2 (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    ‖coordGradL2 L θ‖ ^ 2 = ∑ i : Fin d, (coordPartial L θ i) ^ 2 := by
  rw [coordGradL2_def, EuclideanSpace.real_norm_sq_eq]
  simp [coordGrad_apply]

/-- Second partial derivative `∂_{i,j} L(θ)` of `L : (Fin d → ℝ) → ℝ`. -/
noncomputable def coordHess (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) (i j : Fin d) : ℝ :=
  fderiv ℝ (fderiv ℝ L) θ (coordBasis i) (coordBasis j)

/-- Definitional unfolding of `coordHess`. -/
theorem coordHess_def (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) (i j : Fin d) :
    coordHess L θ i j = fderiv ℝ (fderiv ℝ L) θ (coordBasis i) (coordBasis j) := by
  rw [coordHess]

/-- First lag partial derivative `∂ F_r / ∂ θ_i^{(n-k)}` of a single-step map `F`. -/
noncomputable def lagPartial {n : ℕ}
    (F : (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) (k : Fin (n + 1)) (i : Fin d) : ℝ :=
  fderiv ℝ (fun v ↦ F v r) u (lagBasis k i)

/-- Definitional unfolding of `lagPartial`. -/
theorem lagPartial_def {n : ℕ}
    (F : (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) (k : Fin (n + 1)) (i : Fin d) :
    lagPartial F u r k i = fderiv ℝ (fun v ↦ F v r) u (lagBasis k i) := by
  rw [lagPartial]

/-- Second lag partial derivative `∂² F_r / (∂ θ_i^{(n-k₁)} ∂ θ_j^{(n-k₂)})`. -/
noncomputable def lagPartial2 {n : ℕ}
    (F : (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d)
    (k₁ k₂ : Fin (n + 1)) (i j : Fin d) : ℝ :=
  fderiv ℝ (fderiv ℝ (fun v ↦ F v r)) u (lagBasis k₁ i) (lagBasis k₂ j)

/-- Definitional unfolding of `lagPartial2`. -/
theorem lagPartial2_def {n : ℕ}
    (F : (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d)
    (k₁ k₂ : Fin (n + 1)) (i j : Fin d) :
    lagPartial2 F u r k₁ k₂ i j =
      fderiv ℝ (fderiv ℝ (fun v ↦ F v r)) u (lagBasis k₁ i) (lagBasis k₂ j) := by
  rw [lagPartial2]

/-- Coordinate expansion of `fderiv ℝ L θ v` in terms of `coordPartial`. -/
theorem fderiv_apply_eq_sum_coordPartial (L : (Fin d → ℝ) → ℝ) (θ v : Fin d → ℝ) :
    fderiv ℝ L θ v = ∑ i : Fin d, v i * coordPartial L θ i := by
  have hv := sum_smul_coordBasis v
  conv_lhs => rw [← hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, coordPartial_def]

/-- Coordinate expansion of `fderiv ℝ (fun v ↦ F v r) u w` in terms of `lagPartial`. -/
theorem fderiv_comp_apply_eq_sum {n : ℕ}
    (F : (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) (w : Fin (n + 1) → Fin d → ℝ) :
    fderiv ℝ (fun v ↦ F v r) u w =
      ∑ k : Fin (n + 1), ∑ i : Fin d, w k i * lagPartial F u r k i := by
  have hw := sum_smul_lagBasis w
  conv_lhs => rw [← hw]
  simp only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul, lagPartial_def]

/-- Coordinate expansion of the bilinear second Fréchet derivative `fderiv ℝ (fderiv ℝ f) u v w`. -/
theorem fderiv_two_comp_apply_eq_sum {n : ℕ}
    (F : (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) (v w : Fin (n + 1) → Fin d → ℝ) :
    fderiv ℝ (fderiv ℝ (fun z ↦ F z r)) u v w =
      ∑ k₁ : Fin (n + 1), ∑ i : Fin d, ∑ k₂ : Fin (n + 1), ∑ j : Fin d,
        v k₁ i * w k₂ j * lagPartial2 F u r k₁ k₂ i j := by
  have hv := sum_smul_lagBasis v
  have hw := sum_smul_lagBasis w
  conv_lhs => rw [← hv]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← hw]
  simp only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul, Finset.mul_sum,
    ← mul_assoc, lagPartial2_def]

/-- Symmetry of second partial derivatives for `C^2` functions at `θ`. -/
theorem coordHess_comm {L : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (hL : ContDiffAt ℝ 2 L θ) (i j : Fin d) :
    coordHess L θ i j = coordHess L θ j i := by
  have hsymm : IsSymmSndFDerivAt ℝ L θ := hL.isSymmSndFDerivAt (by simp)
  rw [coordHess_def, coordHess_def]
  exact hsymm.eq (coordBasis i) (coordBasis j)

/-- Symmetry of second lag partial derivatives for `C^2` functions at `u`. -/
theorem lagPartial2_comm {n : ℕ}
    {F : (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ} {u : Fin (n + 1) → Fin d → ℝ}
    {r : Fin d} (hF : ContDiffAt ℝ 2 (fun v ↦ F v r) u)
    (k₁ k₂ : Fin (n + 1)) (i j : Fin d) :
    lagPartial2 F u r k₁ k₂ i j = lagPartial2 F u r k₂ k₁ j i := by
  have hsymm : IsSymmSndFDerivAt ℝ (fun v ↦ F v r) u := hF.isSymmSndFDerivAt (by simp)
  rw [lagPartial2_def, lagPartial2_def]
  exact hsymm.eq (lagBasis k₁ i) (lagBasis k₂ j)

/-- Relationship between `fderiv` of `coordPartial` and `coordHess`. -/
theorem fderiv_coordPartial_eq_coordHess {L : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (hL : ContDiffAt ℝ 2 L θ) (i j : Fin d) :
    fderiv ℝ (fun z ↦ coordPartial L z i) θ (coordBasis j) = coordHess L θ i j := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ L) θ :=
    (hL.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun z ↦ (ContinuousLinearMap.apply ℝ ℝ (coordBasis i)) (fderiv ℝ L z))
      ((ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).comp (fderiv ℝ (fderiv ℝ L) θ)) θ :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).hasFDerivAt.comp θ hdiff.hasFDerivAt
  have hfn : (fun z ↦ coordPartial L z i) =
      fun z ↦ (ContinuousLinearMap.apply ℝ ℝ (coordBasis i)) (fderiv ℝ L z) := by
    ext z; rw [coordPartial_def]; rfl
  rw [hfn, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ← coordHess_def]
  exact coordHess_comm hL j i

/-- Relationship between `fderiv` of `lagPartial` and `lagPartial2`. -/
theorem fderiv_lagPartial_eq_lagPartial2 {n : ℕ}
    {F : (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ} {u : Fin (n + 1) → Fin d → ℝ}
    {r : Fin d} (hF : ContDiffAt ℝ 2 (fun v ↦ F v r) u)
    (k₁ k₂ : Fin (n + 1)) (i j : Fin d) :
    fderiv ℝ (fun z ↦ lagPartial F z r k₁ i) u (lagBasis k₂ j) =
      lagPartial2 F u r k₁ k₂ i j := by
  let f : (Fin (n + 1) → Fin d → ℝ) → ℝ := fun v ↦ F v r
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) u :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt
      (fun z ↦ (ContinuousLinearMap.apply ℝ ℝ (lagBasis k₁ i)) (fderiv ℝ f z))
      ((ContinuousLinearMap.apply ℝ ℝ (lagBasis k₁ i)).comp (fderiv ℝ (fderiv ℝ f) u)) u :=
    (ContinuousLinearMap.apply ℝ ℝ (lagBasis k₁ i)).hasFDerivAt.comp u hdiff.hasFDerivAt
  have hfn : (fun z ↦ lagPartial F z r k₁ i) =
      fun z ↦ (ContinuousLinearMap.apply ℝ ℝ (lagBasis k₁ i)) (fderiv ℝ f z) := by
    ext z; rw [lagPartial_def]; rfl
  rw [hfn, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [← lagPartial2_def]
  exact lagPartial2_comm hF k₂ k₁ j i

/-- If `F` is `C^2` on an open set `U`, each component `v ↦ F v r` is `C^2` at every `u ∈ U`. -/
theorem contDiffAt_component_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Fin d → ℝ} {U : Set E} {m : WithTop ℕ∞}
    (hU : IsOpen U) (hF : ContDiffOn ℝ m F U) {u : E} (hu : u ∈ U) (r : Fin d) :
    ContDiffAt ℝ m (fun v ↦ F v r) u :=
  (contDiffAt_pi.mp (hF.contDiffAt (hU.mem_nhds hu))) r

/-- Coordinate derivative of the squared `ℓ_2` gradient norm `‖∇ L(θ)‖_2^2`. -/
theorem coordPartial_norm_sq_coordGrad {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D) (r : Fin d) :
    coordPartial (fun x ↦ ‖coordGradL2 L x‖ ^ 2) θ r =
      2 * ∑ i : Fin d, coordHess L θ i r * coordPartial L θ i := by
  have hL2 : ContDiffAt ℝ 2 L θ := hL.contDiffAt (hD.mem_nhds hθ)
  have hf : ContDiffAt ℝ 1 (fderiv ℝ L) θ := hL2.fderiv_right (m := 1) (by norm_num)
  have hterm : ∀ i : Fin d, HasFDerivAt (fun x ↦ (coordPartial L x i) ^ 2)
      ((2 * coordPartial L θ i) •
        ((ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).comp (fderiv ℝ (fderiv ℝ L) θ))) θ := by
    intro i
    have hdiff : DifferentiableAt ℝ (fderiv ℝ L) θ := hf.differentiableAt one_ne_zero
    have h1 : HasFDerivAt (fun x ↦ coordPartial L x i)
        ((ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).comp (fderiv ℝ (fderiv ℝ L) θ)) θ := by
      have hfn : (fun x ↦ coordPartial L x i) =
          fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (coordBasis i)) (fderiv ℝ L x) := by
        ext x; rw [coordPartial_def]; rfl
      rw [hfn]
      exact (ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).hasFDerivAt.comp θ hdiff.hasFDerivAt
    have hmul := h1.mul h1
    have hfn2 : (fun x ↦ (coordPartial L x i) ^ 2) =
        (fun x ↦ coordPartial L x i) * (fun x ↦ coordPartial L x i) := by
      ext x; exact sq (coordPartial L x i)
    rw [hfn2, two_mul, add_smul]
    exact hmul
  have hsum : HasFDerivAt (fun x ↦ ∑ i : Fin d, (coordPartial L x i) ^ 2)
      (∑ i : Fin d, (2 * coordPartial L θ i) •
        ((ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).comp (fderiv ℝ (fderiv ℝ L) θ))) θ :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have heq : (fun x ↦ ‖coordGradL2 L x‖ ^ 2) =
      fun x ↦ ∑ i : Fin d, (coordPartial L x i) ^ 2 := by
    ext x
    exact norm_sq_coordGradL2 L x
  rw [coordPartial_def, heq, hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← coordHess_def L θ r i, coordHess_comm hL2 r i]
  ring

end PartialCalculus

/-! ### Iterations, correction term, and Memory Decay assumption -/

section IterationAndDecay

variable {d : ℕ}

/-- General optimization iteration with memory (`eq:general-iteration`):
`θ^{(n+1)} = θ^{(n)} - h • F^{(n)}(θ^{(n)}, …, θ^{(0)})`. -/
def memoryIter (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ) (θ₀ : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => θ₀
  | n + 1 =>
    memoryIter F h θ₀ n -
      h • F n (fun k : Fin (n + 1) ↦ memoryIter F h θ₀ (n - k.1))
termination_by n => n
decreasing_by
  all_goals omega

/-- Definitional unfolding of `memoryIter`. -/
theorem memoryIter_def (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ) (θ₀ : Fin d → ℝ) (n : ℕ) :
    memoryIter F h θ₀ n = match n with
      | 0 => θ₀
      | m + 1 => memoryIter F h θ₀ m - h • F m (historyVec (memoryIter F h θ₀) m) := by
  cases n with
  | zero => rw [memoryIter]
  | succ m =>
    conv_lhs => rw [memoryIter]
    have hvec : (fun k : Fin (m + 1) ↦ memoryIter F h θ₀ (m - k.1)) =
        historyVec (memoryIter F h θ₀) m := by
      ext k j; rw [historyVec_apply]
    rw [hvec]

/-- Initial condition of `memoryIter`. -/
@[simp, grind =]
theorem memoryIter_zero (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ) (θ₀ : Fin d → ℝ) :
    memoryIter F h θ₀ 0 = θ₀ := by
  rw [memoryIter_def]

/-- One step of `memoryIter`. -/
@[simp, grind =]
theorem memoryIter_succ (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ) (θ₀ : Fin d → ℝ) (n : ℕ) :
    memoryIter F h θ₀ (n + 1) =
      memoryIter F h θ₀ n - h • F n (historyVec (memoryIter F h θ₀) n) := by
  rw [memoryIter_def]

/-- Memory correction term `M^{(n)}(θ)` (`eq:correction-function-general-def`):
`M_r^{(n)}(θ) = h * ∑_{k=1}^n ∑_{i=1}^d (∂F_r^{(n)} / ∂θ_i^{(n-k)})(θ) *`
`∑_{s=n-k}^{n-1} F_i^{(s)}(θ)`.
Indexing `k : Fin n` represents lag `k.succ = k + 1 ∈ {1, …, n}`. -/
noncomputable def correctionTerm
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ) (n : ℕ) (θ : Fin d → ℝ) (r : Fin d) : ℝ :=
  h * ∑ k : Fin n, ∑ i : Fin d,
    lagPartial (F n) (constHistory n θ) r k.succ i *
      ∑ s ∈ Finset.Ico (n - k.succ.1) n, F s (constHistory s θ) i

/-- Definitional unfolding of `correctionTerm`. -/
theorem correctionTerm_def
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ) (n : ℕ) (θ : Fin d → ℝ) (r : Fin d) :
    correctionTerm F h n θ r =
      h * ∑ k : Fin n, ∑ i : Fin d,
        lagPartial (F n) (constHistory n θ) r k.succ i *
          ∑ s ∈ Finset.Ico (n - k.succ.1) n, F s (constHistory s θ) i := by
  rw [correctionTerm]

/-- Component evaluation of `correctionTerm`. -/
@[simp, grind =]
theorem correctionTerm_apply
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ) (n : ℕ) (θ : Fin d → ℝ) (r : Fin d) :
    correctionTerm F h n θ r =
      h * ∑ k : Fin n, ∑ i : Fin d,
        lagPartial (F n) (constHistory n θ) r k.succ i *
          ∑ s ∈ Finset.Ico (n - k.succ.1) n, F s (constHistory s θ) i := by
  rw [correctionTerm]

/-- At `n = 0`, the correction term vanishes identically. -/
@[simp]
theorem correctionTerm_zero
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ) (θ : Fin d → ℝ) :
    correctionTerm F h 0 θ = 0 := by
  ext r
  simp [correctionTerm_apply]

/-- Memoryless second-order approximation iteration (`eq:memoryless-iteration`):
`θ̃^{(n+1)} = θ̃^{(n)} - h • (F^{(n)}(θ̃^{(n)}, …, θ̃^{(n)}) + M^{(n)}(θ̃^{(n)}))`. -/
noncomputable def memorylessIter
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ) (θ₀ : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => θ₀
  | n + 1 =>
    let x := memorylessIter F h θ₀ n
    x - h • (F n (constHistory n x) + correctionTerm F h n x)

/-- Definitional unfolding of `memorylessIter`. -/
theorem memorylessIter_def
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ) (θ₀ : Fin d → ℝ) (n : ℕ) :
    memorylessIter F h θ₀ n = match n with
      | 0 => θ₀
      | m + 1 =>
        let x := memorylessIter F h θ₀ m
        x - h • (F m (constHistory m x) + correctionTerm F h m x) := by
  cases n with
  | zero => rw [memorylessIter]
  | succ m => rw [memorylessIter]

/-- Initial condition of `memorylessIter`. -/
@[simp, grind =]
theorem memorylessIter_zero
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ) (θ₀ : Fin d → ℝ) :
    memorylessIter F h θ₀ 0 = θ₀ := by
  rw [memorylessIter_def]

/-- One step of `memorylessIter`. -/
@[simp, grind =]
theorem memorylessIter_succ
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ) (θ₀ : Fin d → ℝ) (n : ℕ) :
    memorylessIter F h θ₀ (n + 1) =
      memorylessIter F h θ₀ n -
        h • (F n (constHistory n (memorylessIter F h θ₀ n)) +
          correctionTerm F h n (memorylessIter F h θ₀ n)) := by
  rw [memorylessIter_def]

/-- First iterate (`n = 1`) agrees between `memoryIter` and `memorylessIter` because `M^{(0)} = 0`.
-/
theorem memorylessIter_one_eq_memoryIter_one
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ) (θ₀ : Fin d → ℝ) :
    memorylessIter F h θ₀ 1 = memoryIter F h θ₀ 1 := by
  have hvec : historyVec (memoryIter F h θ₀) 0 = constHistory 0 θ₀ := by
    ext k j
    fin_cases k
    simp [historyVec_apply, constHistory_apply, memoryIter_zero]
  simp [hvec]

/-- Explicit memory-decay bounds `(γ_{-1}, γ_{k₁}, γ_{k₁, k₂})` of Assumption `ass:form-of-fn`
(`eq:summability`). -/
def HasMemoryDecayBounds (D : Set (Fin d → ℝ))
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (γNeg1 : ℝ) (γ₁ : ℕ → ℝ) (γ₂ : ℕ → ℕ → ℝ) : Prop :=
  0 < γNeg1 ∧ (∀ k, 0 < γ₁ k) ∧ (∀ k₁ k₂, 0 < γ₂ k₁ k₂) ∧
    (∀ (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ), u ∈ historyDomain D n →
      (∀ r, |F n u r| ≤ γNeg1) ∧
      (∀ r (k : Fin (n + 1)) i, |lagPartial (F n) u r k i| ≤ γ₁ k.1) ∧
      (∀ r (k₁ k₂ : Fin (n + 1)) i j, |lagPartial2 (F n) u r k₁ k₂ i j| ≤ γ₂ k₁.1 k₂.1)) ∧
    Summable (fun k₁ : ℕ ↦ γ₁ k₁ * (k₁ : ℝ) ^ 2) ∧
    Summable (fun p : ℕ × ℕ ↦ γ₂ p.1 p.2 * (p.1 : ℝ) * (p.2 : ℝ))

/-- Definitional unfolding of `HasMemoryDecayBounds`. -/
theorem hasMemoryDecayBounds_def (D : Set (Fin d → ℝ))
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ)
    (γNeg1 : ℝ) (γ₁ : ℕ → ℝ) (γ₂ : ℕ → ℕ → ℝ) :
    HasMemoryDecayBounds D F γNeg1 γ₁ γ₂ ↔
      0 < γNeg1 ∧ (∀ k, 0 < γ₁ k) ∧ (∀ k₁ k₂, 0 < γ₂ k₁ k₂) ∧
      (∀ (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ), u ∈ historyDomain D n →
        (∀ r, |F n u r| ≤ γNeg1) ∧
        (∀ r (k : Fin (n + 1)) i, |lagPartial (F n) u r k i| ≤ γ₁ k.1) ∧
        (∀ r (k₁ k₂ : Fin (n + 1)) i j, |lagPartial2 (F n) u r k₁ k₂ i j| ≤ γ₂ k₁.1 k₂.1)) ∧
      Summable (fun k₁ : ℕ ↦ γ₁ k₁ * (k₁ : ℝ) ^ 2) ∧
      Summable (fun p : ℕ × ℕ ↦ γ₂ p.1 p.2 * (p.1 : ℝ) * (p.2 : ℝ)) := by
  rw [HasMemoryDecayBounds]

/-- Full Memory Decay assumption (`ass:form-of-fn`): `D` is open and convex, each `F^{(n)}` is
`C^2` on `D^{n+1}`, and there exist positive summable derivative bounds `(γ_{-1}, γ₁, γ₂)`. -/
def IsMemoryDecaying (D : Set (Fin d → ℝ))
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ) : Prop :=
  IsOpen D ∧ Convex ℝ D ∧ (∀ n, ContDiffOn ℝ 2 (F n) (historyDomain D n)) ∧
    ∃ γNeg1 γ₁ γ₂, HasMemoryDecayBounds D F γNeg1 γ₁ γ₂

/-- Definitional unfolding of `IsMemoryDecaying`. -/
theorem isMemoryDecaying_def (D : Set (Fin d → ℝ))
    (F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ) :
    IsMemoryDecaying D F ↔
      IsOpen D ∧ Convex ℝ D ∧ (∀ n, ContDiffOn ℝ 2 (F n) (historyDomain D n)) ∧
      ∃ γNeg1 γ₁ γ₂, HasMemoryDecayBounds D F γNeg1 γ₁ γ₂ := by
  rw [IsMemoryDecaying]

/-- `γ₁` is summable under `HasMemoryDecayBounds`. -/
theorem HasMemoryDecayBounds.summable_γ₁ {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} {γ₂ : ℕ → ℕ → ℝ}
    (h : HasMemoryDecayBounds D F γNeg1 γ₁ γ₂) :
    Summable γ₁ := by
  rw [hasMemoryDecayBounds_def] at h
  have hshift : Summable (fun k : ℕ ↦ γ₁ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ γ₁ k * (k : ℝ) ^ 2) 1).mpr h.2.2.2.2.1
  have h1 : Summable (fun k : ℕ ↦ γ₁ (k + 1)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ (h.2.1 (k + 1)).le) (fun k ↦ ?_) hshift
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    exact le_mul_of_one_le_right (h.2.1 (k + 1)).le hk
  exact (summable_nat_add_iff 1).mp h1

/-- `(k ↦ γ₁ k * k)` is summable under `HasMemoryDecayBounds`. -/
theorem HasMemoryDecayBounds.summable_γ₁_mul {D : Set (Fin d → ℝ)}
    {F : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → Fin d → ℝ}
    {γNeg1 : ℝ} {γ₁ : ℕ → ℝ} {γ₂ : ℕ → ℕ → ℝ}
    (h : HasMemoryDecayBounds D F γNeg1 γ₁ γ₂) :
    Summable (fun k : ℕ ↦ γ₁ k * (k : ℝ)) := by
  have hsuf : Summable (fun k : ℕ ↦ γ₁ k * (k : ℝ) ^ 2) := by
    rw [hasMemoryDecayBounds_def] at h; exact h.2.2.2.2.1
  have hpos : ∀ k, 0 < γ₁ k := by
    rw [hasMemoryDecayBounds_def] at h; exact h.2.1
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hpos k).le (Nat.cast_nonneg k)) ?_ hsuf
  intro k
  cases k with
  | zero => simp
  | succ m =>
    have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    have hsq : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq (hpos (m + 1)).le

end IterationAndDecay

end Papers.arxiv_2502_02132
