module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Joscha Henheik, Marius Lemm,
   Tom Wessel, "Uniform-in-temperature locality estimates for weakly interacting quantum
   systems", arXiv:2508.15907 (v2), https://arxiv.org/abs/2508.15907v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_15907.LatticeGeometry
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Local Algebras, Hamiltonians, Partition Functions, and Spectral/Form-Bound Hypotheses

Finite-volume quantum spin algebras on `ℤ^D` built over `TauCeti.QuantumSpin`, finite-range
Hamiltonians `H_Λ = H^0_Λ + V_Λ`, partition functions, Gibbs expectations, interaction bridge,
on-site spectral gap, and relative form-boundedness, matching Section 2.1 (`sec:setup`) of
`arXiv:2508.15907v2`.

## Main declarations

* Local algebras and Hamiltonians: `LocalAlg`, `siteConfigEquiv`, `siteAlgEquiv`, `siteOp`,
  `onSiteTerm`, `H0`, `V`, `H`, `Z0`, `Z`, `gibbsExp`, and `toInteraction`
  (`localHamiltonian_toInteraction`).
* Spectral gap and relative form-boundedness hypotheses: `IsGappedOnSite`, `IsRelFormBounded`,
  `configSlice`, `inner_toEuclideanLin_inclusion`, `isRelFormBounded_inclusion`, and
  `sum_re_inner_H0_latticeBall_le`.

## Source correspondence

Formalizes `arXiv:2508.15907v2`:
* `sec:setup`, `eq:relative-boundedness-assumption`, `eq:partition-function`, `eq:Gibbs-state`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15907

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace Kronecker

/-! ### 1. Local Algebras, Hamiltonians, Partition Functions, and Interaction Bridge -/

section LocalAlgebras

/-- The local operator algebra `𝒜_Λ = M_{q^{|Λ|}}(ℂ)` on a finite region `Λ ⊂ ℤ^D`. -/
abbrev LocalAlg {D : ℕ} (Λ : Finset (Lattice D)) (q : ℕ) : Type :=
  Matrix (Λ → Fin q) (Λ → Fin q) ℂ

variable {D q : ℕ}

/-- Equivalence between configurations of a singleton region `{x}` and single-site states. -/
def siteConfigEquiv (x : Lattice D) :
    ((({x} : Finset (Lattice D)) : Type) → Fin q) ≃ Fin q where
  toFun σ := σ ⟨x, Finset.mem_singleton_self x⟩
  invFun a _ := a
  left_inv σ := funext fun ⟨_, hy⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hy; rfl
  right_inv _ := rfl

/-- The canonical `⋆`-algebra isomorphism `M_q(ℂ) ≃⋆ₐ[ℂ] LocalAlg {x} q`. -/
def siteAlgEquiv (x : Lattice D) : Matrix (Fin q) (Fin q) ℂ ≃⋆ₐ[ℂ] LocalAlg {x} q where
  toFun A := A.submatrix (siteConfigEquiv x) (siteConfigEquiv x)
  invFun B := B.submatrix (siteConfigEquiv x).symm (siteConfigEquiv x).symm
  left_inv _ := by ext i j; simp
  right_inv _ := by ext σ τ; simp
  map_mul' _ _ := (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
  map_add' _ _ := by ext σ τ; simp
  map_smul' _ _ := by ext σ τ; simp
  map_star' _ := by ext σ τ; simp [Matrix.star_eq_conjTranspose]

/-- Embed a single-site operator `A ∈ M_q(ℂ)` into the singleton local algebra `LocalAlg {x} q`. -/
def siteOp (x : Lattice D) (A : Matrix (Fin q) (Fin q) ℂ) : LocalAlg {x} q :=
  siteAlgEquiv x A

/-- Definitional expansion of `siteOp`. -/
theorem siteOp_def (x : Lattice D) (A : Matrix (Fin q) (Fin q) ℂ) :
    siteOp x A = siteAlgEquiv x A :=
  (rfl)

/-- Entrywise formula for `siteOp`. -/
theorem siteOp_apply (x : Lattice D) (A : Matrix (Fin q) (Fin q) ℂ)
    (σ τ : ({x} : Finset (Lattice D)) → Fin q) :
    siteOp x A σ τ = A (siteConfigEquiv x σ) (siteConfigEquiv x τ) :=
  (rfl)

@[simp] theorem siteOp_zero (x : Lattice D) : siteOp x (0 : Matrix (Fin q) (Fin q) ℂ) = 0 :=
  map_zero (siteAlgEquiv x)

@[simp] theorem siteOp_one (x : Lattice D) : siteOp x (1 : Matrix (Fin q) (Fin q) ℂ) = 1 :=
  map_one (siteAlgEquiv x)

@[simp] theorem siteOp_add (x : Lattice D) (A B : Matrix (Fin q) (Fin q) ℂ) :
    siteOp x (A + B) = siteOp x A + siteOp x B :=
  map_add (siteAlgEquiv x) A B

@[simp] theorem siteOp_mul (x : Lattice D) (A B : Matrix (Fin q) (Fin q) ℂ) :
    siteOp x (A * B) = siteOp x A * siteOp x B :=
  map_mul (siteAlgEquiv x) A B

@[simp] theorem siteOp_smul (x : Lattice D) (c : ℂ) (A : Matrix (Fin q) (Fin q) ℂ) :
    siteOp x (c • A) = c • siteOp x A :=
  map_smul (siteAlgEquiv x) c A

@[simp] theorem siteOp_conjTranspose (x : Lattice D) (A : Matrix (Fin q) (Fin q) ℂ) :
    siteOp x Aᴴ = (siteOp x A)ᴴ :=
  map_star (siteAlgEquiv x) A

/-- `siteOp` preserves Hermiticity. -/
theorem isHermitian_siteOp (x : Lattice D) {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A.IsHermitian) : (siteOp x A).IsHermitian :=
  (hA.isSelfAdjoint.map (siteAlgEquiv x)).isHermitian

/-- `siteOp` preserves positive semidefiniteness. -/
theorem posSemidef_siteOp (x : Lattice D) {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A.PosSemidef) : (siteOp x A).PosSemidef :=
  hA.submatrix (siteConfigEquiv x)

@[simp]
theorem trace_siteOp (x : Lattice D) (A : Matrix (Fin q) (Fin q) ℂ) :
    (siteOp x A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, siteOp_apply]
  exact Equiv.sum_comp (siteConfigEquiv x) fun i ↦ A i i

/-- `siteOp` commutes with the matrix exponential. -/
theorem exp_siteOp (x : Lattice D) (A : Matrix (Fin q) (Fin q) ℂ) :
    NormedSpace.exp (siteOp x A) = siteOp x (NormedSpace.exp A) := by
  have hcont : Continuous (siteAlgEquiv (q := q) x) :=
    continuous_matrix fun σ τ ↦ continuous_id.matrix_elem _ _
  exact (NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (siteAlgEquiv x).toAlgEquiv.toAlgHom hcont A
    (by simp [NormedSpace.expSeries_radius_eq_top])).symm

@[simp]
theorem norm_siteOp (x : Lattice D) (A : Matrix (Fin q) (Fin q) ℂ) : ‖siteOp x A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map (siteAlgEquiv x) A

/-- Inclusion of local algebras preserves the L2 operator norm when `q ≠ 0`. -/
theorem norm_inclusion [NeZero q] {A B : Finset (Lattice D)}
    (hsub : A ⊆ B) (X : LocalAlg A q) :
    ‖TauCeti.QuantumSpin.inclusion hsub X‖ = ‖X‖ :=
  NonUnitalStarAlgHom.norm_map (TauCeti.QuantumSpin.inclusion hsub)
    (TauCeti.QuantumSpin.inclusion_injective hsub) X

/-- The on-site Hamiltonian term `h_x` embedded into `LocalAlg Λ q`. -/
def onSiteTerm (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (Λ : Finset (Lattice D)) (x : Lattice D) (hx : x ∈ Λ) : LocalAlg Λ q :=
  TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hx) (siteOp x (h x))

/-- Definitional expansion of `onSiteTerm`. -/
theorem onSiteTerm_def (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (Λ : Finset (Lattice D)) (x : Lattice D) (hx : x ∈ Λ) :
    onSiteTerm h Λ x hx =
      TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hx) (siteOp x (h x)) :=
  (rfl)

@[simp]
theorem inclusion_onSiteTerm (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {A B : Finset (Lattice D)} (hsub : A ⊆ B) (x : Lattice D) (hx : x ∈ A) :
    TauCeti.QuantumSpin.inclusion hsub (onSiteTerm h A x hx) = onSiteTerm h B x (hsub hx) := by
  simp only [onSiteTerm, TauCeti.QuantumSpin.inclusion_inclusion]

/-- An on-site term is Hermitian if `h x` is Hermitian. -/
theorem isHermitian_onSiteTerm {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {Λ : Finset (Lattice D)} {x : Lattice D} (hx : x ∈ Λ) (hh : (h x).IsHermitian) :
    (onSiteTerm h Λ x hx).IsHermitian :=
  ((isHermitian_siteOp x hh).isSelfAdjoint.map _).isHermitian

/-- The unperturbed on-site Hamiltonian `H^0_Λ = ∑_{x ∈ Λ} h_x`. -/
def H0 (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (Λ : Finset (Lattice D)) : LocalAlg Λ q :=
  ∑ x ∈ Λ.attach, onSiteTerm h Λ x.1 x.2

/-- Definitional expansion of `H0`. -/
theorem H0_def (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (Λ : Finset (Lattice D)) :
    H0 h Λ = ∑ x ∈ Λ.attach, onSiteTerm h Λ x.1 x.2 :=
  (rfl)

@[simp]
theorem H0_empty (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) : H0 h ∅ = 0 := by
  simp [H0]

@[simp]
theorem H0_singleton (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (x : Lattice D) :
    H0 h {x} = siteOp x (h x) := by
  rw [H0, Finset.sum_eq_single ⟨x, Finset.mem_singleton_self x⟩]
  · simp [onSiteTerm]
  · rintro ⟨y, hy⟩ _ hne
    obtain rfl := Finset.mem_singleton.mp hy
    exact absurd rfl hne
  · intro hnot
    exact absurd (Finset.mem_attach _ _) hnot

/-- `H0 h Λ` is Hermitian whenever every `h x` is Hermitian. -/
theorem isHermitian_H0 {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    (hh : ∀ x, (h x).IsHermitian) (Λ : Finset (Lattice D)) : (H0 h Λ).IsHermitian := by
  rw [H0, Matrix.isHermitian_iff_isSelfAdjoint]
  exact isSelfAdjoint_sum _ fun x _ ↦ (isHermitian_onSiteTerm x.2 (hh x.1)).isSelfAdjoint

/-- On disjoint regions, `H0` splits as the sum of the two included unperturbed Hamiltonians. -/
theorem H0_union_of_disjoint (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {A B : Finset (Lattice D)} (hd : Disjoint A B) :
    H0 h (A ∪ B) =
      TauCeti.QuantumSpin.inclusion Finset.subset_union_left (H0 h A) +
        TauCeti.QuantumSpin.inclusion Finset.subset_union_right (H0 h B) := by
  rw [H0, H0, H0, map_sum, map_sum]
  simp only [inclusion_onSiteTerm]
  rw [← Finset.sum_filter_add_sum_filter_not (A ∪ B).attach (fun x ↦ x.1 ∈ A)]
  congr 1
  · refine Finset.sum_bij' (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
      (fun x _ ↦ ⟨x.1, Finset.mem_union_left _ x.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, x.2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · refine Finset.sum_bij'
      (fun x hx ↦ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left (Finset.mem_filter.mp hx).2⟩)
      (fun x _ ↦ ⟨x.1, Finset.mem_union_right _ x.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Finset.disjoint_right.mp hd x.2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Splitting `H0 h B` along a subregion `A ⊆ B` and its complement `B \ A`. -/
theorem H0_eq_inclusion_add_sdiff (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {A B : Finset (Lattice D)} (hsub : A ⊆ B) :
    H0 h B =
      TauCeti.QuantumSpin.inclusion hsub (H0 h A) +
        TauCeti.QuantumSpin.inclusion Finset.sdiff_subset (H0 h (B \ A)) := by
  rw [H0, H0, H0, map_sum, map_sum]
  simp only [inclusion_onSiteTerm]
  rw [← Finset.sum_filter_add_sum_filter_not B.attach (fun x ↦ x.1 ∈ A)]
  congr 1
  · refine Finset.sum_bij' (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
      (fun x _ ↦ ⟨x.1, hsub x.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, x.2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · refine Finset.sum_bij'
      (fun x hx ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩⟩)
      (fun x _ ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_sdiff.mp x.2).2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Double-counting identity for a sum of ball-localized unperturbed Hamiltonians
`H0 h (B_R(x))`. -/
theorem sum_inclusion_H0_latticeBall (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {M Γ : Finset (Lattice D)} (hM : ∀ x ∈ M, latticeBall R x ⊆ Γ) :
    ∑ x ∈ M.attach,
        TauCeti.QuantumSpin.inclusion (hM x.1 x.2) (H0 h (latticeBall R x.1)) =
      ∑ z ∈ Γ.attach,
        (#(M.filter fun x ↦ z.1 ∈ latticeBall R x) : ℂ) • onSiteTerm h Γ z.1 z.2 := by
  have hstep : ∀ x : {x // x ∈ M},
      TauCeti.QuantumSpin.inclusion (hM x.1 x.2) (H0 h (latticeBall R x.1)) =
        ∑ z ∈ Γ.attach, if z.1 ∈ latticeBall R x.1 then onSiteTerm h Γ z.1 z.2 else 0 := by
    intro x
    rw [H0, map_sum]
    simp only [inclusion_onSiteTerm]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun z _ ↦ ⟨z.1, hM x.1 x.2 z.2⟩)
      (fun z hz ↦ ⟨z.1, (Finset.mem_filter.mp hz).2⟩)
      (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, z.2⟩)
      (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  congr 2
  refine Finset.card_bij (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext heq) fun x hx ↦ ?_
  obtain ⟨hxM, hzx⟩ := Finset.mem_filter.mp hx
  exact ⟨⟨x, hxM⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hzx⟩, rfl⟩

/-- The finite-range interaction `V_Λ = ∑_{x ∈ Λ°} v_x`. -/
def V (R : ℕ) (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (Λ : Finset (Lattice D)) : LocalAlg Λ q :=
  ∑ x ∈ (regionInterior R Λ).attach,
    TauCeti.QuantumSpin.inclusion (mem_regionInterior.mp x.2).2 (v x.1)

/-- Definitional expansion of `V`. -/
theorem V_def (R : ℕ) (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (Λ : Finset (Lattice D)) :
    V R v Λ = ∑ x ∈ (regionInterior R Λ).attach,
      TauCeti.QuantumSpin.inclusion (mem_regionInterior.mp x.2).2 (v x.1) :=
  (rfl)

@[simp]
theorem V_empty (R : ℕ) (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) :
    V R v ∅ = 0 :=
  Finset.sum_eq_zero fun x _ ↦ absurd (mem_regionInterior.mp x.2).1 (Finset.notMem_empty _)

/-- `V R v Λ` is Hermitian whenever every `v x` is Hermitian. -/
theorem isHermitian_V {R : ℕ} {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    (hv : ∀ x, (v x).IsHermitian) (Λ : Finset (Lattice D)) : (V R v Λ).IsHermitian := by
  rw [V, Matrix.isHermitian_iff_isSelfAdjoint]
  exact isSelfAdjoint_sum _ fun x _ ↦ (hv x.1).isSelfAdjoint.map _

/-- The full finite-volume Hamiltonian `H_Λ = H^0_Λ + V_Λ`. -/
def H (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (Λ : Finset (Lattice D)) : LocalAlg Λ q :=
  H0 h Λ + V R v Λ

/-- Definitional expansion of `H`. -/
theorem H_def (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (Λ : Finset (Lattice D)) :
    H R h v Λ = H0 h Λ + V R v Λ :=
  (rfl)

/-- `H R h v Λ` is Hermitian whenever every `h x` and `v x` is Hermitian. -/
theorem isHermitian_H {R : ℕ} {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (v x).IsHermitian) (Λ : Finset (Lattice D)) :
    (H R h v Λ).IsHermitian :=
  (isHermitian_H0 hh Λ).add (isHermitian_V hv Λ)

/-- Decomposition of the truncated-interaction Hamiltonian on `Λ` for a subregion `Λ' ⊆ Λ`. -/
theorem H0_add_inclusion_V_eq (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    {Λ' Λ : Finset (Lattice D)} (hΛ' : Λ' ⊆ Λ) :
    H0 h Λ + TauCeti.QuantumSpin.inclusion hΛ' (V R v Λ') =
      TauCeti.QuantumSpin.inclusion hΛ' (H R h v Λ') +
        TauCeti.QuantumSpin.inclusion Finset.sdiff_subset (H0 h (Λ \ Λ')) := by
  rw [H0_eq_inclusion_add_sdiff h hΛ', H, map_add]
  abel

/-- The unperturbed partition function `Z^0_Λ = Tr exp(-β H^0_Λ)`. -/
noncomputable def Z0 (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (Λ : Finset (Lattice D)) (β : ℝ) : ℂ :=
  (NormedSpace.exp (-(β • H0 h Λ))).trace

/-- Definitional expansion of `Z0`. -/
theorem Z0_def (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (Λ : Finset (Lattice D)) (β : ℝ) :
    Z0 h Λ β = (NormedSpace.exp (-(β • H0 h Λ))).trace :=
  (rfl)

@[simp]
theorem Z0_empty (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (β : ℝ) : Z0 h ∅ β = 1 := by
  simp [Z0, Matrix.trace_one]

@[simp]
theorem Z0_singleton (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (x : Lattice D) (β : ℝ) :
    Z0 h {x} β = (NormedSpace.exp (-(β • h x))).trace := by
  have hsmul : -(β • siteOp x (h x)) = siteOp x (-(β • h x)) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, ← siteOp_smul]
    exact (map_neg (siteAlgEquiv x) _).symm
  rw [Z0, H0_singleton, hsmul, exp_siteOp, trace_siteOp]

/-- The full partition function `Z_Λ = Tr exp(-β H_Λ)`. -/
noncomputable def Z (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (Λ : Finset (Lattice D)) (β : ℝ) : ℂ :=
  (NormedSpace.exp (-(β • H R h v Λ))).trace

/-- Definitional expansion of `Z`. -/
theorem Z_def (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (Λ : Finset (Lattice D)) (β : ℝ) :
    Z R h v Λ β = (NormedSpace.exp (-(β • H R h v Λ))).trace :=
  (rfl)

/-- Expectation value of `A ∈ LocalAlg Λ q` in the finite-volume Gibbs state `ρ_Λ`. -/
noncomputable def gibbsExp [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (Λ : Finset (Lattice D)) (hH : (H R h v Λ).IsHermitian) (β : ℝ) (A : LocalAlg Λ q) : ℂ :=
  Matrix.gibbsState (H R h v Λ) hH β A

/-- Definitional expansion of `gibbsExp`. -/
theorem gibbsExp_def [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (Λ : Finset (Lattice D)) (hH : (H R h v Λ).IsHermitian) (β : ℝ) (A : LocalAlg Λ q) :
    gibbsExp R h v Λ hH β A = Matrix.gibbsState (H R h v Λ) hH β A :=
  (rfl)

/-- Gibbs expectation written as `Tr(exp(-β H_Λ) A) / Z_Λ`. -/
theorem gibbsExp_eq_trace_exp_mul_div [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (Λ : Finset (Lattice D)) (hH : (H R h v Λ).IsHermitian) (β : ℝ) (A : LocalAlg Λ q) :
    gibbsExp R h v Λ hH β A =
      (NormedSpace.exp (-(β • H R h v Λ)) * A).trace / Z R h v Λ β := by
  rw [gibbsExp, hH.gibbsState_apply, Z]

/-- Gibbs expectation written as `Tr(A exp(-β H_Λ)) / Z_Λ`. -/
theorem gibbsExp_eq_trace_mul_div [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (Λ : Finset (Lattice D)) (hH : (H R h v Λ).IsHermitian) (β : ℝ) (A : LocalAlg Λ q) :
    gibbsExp R h v Λ hH β A =
      (A * NormedSpace.exp (-(β • H R h v Λ))).trace / Z R h v Λ β := by
  rw [gibbsExp_eq_trace_exp_mul_div, Matrix.trace_mul_comm]

private lemma inclusion_cast {A B Λ : Finset (Lattice D)}
    (heq : A = B) (hB : B ⊆ Λ) (M : LocalAlg A q) :
    TauCeti.QuantumSpin.inclusion hB (heq ▸ M) =
      TauCeti.QuantumSpin.inclusion (heq ▸ hB) M := by
  subst heq; rfl

private noncomputable def onSitePart (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (X : Finset (Lattice D)) : LocalAlg X q := by
  classical
  exact if hX : ∃ x : Lattice D, {x} = X then hX.choose_spec ▸ siteOp hX.choose (h hX.choose) else 0

private noncomputable def ballPart (R : ℕ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (X : Finset (Lattice D)) : LocalAlg X q := by
  classical
  exact if hX : ∃ x : Lattice D, latticeBall R x = X then hX.choose_spec ▸ v hX.choose else 0

private lemma isHermitian_cast {A B : Finset (Lattice D)}
    (heq : A = B) {M : LocalAlg A q} (hM : M.IsHermitian) : (heq ▸ M).IsHermitian := by
  subst heq; exact hM

/-- The canonical `TauCeti.QuantumSpin.Interaction` representing the Hamiltonian `H^0 + V`. -/
noncomputable def toInteraction (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian) :
    TauCeti.QuantumSpin.Interaction ℂ (Lattice D) (Fin q) where
  toFun X := onSitePart h X + ballPart R v X
  isHermitian' X := by
    classical
    refine Matrix.IsHermitian.add ?_ ?_
    · unfold onSitePart
      split_ifs with hX
      · exact isHermitian_cast hX.choose_spec (isHermitian_siteOp hX.choose (hh hX.choose))
      · exact Matrix.isHermitian_zero
    · unfold ballPart
      split_ifs with hX
      · exact isHermitian_cast hX.choose_spec (hv hX.choose)
      · exact Matrix.isHermitian_zero
  apply_empty' := by
    classical
    have h2 : ¬ ∃ x : Lattice D, latticeBall R x = ∅ := by
      rintro ⟨x, hx⟩
      exact (latticeBall_nonempty R x).ne_empty hx
    simp [onSitePart, ballPart, h2]

/-- The local Hamiltonian of `toInteraction R h hh v hv` coincides with `H R h v Λ`. -/
theorem localHamiltonian_toInteraction (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    (Λ : Finset (Lattice D)) :
    (toInteraction R h hh v hv).localHamiltonian Λ = H R h v Λ := by
  classical
  rw [TauCeti.QuantumSpin.Interaction.localHamiltonian_def, H]
  simp only [toInteraction, TauCeti.QuantumSpin.Interaction.coe_mk, map_add, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter_of_ne (p := fun X : Λ.powerset ↦ ∃ x : Lattice D, {x} = X.1)]
    · rw [H0]
      refine Finset.sum_bij'
        (fun X hX ↦ let hx := (Finset.mem_filter.mp hX).2
          ⟨hx.choose, Finset.singleton_subset_iff.mp
            (hx.choose_spec.symm ▸ Finset.mem_powerset.mp X.2)⟩)
        (fun x _ ↦ ⟨{x.1}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr x.2)⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ⟨x.1, rfl⟩⟩) ?_ ?_ ?_
      · intro X hX; exact Subtype.ext (Finset.mem_filter.mp hX).2.choose_spec
      · intro x _
        exact Subtype.ext (Finset.singleton_injective
          (Exists.choose_spec (⟨x.1, rfl⟩ : ∃ y : Lattice D, ({y} : Finset _) = {x.1})))
      · intro X hX
        have hEx := (Finset.mem_filter.mp hX).2
        simp only [onSitePart, hEx, ↓reduceDIte]
        rw [inclusion_cast hEx.choose_spec]; rfl
    · intro X _ hne; by_contra hnot; exact hne (by simp [onSitePart, hnot])
  · rw [← Finset.sum_filter_of_ne
        (p := fun X : Λ.powerset ↦ ∃ x : Lattice D, latticeBall R x = X.1)]
    · rw [V]
      refine Finset.sum_bij'
        (fun X hX ↦ let hx := (Finset.mem_filter.mp hX).2
          ⟨hx.choose, mem_regionInterior_iff_ball_subset.mpr
            (hx.choose_spec.symm ▸ Finset.mem_powerset.mp X.2)⟩)
        (fun x _ ↦ ⟨latticeBall R x.1, Finset.mem_powerset.mpr (mem_regionInterior.mp x.2).2⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ⟨x.1, rfl⟩⟩) ?_ ?_ ?_
      · intro X hX; exact Subtype.ext (Finset.mem_filter.mp hX).2.choose_spec
      · intro x _
        exact Subtype.ext (latticeBall_injective R
          (Exists.choose_spec
            (⟨x.1, rfl⟩ : ∃ y : Lattice D, latticeBall R y = latticeBall R x.1)))
      · intro X hX
        have hEx := (Finset.mem_filter.mp hX).2
        simp only [ballPart, hEx, ↓reduceDIte]
        rw [inclusion_cast hEx.choose_spec]
    · intro X _ hne; by_contra hnot; exact hne (by simp [ballPart, hnot])

end LocalAlgebras

/-! ### 2. On-Site Gap, Relative Form-Boundedness, and Quadratic Form Inclusion -/

section Hypotheses

/-- Quadratic form of a matrix on `EuclideanSpace ℂ ι` expressed as a dot product. -/
theorem inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ⟪ψ, M.toEuclideanLin ψ⟫_ℂ = star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', Matrix.toLpLin_apply, dotProduct,
    Pi.star_apply, RCLike.star_def, mul_comm]

/-- For a Hermitian matrix, the quadratic form `⟪ψ, M ψ⟫_ℂ` is real. -/
theorem isHermitian_inner_toEuclideanLin_im_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    (⟪ψ, M.toEuclideanLin ψ⟫_ℂ).im = 0 := by
  have hconj : starRingEnd ℂ ⟪ψ, M.toEuclideanLin ψ⟫_ℂ = ⟪ψ, M.toEuclideanLin ψ⟫_ℂ := by
    rw [inner_conj_symm, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Characterization of positive semidefiniteness via the Euclidean quadratic form. -/
theorem posSemidef_iff_inner_toEuclideanLin_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} :
    M.PosSemidef ↔
      M.IsHermitian ∧ ∀ ψ : EuclideanSpace ℂ ι, 0 ≤ (⟪ψ, M.toEuclideanLin ψ⟫_ℂ).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hpos⟩
    refine ⟨hH, fun ψ ↦ ?_⟩
    rw [inner_toEuclideanLin_eq_dotProduct]
    exact (Complex.le_def.mp (hpos ψ.ofLp)).1
  · rintro ⟨hH, hpos⟩
    refine ⟨hH, fun v ↦ ?_⟩
    let ψ : EuclideanSpace ℂ ι := WithLp.toLp 2 v
    have hre : 0 ≤ (star v ⬝ᵥ M *ᵥ v).re := by
      have := hpos ψ
      rwa [inner_toEuclideanLin_eq_dotProduct] at this
    have him : (star v ⬝ᵥ M *ᵥ v).im = 0 := by
      have := isHermitian_inner_toEuclideanLin_im_eq_zero hH ψ
      rwa [inner_toEuclideanLin_eq_dotProduct] at this
    exact Complex.le_def.mpr ⟨hre, him.symm⟩

variable {D q R : ℕ}

/-- An on-site operator `h_x ≥ 0` has a unique ground state with energy `0` and spectral gap at
least `1`. -/
def IsGappedOnSite (hx : Matrix (Fin q) (Fin q) ℂ) : Prop :=
  hx.PosSemidef ∧ ∃ Ω : EuclideanSpace ℂ (Fin q),
    ‖Ω‖ = 1 ∧ hx.toEuclideanLin Ω = 0 ∧
      ∀ ψ : EuclideanSpace ℂ (Fin q), ⟪ψ, Ω⟫_ℂ = 0 →
        ‖ψ‖ ^ 2 ≤ (⟪ψ, hx.toEuclideanLin ψ⟫_ℂ).re

/-- Definitional expansion of `IsGappedOnSite`. -/
theorem isGappedOnSite_def (hx : Matrix (Fin q) (Fin q) ℂ) :
    IsGappedOnSite hx ↔
      hx.PosSemidef ∧ ∃ Ω : EuclideanSpace ℂ (Fin q),
        ‖Ω‖ = 1 ∧ hx.toEuclideanLin Ω = 0 ∧
          ∀ ψ : EuclideanSpace ℂ (Fin q), ⟪ψ, Ω⟫_ℂ = 0 →
            ‖ψ‖ ^ 2 ≤ (⟪ψ, hx.toEuclideanLin ψ⟫_ℂ).re :=
  Iff.rfl

/-- A gapped on-site operator is positive semidefinite. -/
theorem IsGappedOnSite.posSemidef {hx : Matrix (Fin q) (Fin q) ℂ} (h : IsGappedOnSite hx) :
    hx.PosSemidef :=
  h.1

/-- A gapped on-site operator is Hermitian. -/
theorem IsGappedOnSite.isHermitian {hx : Matrix (Fin q) (Fin q) ℂ} (h : IsGappedOnSite hx) :
    hx.IsHermitian :=
  h.1.isHermitian

/-- Scaling a gapped on-site operator by `c ≥ 1` preserves `IsGappedOnSite`. -/
theorem IsGappedOnSite.scale {hx : Matrix (Fin q) (Fin q) ℂ} {c : ℝ}
    (hc : 1 ≤ c) (h : IsGappedOnSite hx) : IsGappedOnSite ((c : ℂ) • hx) := by
  obtain ⟨hpsd, Ω, hΩnorm, hΩker, hgap⟩ := h
  refine ⟨hpsd.smul (Complex.le_def.mpr ⟨by simp; linarith, by simp⟩), Ω, hΩnorm, ?_, ?_⟩
  · rw [map_smul, LinearMap.smul_apply, hΩker, smul_zero]
  · intro ψ hψ
    have hq := hgap ψ hψ
    have hre : (⟪ψ, ((c : ℂ) • hx).toEuclideanLin ψ⟫_ℂ).re =
        c * (⟪ψ, hx.toEuclideanLin ψ⟫_ℂ).re := by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre]
    nlinarith [sq_nonneg ‖ψ‖]

/-- Relative form-boundedness of `v` with respect to `H0 h` with constant `a`
(`eq:relative-boundedness-assumption`). -/
def IsRelFormBounded (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (a : ℝ) : Prop :=
  (∀ x, (v x).IsHermitian) ∧
    ∀ (x : Lattice D) (ψ : EuclideanSpace ℂ (latticeBall R x → Fin q)),
      ‖⟪ψ, (v x).toEuclideanLin ψ⟫_ℂ‖ ≤
        (a / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
          (⟪ψ, (H0 h (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re

/-- Definitional expansion of `IsRelFormBounded`. -/
theorem isRelFormBounded_def (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (a : ℝ) :
    IsRelFormBounded R h v a ↔
      (∀ x, (v x).IsHermitian) ∧
        ∀ (x : Lattice D) (ψ : EuclideanSpace ℂ (latticeBall R x → Fin q)),
          ‖⟪ψ, (v x).toEuclideanLin ψ⟫_ℂ‖ ≤
            (a / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
              (⟪ψ, (H0 h (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re :=
  Iff.rfl

/-- Every relatively form-bounded interaction term `v x` is Hermitian. -/
theorem IsRelFormBounded.isHermitian {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q} {a : ℝ}
    (hfb : IsRelFormBounded R h v a) (x : Lattice D) : (v x).IsHermitian :=
  hfb.1 x

/-- The pointwise quadratic form bound of a relatively form-bounded interaction. -/
theorem IsRelFormBounded.form_bound {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q} {a : ℝ}
    (hfb : IsRelFormBounded R h v a) (x : Lattice D)
    (ψ : EuclideanSpace ℂ (latticeBall R x → Fin q)) :
    ‖⟪ψ, (v x).toEuclideanLin ψ⟫_ℂ‖ ≤
      (a / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
        (⟪ψ, (H0 h (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re :=
  hfb.2 x ψ

/-- Restrict a vector on `B → Fin q` to a slice on `A → Fin q` by fixing a complement
configuration `ζ` on `B \ A`. -/
def configSlice {A B : Finset (Lattice D)} (hsub : A ⊆ B)
    (ψ : EuclideanSpace ℂ (B → Fin q))
    (ζ : {i : B // (i : Lattice D) ∉ A} → Fin q) : EuclideanSpace ℂ (A → Fin q) :=
  WithLp.toLp 2 fun σ₀ : A → Fin q ↦
    ψ ((TauCeti.QuantumSpin.configurationEquiv hsub).symm (σ₀, ζ))

/-- The quadratic form of an included observable decomposes as a sum over complement slices. -/
theorem inner_toEuclideanLin_inclusion {A B : Finset (Lattice D)} (hsub : A ⊆ B)
    (M : LocalAlg A q) (ψ : EuclideanSpace ℂ (B → Fin q)) :
    ⟪ψ, (TauCeti.QuantumSpin.inclusion hsub M).toEuclideanLin ψ⟫_ℂ =
      ∑ ζ : {i : B // (i : Lattice D) ∉ A} → Fin q,
        ⟪configSlice hsub ψ ζ, M.toEuclideanLin (configSlice hsub ψ ζ)⟫_ℂ := by
  let e := TauCeti.QuantumSpin.configurationEquiv (S := Fin q) hsub
  simp only [inner_toEuclideanLin_eq_dotProduct, dotProduct, mulVec, Pi.star_apply,
    RCLike.star_def]
  rw [← Equiv.sum_comp e.symm]
  simp_rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ζ _ ↦ Finset.sum_congr rfl fun σ₀ _ ↦ ?_
  congr 1
  rw [Fintype.sum_prod_type_right]
  have hkr : ∀ (η : {i : B // (i : Lattice D) ∉ A} → Fin q) (τ₀ : A → Fin q),
      TauCeti.QuantumSpin.inclusion hsub M (e.symm (σ₀, ζ)) (e.symm (τ₀, η)) =
        if ζ = η then M σ₀ τ₀ else 0 := fun η τ₀ ↦ by
    have hsubm :=
      congrFun (congrFun (TauCeti.QuantumSpin.submatrix_inclusion (S := Fin q) hsub M)
        (σ₀, ζ)) (τ₀, η)
    simpa [e, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] using hsubm
  simp_rw [hkr]
  rw [Finset.sum_eq_single ζ]
  · simp [configSlice, e]
  · intro η _ hη; simp [Ne.symm hη]
  · intro hnot; exact absurd (Finset.mem_univ ζ) hnot

/-- Inclusion of local algebras preserves positive semidefiniteness. -/
theorem posSemidef_quantumSpinInclusion {A B : Finset (Lattice D)} (hsub : A ⊆ B)
    {M : LocalAlg A q} (hM : M.PosSemidef) :
    (TauCeti.QuantumSpin.inclusion hsub M).PosSemidef := by
  rw [posSemidef_iff_inner_toEuclideanLin_nonneg]
  refine ⟨(hM.isHermitian.isSelfAdjoint.map _).isHermitian, fun ψ ↦ ?_⟩
  rw [inner_toEuclideanLin_inclusion, Complex.re_sum]
  exact Finset.sum_nonneg fun ζ _ ↦
    (posSemidef_iff_inner_toEuclideanLin_nonneg.mp hM).2 (configSlice hsub ψ ζ)

/-- An on-site term is positive semidefinite if `h x` is positive semidefinite. -/
theorem posSemidef_onSiteTerm {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {Λ : Finset (Lattice D)} {x : Lattice D} (hx : x ∈ Λ) (hh : (h x).PosSemidef) :
    (onSiteTerm h Λ x hx).PosSemidef :=
  posSemidef_quantumSpinInclusion _ (posSemidef_siteOp x hh)

/-- The unperturbed Hamiltonian `H0 h Λ` is positive semidefinite whenever every `h x` is. -/
theorem H0_posSemidef {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    (hh : ∀ x, (h x).PosSemidef) (Λ : Finset (Lattice D)) : (H0 h Λ).PosSemidef :=
  Matrix.posSemidef_sum _ fun x _ ↦ posSemidef_onSiteTerm x.2 (hh x.1)

/-- Lifting the relative form bound of `v x` from `B_R(x)` to any larger region `Γ ⊇ B_R(x)`. -/
theorem isRelFormBounded_inclusion {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q} {a : ℝ}
    (hfb : IsRelFormBounded R h v a) {x : Lattice D} {Γ : Finset (Lattice D)}
    (hsub : latticeBall R x ⊆ Γ) (ψ : EuclideanSpace ℂ (Γ → Fin q)) :
    ‖⟪ψ, (TauCeti.QuantumSpin.inclusion hsub (v x)).toEuclideanLin ψ⟫_ℂ‖ ≤
      (a / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
        (⟪ψ, (TauCeti.QuantumSpin.inclusion hsub
          (H0 h (latticeBall R x))).toEuclideanLin ψ⟫_ℂ).re := by
  rw [inner_toEuclideanLin_inclusion hsub (v x) ψ,
    inner_toEuclideanLin_inclusion hsub (H0 h (latticeBall R x)) ψ, Complex.re_sum, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ζ _ ↦ hfb.2 x (configSlice hsub ψ ζ))

/-- Covering bound for a sum of ball-localized unperturbed quadratic forms on `Γ`. -/
theorem sum_re_inner_H0_latticeBall_le {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    (hh : ∀ z, (h z).PosSemidef) {M Γ : Finset (Lattice D)}
    (hM : ∀ x ∈ M, latticeBall R x ⊆ Γ) (ψ : EuclideanSpace ℂ (Γ → Fin q)) :
    ∑ x ∈ M.attach,
        (⟪ψ, (TauCeti.QuantumSpin.inclusion (hM x.1 x.2)
          (H0 h (latticeBall R x.1))).toEuclideanLin ψ⟫_ℂ).re ≤
      (#(latticeBall R (0 : Lattice D)) : ℝ) * (⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ).re := by
  have hsum :
      ∑ x ∈ M.attach,
          (⟪ψ, (TauCeti.QuantumSpin.inclusion (hM x.1 x.2)
            (H0 h (latticeBall R x.1))).toEuclideanLin ψ⟫_ℂ).re =
        (⟪ψ, (∑ x ∈ M.attach, TauCeti.QuantumSpin.inclusion (hM x.1 x.2)
          (H0 h (latticeBall R x.1))).toEuclideanLin ψ⟫_ℂ).re := by
    rw [map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  rw [hsum, sum_inclusion_H0_latticeBall R h hM, map_sum, LinearMap.sum_apply, inner_sum,
    Complex.re_sum, H0, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]
  have hcnt : #(M.filter fun x ↦ z.1 ∈ latticeBall R x) ≤ #(latticeBall R (0 : Lattice D)) := by
    rw [← card_latticeBall_eq R z.1]
    exact Finset.card_le_card fun _ hx ↦ mem_latticeBall_comm.mp (Finset.mem_filter.mp hx).2
  have hnonneg : 0 ≤ (⟪ψ, (onSiteTerm h Γ z.1 z.2).toEuclideanLin ψ⟫_ℂ).re :=
    (posSemidef_iff_inner_toEuclideanLin_nonneg.mp (posSemidef_onSiteTerm z.2 (hh z.1))).2 ψ
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt) hnonneg

end Hypotheses

end Papers.arxiv_2508_15907

end
