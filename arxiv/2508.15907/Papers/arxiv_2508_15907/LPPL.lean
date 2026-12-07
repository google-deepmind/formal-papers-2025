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

public import Papers.arxiv_2508_15907.ClusterExpansion
public import Papers.arxiv_2508_15907.PartitionAndCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2508_15907.AnalyticBound
import Papers.arxiv_2508_15907.WlogShift
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Local Perturbations Perturb Locally (LPPL)

Establishes the local-perturbations-perturb-locally (LPPL) estimate for weakly interacting
finite-range quantum spin Hamiltonians on `ℤ^D`, matching Section 4 (`sec:LPPL`, `thm:LPPL`,
and `sec:proof-LPPL`) of `arXiv:2508.15907v2`.

Given `H_Λ = H^0_Λ + V_Λ` with gapped on-site terms `h_x` and relatively `a`-form-bounded
interactions `v_x`, together with a Hermitian perturbation `W ∈ LocalAlg X q` supported on an
`R`-connected set `X ⊆ Λ`, we compare Gibbs expectations of `H_Λ` and `H_Λ + W` via perturbed
cluster weights, perturbed cluster factorization, the LPPL supercluster swapping cancellation,
and supercluster slice resummation.

## Main declarations

* Perturbed configuration weights: `obsConfigWeightTilde`, `configWeightTilde`,
  `sum_obsConfigWeightTilde_eq_trace_div_Z0_tilde`, `sum_configWeightTilde_eq_Z_tilde_div_Z0_tilde`.
* Perturbed cluster splitting: `lem_LPPL_split_two_clusters`, `obsConfigWeightTilde_union_right`,
  `obsConfigWeightTilde_split_supercluster`, `configWeightTilde_split_supercluster`.
* LPPL supercluster swapping cancellation: `thm_LPPL_swap_cancel`.
* LPPL supercluster slice resummation: `lem_LPPL_superclust_first`, `lem_LPPL_superclust_second`.
* LPPL locality bounds and constants: `lpplA`, `lpplP`, `lpplTheta`, `lpplC1`, `lpplC2`, `lpplXi`,
  `thm_LPPL_of_nonpos`, `thm_LPPL_explicit`, and `thm_LPPL`.

## Source correspondence

Formalizes `arXiv:2508.15907v2`:
* Section 4 (`sec:LPPL`, `thm:LPPL`);
* Section 4.1 (`sec:proof-LPPL`, `lem:LPPL-split-two-clusters`, LPPL swapping theorem,
  LPPL supercluster resummation, and final LPPL estimate).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15907

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-! ### 1. Perturbed Configuration Weights -/

section PerturbedConfigurationWeights

variable {D q : ℕ}

private lemma inter_union_sdiff_eq (A B : Finset (Lattice D)) : (A ∩ B) ∪ (A \ B) = A := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

/-- Perturbed configuration weight with a local perturbation `W ∈ LocalAlg X q` and an observable
`O ∈ LocalAlg Ω q` inserted:
`Tr(O * T̃_I^{\overline{I} ∪ Ω ∪ X}) / Z̃^0_{\overline{I} ∪ Ω ∪ X}` (`sec:proof-LPPL`). -/
noncomputable def obsConfigWeightTilde (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (Λ I Ω : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ) (O : LocalAlg Ω q) : ℂ :=
  (TauCeti.QuantumSpin.inclusion (Finset.subset_union_right.trans Finset.subset_union_left) O *
    T_tilde_op R h v β W I (regionClosure R Λ I ∪ Ω ∪ X) Finset.subset_union_right
      (fun _ hx ↦
        (latticeBall_subset_regionClosure R hx (mem_regionInterior.mp (hI hx)).2).trans
          (Finset.subset_union_left.trans Finset.subset_union_left))).trace /
    Z0_tilde h W (regionClosure R Λ I ∪ Ω ∪ X) Finset.subset_union_right β

/-- Definitional expansion of `obsConfigWeightTilde`. -/
theorem obsConfigWeightTilde_def (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (Λ I Ω : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ) (O : LocalAlg Ω q) :
    obsConfigWeightTilde R h v β W Λ I Ω hI O =
      (TauCeti.QuantumSpin.inclusion (Finset.subset_union_right.trans Finset.subset_union_left) O *
        T_tilde_op R h v β W I (regionClosure R Λ I ∪ Ω ∪ X) Finset.subset_union_right
          (fun _ hx ↦
            (latticeBall_subset_regionClosure R hx (mem_regionInterior.mp (hI hx)).2).trans
              (Finset.subset_union_left.trans Finset.subset_union_left))).trace /
        Z0_tilde h W (regionClosure R Λ I ∪ Ω ∪ X) Finset.subset_union_right β :=
  (rfl)

/-- Perturbed configuration weight without observable insertion (`Ω = ∅`, `O = 1`):
`Tr(T̃_I^{\overline{I} ∪ X}) / Z̃^0_{\overline{I} ∪ X}` (`sec:proof-LPPL`). -/
noncomputable def configWeightTilde (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (Λ I : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ) : ℂ :=
  obsConfigWeightTilde R h v β W Λ I ∅ hI (1 : LocalAlg ∅ q)

/-- Definitional expansion of `configWeightTilde`. -/
theorem configWeightTilde_def (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (Λ I : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ) :
    configWeightTilde R h v β W Λ I hI =
      obsConfigWeightTilde R h v β W Λ I ∅ hI (1 : LocalAlg ∅ q) :=
  (rfl)

/-- Explicit trace ratio formula `Tr(T̃_I^{\overline{I} ∪ X}) / Z̃^0_{\overline{I} ∪ X}` for
`configWeightTilde`. -/
theorem configWeightTilde_eq (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (Λ I : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ) :
    configWeightTilde R h v β W Λ I hI =
      (T_tilde_op R h v β W I (regionClosure R Λ I ∪ X) Finset.subset_union_right
        (fun _ hx ↦
          (latticeBall_subset_regionClosure R hx (mem_regionInterior.mp (hI hx)).2).trans
            Finset.subset_union_left)).trace /
        Z0_tilde h W (regionClosure R Λ I ∪ X) Finset.subset_union_right β := by
  rw [configWeightTilde_def, obsConfigWeightTilde_def, map_one, one_mul]
  have hcast : ∀ (S T : Finset (Lattice D)) (heq : S = T) (hXS : X ⊆ S)
      (hS : ∀ x ∈ I, latticeBall R x ⊆ S),
      (T_tilde_op R h v β W I S hXS hS).trace / Z0_tilde h W S hXS β =
        (T_tilde_op R h v β W I T (heq ▸ hXS) (heq ▸ hS)).trace /
          Z0_tilde h W T (heq ▸ hXS) β := by rintro S _ rfl _ _; rfl
  exact hcast (regionClosure R Λ I ∪ ∅ ∪ X) (regionClosure R Λ I ∪ X)
    (by rw [Finset.union_empty]) Finset.subset_union_right _

/-- Congruence of `obsConfigWeightTilde` in the configuration `I`. -/
theorem obsConfigWeightTilde_congr_I (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (Λ : Finset (Lattice D)) {I₁ I₂ Ω : Finset (Lattice D)} (heq : I₁ = I₂)
    (hI₁ : I₁ ⊆ regionInterior R Λ) (hI₂ : I₂ ⊆ regionInterior R Λ) (O : LocalAlg Ω q) :
    obsConfigWeightTilde R h v β W Λ I₁ Ω hI₁ O =
      obsConfigWeightTilde R h v β W Λ I₂ Ω hI₂ O := by
  subst heq; rfl

/-- Invariance of `obsConfigWeightTilde` under inclusion along equal observable supports. -/
theorem obsConfigWeightTilde_inclusion_eq (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (Λ I : Finset (Lattice D)) {Ω Ω' : Finset (Lattice D)} (heq : Ω = Ω')
    (hI : I ⊆ regionInterior R Λ) (O : LocalAlg Ω q) :
    obsConfigWeightTilde R h v β W Λ I Ω' hI (TauCeti.QuantumSpin.inclusion heq.subset O) =
      obsConfigWeightTilde R h v β W Λ I Ω hI O := by
  subst heq; simp

/-- Scalar homogeneity of `obsConfigWeightTilde` in the observable `O`. -/
theorem obsConfigWeightTilde_smul (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (Λ I Ω : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ) (c : ℂ) (O : LocalAlg Ω q) :
    obsConfigWeightTilde R h v β W Λ I Ω hI (c • O) =
      c * obsConfigWeightTilde R h v β W Λ I Ω hI O := by
  rw [obsConfigWeightTilde_def, obsConfigWeightTilde_def, map_smul, smul_mul_assoc,
    Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

/-- Cluster expansion of `Tr(O exp(-β (H_Λ + W))) / Z̃^0_Λ` in terms of `obsConfigWeightTilde`
(`sec:proof-LPPL`). -/
theorem sum_obsConfigWeightTilde_eq_trace_div_Z0_tilde [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (Λ Ω : Finset (Lattice D)) (hX : X ⊆ Λ) (hΩ : Ω ⊆ Λ) (O : LocalAlg Ω q) :
    ∑ I ∈ (regionInterior R Λ).powerset.attach,
        obsConfigWeightTilde R h v β W Λ I.1 Ω (Finset.mem_powerset.mp I.2) O =
      (TauCeti.QuantumSpin.inclusion hΩ O *
        NormedSpace.exp (-(β • (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W)))).trace /
        Z0_tilde h W Λ hX β := by
  rw [trace_mul_exp_add_W_div_Z0_tilde_eq_sum R v β W hh hX hΩ O]
  exact Finset.sum_congr rfl fun I _ ↦ obsConfigWeightTilde_def _ _ _ _ _ _ _ _ _ _

/-- Cluster expansion of `Z̃_Λ / Z̃^0_Λ` in terms of `configWeightTilde` (`sec:proof-LPPL`). -/
theorem sum_configWeightTilde_eq_Z_tilde_div_Z0_tilde [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q) (Λ : Finset (Lattice D)) (hX : X ⊆ Λ) :
    ∑ I ∈ (regionInterior R Λ).powerset.attach,
        configWeightTilde R h v β W Λ I.1 (Finset.mem_powerset.mp I.2) =
      Z_tilde R h v W Λ hX β / Z0_tilde h W Λ hX β := by
  rw [trace_exp_add_W_div_Z0_tilde_eq_sum R v β W hh hX]
  exact Finset.sum_congr rfl fun I _ ↦ configWeightTilde_eq _ _ _ _ _ _ _ _

end PerturbedConfigurationWeights

/-! ### 2. Perturbed Cluster Splitting (`lem:LPPL-split-two-clusters`) -/

section PerturbedClusterSplitting

variable {D q : ℕ}

private lemma not_isRConnectedSets_mono {R : ℕ} {A₁ A₂ B₁ B₂ : Finset (Lattice D)}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (h : ¬ IsRConnectedSets R A₂ B₂) :
    ¬ IsRConnectedSets R A₁ B₁ := by
  rw [isRConnectedSets_def] at h ⊢
  rintro ⟨x, hx, y, hy, hxy⟩; exact h ⟨x, hA hx, y, hB hy, hxy⟩

/-- Perturbed cluster factorization (`lem:LPPL-split-two-clusters`): when `I₁ ∪ Ω₁ ∪ X` and
`I₂ ∪ Ω₂` are not `R`-connected to each other, the perturbed observable configuration weight on
`I₁ ∪ I₂` factors into the perturbed weight on `I₁` (carrying `W`) times the unperturbed weight on
`I₂`. -/
theorem lem_LPPL_split_two_clusters (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (Λ : Finset (Lattice D)) {I₁ I₂ Ω₁ Ω₂ : Finset (Lattice D)}
    (hI₁ : I₁ ⊆ regionInterior R Λ) (hI₂ : I₂ ⊆ regionInterior R Λ)
    (hsep : ¬ IsRConnectedSets R (I₁ ∪ Ω₁ ∪ X) (I₂ ∪ Ω₂))
    (O₁ : LocalAlg Ω₁ q) (O₂ : LocalAlg Ω₂ q) :
    obsConfigWeightTilde R h v β W Λ (I₁ ∪ I₂) (Ω₁ ∪ Ω₂) (Finset.union_subset hI₁ hI₂)
        (TauCeti.QuantumSpin.inclusion Finset.subset_union_left O₁ *
          TauCeti.QuantumSpin.inclusion Finset.subset_union_right O₂) =
      obsConfigWeightTilde R h v β W Λ I₁ Ω₁ hI₁ O₁ *
        obsConfigWeight R h v β Λ I₂ Ω₂ hI₂ O₂ := by
  set Γ₁ := regionClosure R Λ I₁ ∪ Ω₁ ∪ X
  set Γ₂ := regionClosure R Λ I₂ ∪ Ω₂
  have hsep' : ¬ IsRConnectedSets R (I₁ ∪ (Ω₁ ∪ X)) (I₂ ∪ Ω₂) := by rwa [← Finset.union_assoc]
  have hΓ : Disjoint Γ₁ Γ₂ := by
    simpa only [Γ₁, Γ₂, Finset.union_assoc] using
      not_isRConnectedSets_disjoint_closure_union (Λ := Λ) hsep'
  have hΓeq : regionClosure R Λ (I₁ ∪ I₂) ∪ (Ω₁ ∪ Ω₂) ∪ X = Γ₁ ∪ Γ₂ := by
    rw [regionClosure_union]; ext z; simp only [Γ₁, Γ₂, Finset.mem_union]; tauto
  have hX₁ : X ⊆ Γ₁ := Finset.subset_union_right
  have hsub₁ : ∀ x ∈ I₁, latticeBall R x ⊆ Γ₁ := fun _ hx ↦
    (latticeBall_subset_regionClosure R hx (mem_regionInterior.mp (hI₁ hx)).2).trans
      (Finset.subset_union_left.trans Finset.subset_union_left)
  have hsub₂ : ∀ x ∈ I₂, latticeBall R x ⊆ Γ₂ := fun _ hx ↦
    (latticeBall_subset_regionClosure R hx (mem_regionInterior.mp (hI₂ hx)).2).trans
      Finset.subset_union_left
  rw [obsConfigWeightTilde_def, obsConfigWeightTilde_def, obsConfigWeight_def]
  have hcast : ∀ (S T : Finset (Lattice D)) (heq : S = T) (hΩ : Ω₁ ∪ Ω₂ ⊆ S) (hXS : X ⊆ S)
      (hS : ∀ x ∈ I₁ ∪ I₂, latticeBall R x ⊆ S),
      (TauCeti.QuantumSpin.inclusion hΩ
          (TauCeti.QuantumSpin.inclusion Finset.subset_union_left O₁ *
            TauCeti.QuantumSpin.inclusion Finset.subset_union_right O₂) *
        T_tilde_op R h v β W (I₁ ∪ I₂) S hXS hS).trace / Z0_tilde h W S hXS β =
      (TauCeti.QuantumSpin.inclusion (heq ▸ hΩ)
          (TauCeti.QuantumSpin.inclusion Finset.subset_union_left O₁ *
            TauCeti.QuantumSpin.inclusion Finset.subset_union_right O₂) *
        T_tilde_op R h v β W (I₁ ∪ I₂) T (heq ▸ hXS) (heq ▸ hS)).trace /
          Z0_tilde h W T (heq ▸ hXS) β := by rintro S _ rfl _ _ _; rfl
  rw [hcast _ _ hΓeq]
  set A₁ : LocalAlg Γ₁ q :=
    TauCeti.QuantumSpin.inclusion (Finset.subset_union_right.trans Finset.subset_union_left) O₁
  set A₂ : LocalAlg Γ₂ q := TauCeti.QuantumSpin.inclusion Finset.subset_union_right O₂
  set T₁ : LocalAlg Γ₁ q := T_tilde_op R h v β W I₁ Γ₁ hX₁ hsub₁
  set T₂ : LocalAlg Γ₂ q := T_op R h v β I₂ Γ₂ hsub₂
  have hO :
      TauCeti.QuantumSpin.inclusion
          (hΓeq ▸ (Finset.subset_union_right.trans Finset.subset_union_left))
          (TauCeti.QuantumSpin.inclusion Finset.subset_union_left O₁ *
            TauCeti.QuantumSpin.inclusion Finset.subset_union_right O₂) =
        TauCeti.QuantumSpin.inclusion Finset.subset_union_left A₁ *
          TauCeti.QuantumSpin.inclusion Finset.subset_union_right A₂ := by
    simp only [A₁, A₂, map_mul, TauCeti.QuantumSpin.inclusion_inclusion]
  have hcomm : Commute (TauCeti.QuantumSpin.inclusion Finset.subset_union_right A₂)
      (TauCeti.QuantumSpin.inclusion Finset.subset_union_left T₁) :=
    TauCeti.QuantumSpin.commute_inclusion_inclusion Finset.subset_union_right
      Finset.subset_union_left hΓ.symm A₂ T₁
  have hmul :
      (TauCeti.QuantumSpin.inclusion Finset.subset_union_left A₁ *
          TauCeti.QuantumSpin.inclusion Finset.subset_union_right A₂) *
        (TauCeti.QuantumSpin.inclusion Finset.subset_union_left T₁ *
          TauCeti.QuantumSpin.inclusion Finset.subset_union_right T₂) =
      TauCeti.QuantumSpin.inclusion Finset.subset_union_left (A₁ * T₁) *
        TauCeti.QuantumSpin.inclusion Finset.subset_union_right (A₂ * T₂) := by
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (TauCeti.QuantumSpin.inclusion _ A₂),
      hcomm.eq, mul_assoc, ← mul_assoc]
  rw [hO, T_tilde_op_union_of_disjoint R h v β W hX₁ hsub₁ hsub₂ hΓ, hmul,
    trace_inclusion_mul_inclusion_of_disjoint Finset.subset_union_left Finset.subset_union_right
      hΓ rfl,
    Z0_tilde_union_of_disjoint h W hX₁ hΓ β, mul_div_mul_comm]

/-- Splitting off a non-`R`-connected configuration `I₂` with no observable insertion from a
perturbed observable configuration weight. -/
theorem obsConfigWeightTilde_union_right (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (Λ : Finset (Lattice D)) {I₁ I₂ Ω : Finset (Lattice D)}
    (hI₁ : I₁ ⊆ regionInterior R Λ) (hI₂ : I₂ ⊆ regionInterior R Λ)
    (hsep : ¬ IsRConnectedSets R (I₁ ∪ Ω ∪ X) I₂) (O : LocalAlg Ω q) :
    obsConfigWeightTilde R h v β W Λ (I₁ ∪ I₂) Ω (Finset.union_subset hI₁ hI₂) O =
      obsConfigWeightTilde R h v β W Λ I₁ Ω hI₁ O * configWeight R h v β Λ I₂ hI₂ := by
  have hsplit := lem_LPPL_split_two_clusters R h v β W Λ hI₁ hI₂ (by simpa using hsep)
    O (1 : LocalAlg ∅ q)
  rw [map_one, mul_one, ← configWeight_def,
    obsConfigWeightTilde_inclusion_eq R h v β W Λ (I₁ ∪ I₂) (Finset.union_empty Ω).symm] at hsplit
  exact hsplit

/-- Splitting a perturbed observable configuration weight along a supercluster `S₁` containing
both `Ω` and `X`. -/
theorem obsConfigWeightTilde_split_supercluster (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (Λ : Finset (Lattice D)) {I Ω S S₁ : Finset (Lattice D)}
    (hI : I ⊆ regionInterior R Λ) (hIS : I ⊆ S) (hΩS₁ : Ω ⊆ S₁) (hXS₁ : X ⊆ S₁)
    (hsep : ¬ IsRConnectedSets R S₁ (S \ S₁)) (O : LocalAlg Ω q) :
    obsConfigWeightTilde R h v β W Λ I Ω hI O =
      obsConfigWeightTilde R h v β W Λ (I ∩ S₁) Ω (Finset.inter_subset_left.trans hI) O *
        configWeight R h v β Λ (I \ S₁) (Finset.sdiff_subset.trans hI) := by
  rw [obsConfigWeightTilde_congr_I R h v β W Λ (inter_union_sdiff_eq I S₁).symm hI
    (Finset.union_subset (Finset.inter_subset_left.trans hI) (Finset.sdiff_subset.trans hI)) O]
  exact obsConfigWeightTilde_union_right R h v β W Λ (Finset.inter_subset_left.trans hI)
    (Finset.sdiff_subset.trans hI)
    (not_isRConnectedSets_mono
      (Finset.union_subset (Finset.union_subset Finset.inter_subset_right hΩS₁) hXS₁)
      (Finset.sdiff_subset_sdiff hIS Subset.rfl) hsep) O

/-- Splitting a perturbed configuration weight along a supercluster `S₁` containing `X`. -/
theorem configWeightTilde_split_supercluster (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (Λ : Finset (Lattice D)) {I S S₁ : Finset (Lattice D)}
    (hI : I ⊆ regionInterior R Λ) (hIS : I ⊆ S) (hXS₁ : X ⊆ S₁)
    (hsep : ¬ IsRConnectedSets R S₁ (S \ S₁)) :
    configWeightTilde R h v β W Λ I hI =
      configWeightTilde R h v β W Λ (I ∩ S₁) (Finset.inter_subset_left.trans hI) *
        configWeight R h v β Λ (I \ S₁) (Finset.sdiff_subset.trans hI) :=
  obsConfigWeightTilde_split_supercluster R h v β W Λ hI hIS (Finset.empty_subset _) hXS₁ hsep 1

end PerturbedClusterSplitting

/-! ### 3. LPPL Swapping Cancellation Theorem (`sec:proof-LPPL`) -/

section LPPLSwappingTrick

variable {D q : ℕ}

private lemma localAlg_empty_eq_smul_one (A : LocalAlg (D := D) ∅ q) :
    ∃ c : ℂ, A = c • (1 : LocalAlg (D := D) ∅ q) := by
  let σ₀ : (∅ : Finset (Lattice D)) → Fin q := fun x ↦ absurd x.2 (Finset.notMem_empty _)
  refine ⟨A σ₀ σ₀, ?_⟩
  ext σ τ
  have hσ : σ = σ₀ := funext fun x ↦ absurd x.2 (Finset.notMem_empty _)
  have hτ : τ = σ₀ := funext fun x ↦ absurd x.2 (Finset.notMem_empty _)
  subst hσ; subst hτ; simp

/-- LPPL swapping cancellation theorem (`sec:proof-LPPL`): summing over configuration pairs `(I, J)`
for which `X` and `Y` do not belong to the same supercluster of `I ∪ J ∪ X ∪ Y`, the unperturbed-`B`
/ perturbed-`1` product equals the perturbed-`B` / unperturbed-`1` product. -/
theorem thm_LPPL_swap_cancel (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ X Y : Finset (Lattice D)) (hXconn : IsRConnected R X) (hYconn : IsRConnected R Y)
    (W : LocalAlg X q) (B : LocalAlg Y q) :
    ∑ p ∈ ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
        (fun p ↦ ¬ InSameSupercluster R (p.1.1 ∪ p.2.1 ∪ X ∪ Y) X Y),
        obsConfigWeight R h v β Λ p.1.1 Y (Finset.mem_powerset.mp p.1.2) B *
          configWeightTilde R h v β W Λ p.2.1 (Finset.mem_powerset.mp p.2.2) =
      ∑ p ∈ ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
          (fun p ↦ ¬ InSameSupercluster R (p.1.1 ∪ p.2.1 ∪ X ∪ Y) X Y),
          obsConfigWeightTilde R h v β W Λ p.1.1 Y (Finset.mem_powerset.mp p.1.2) B *
            configWeight R h v β Λ p.2.1 (Finset.mem_powerset.mp p.2.2) := by
  by_cases hY : Y.Nonempty
  · by_cases hX : X.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hX
      set P := (regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach
      set F := P.filter (fun p ↦ ¬ InSameSupercluster R (p.1.1 ∪ p.2.1 ∪ X ∪ Y) X Y)
      let swapFun :
          {I // I ∈ (regionInterior R Λ).powerset} × {J // J ∈ (regionInterior R Λ).powerset} →
          {I // I ∈ (regionInterior R Λ).powerset} × {J // J ∈ (regionInterior R Λ).powerset} :=
        fun p ↦
          let S₁ := rConnComponent R (p.1.1 ∪ p.2.1 ∪ X ∪ Y) x₀
          (⟨(p.2.1 ∩ S₁) ∪ (p.1.1 \ S₁), Finset.mem_powerset.mpr
              (Finset.union_subset (Finset.inter_subset_left.trans (Finset.mem_powerset.mp p.2.2))
                (Finset.sdiff_subset.trans (Finset.mem_powerset.mp p.1.2)))⟩,
           ⟨(p.1.1 ∩ S₁) ∪ (p.2.1 \ S₁), Finset.mem_powerset.mpr
              (Finset.union_subset (Finset.inter_subset_left.trans (Finset.mem_powerset.mp p.1.2))
                (Finset.sdiff_subset.trans (Finset.mem_powerset.mp p.2.2)))⟩)
      have hunion : ∀ p, (swapFun p).1.1 ∪ (swapFun p).2.1 = p.1.1 ∪ p.2.1 := fun p ↦ by
        ext z; simp only [swapFun, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hmem : ∀ p ∈ F, swapFun p ∈ F := fun p hp ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
          Finset.mem_attach _ _⟩, ?_⟩
        rw [hunion p]; exact (Finset.mem_filter.mp hp).2
      have hinv : ∀ p ∈ F, swapFun (swapFun p) = p := fun p _ ↦ by
        have hS₁ : rConnComponent R ((swapFun p).1.1 ∪ (swapFun p).2.1 ∪ X ∪ Y) x₀ =
            rConnComponent R (p.1.1 ∪ p.2.1 ∪ X ∪ Y) x₀ := by rw [hunion p]
        apply Prod.ext <;> apply Subtype.ext <;> ext z <;>
          simp only [swapFun, hS₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] <;> tauto
      refine Finset.sum_bij' (fun p _ ↦ swapFun p) (fun p _ ↦ swapFun p) hmem hmem hinv hinv ?_
      intro p hp
      set I := p.1.1; set J := p.2.1
      have hI : I ⊆ regionInterior R Λ := Finset.mem_powerset.mp p.1.2
      have hJ : J ⊆ regionInterior R Λ := Finset.mem_powerset.mp p.2.2
      set S := I ∪ J ∪ X ∪ Y; set S₁ := rConnComponent R S x₀
      have hIS : I ⊆ S :=
        Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have hJS : J ⊆ S :=
        Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have hXS : X ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
      have hXS₁ : X ⊆ S₁ := rConnComponent_subset_of_isRConnected hXS hXconn hx₀
      have hYS₁ : Y ⊆ S \ S₁ := subset_sdiff_rConnComponent_of_not_inSameSupercluster hXS
        Finset.subset_union_right hXconn hYconn hx₀ (Finset.mem_filter.mp hp).2
      have hsep : ¬ IsRConnectedSets R S₁ (S \ S₁) :=
        not_isRConnectedSets_rConnComponent_sdiff R S x₀
      have hI_split :
          obsConfigWeight R h v β Λ I Y hI B =
            obsConfigWeight R h v β Λ (I \ S₁) Y (Finset.sdiff_subset.trans hI) B *
              configWeight R h v β Λ (I ∩ S₁) (Finset.inter_subset_left.trans hI) := by
        rw [obsConfigWeight_congr_I R h v β Λ
          ((inter_union_sdiff_eq I S₁).symm.trans (Finset.union_comm _ _)) hI
          (Finset.union_subset (Finset.sdiff_subset.trans hI)
            (Finset.inter_subset_left.trans hI)) B]
        exact obsConfigWeight_union_right R h v β Λ (Finset.sdiff_subset.trans hI)
          (Finset.inter_subset_left.trans hI)
          (not_isRConnectedSets_mono
            (Finset.union_subset (Finset.sdiff_subset_sdiff hIS Subset.rfl) hYS₁)
            Finset.inter_subset_right (isRConnectedSets_comm.not.mp hsep)) B
      have hI'_split :
          obsConfigWeightTilde R h v β W Λ ((J ∩ S₁) ∪ (I \ S₁)) Y
              (Finset.union_subset (Finset.inter_subset_left.trans hJ)
                (Finset.sdiff_subset.trans hI)) B =
            configWeightTilde R h v β W Λ (J ∩ S₁) (Finset.inter_subset_left.trans hJ) *
              obsConfigWeight R h v β Λ (I \ S₁) Y (Finset.sdiff_subset.trans hI) B := by
        have hsp := lem_LPPL_split_two_clusters R h v β W Λ
          (Finset.inter_subset_left.trans hJ) (Finset.sdiff_subset.trans hI) (Ω₁ := ∅) (Ω₂ := Y)
          (not_isRConnectedSets_mono
            (Finset.union_subset
              (Finset.union_subset Finset.inter_subset_right (Finset.empty_subset _)) hXS₁)
            (Finset.union_subset (Finset.sdiff_subset_sdiff hIS Subset.rfl) hYS₁) hsep)
          (1 : LocalAlg ∅ q) B
        rw [map_one, one_mul, ← configWeightTilde_def,
          obsConfigWeightTilde_inclusion_eq R h v β W Λ ((J ∩ S₁) ∪ (I \ S₁))
            (Finset.empty_union Y).symm] at hsp
        exact hsp
      have hJ'_split :
          configWeight R h v β Λ ((I ∩ S₁) ∪ (J \ S₁))
              (Finset.union_subset (Finset.inter_subset_left.trans hI)
                (Finset.sdiff_subset.trans hJ)) =
            configWeight R h v β Λ (I ∩ S₁) (Finset.inter_subset_left.trans hI) *
              configWeight R h v β Λ (J \ S₁) (Finset.sdiff_subset.trans hJ) := by
        simpa only [← configWeight_def] using
          obsConfigWeight_union_right R h v β Λ (Finset.inter_subset_left.trans hI)
            (Finset.sdiff_subset.trans hJ)
            (not_isRConnectedSets_mono
              (Finset.union_subset Finset.inter_subset_right (Finset.empty_subset _))
              (Finset.sdiff_subset_sdiff hJS Subset.rfl) hsep) (1 : LocalAlg ∅ q)
      dsimp only [swapFun]
      rw [hI_split, configWeightTilde_split_supercluster R h v β W Λ hJ hJS hXS₁ hsep,
        hI'_split, hJ'_split]
      ring
    · obtain rfl : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX
      obtain ⟨y₀, hy₀⟩ := hY
      have hempty :
          (((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
            fun p ↦ ¬ InSameSupercluster R (p.1.1 ∪ p.2.1 ∪ ∅ ∪ Y) ∅ Y) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun p _ hnot ↦ hnot ?_
        set S := p.1.1 ∪ p.2.1 ∪ ∅ ∪ Y
        have hYS : Y ⊆ S := Finset.subset_union_right
        exact (inSameSupercluster_def R S ∅ Y).mpr
          ⟨rConnComponent R S y₀, mem_superclusters_iff.mpr ⟨y₀, hYS hy₀, rfl⟩,
            Finset.empty_subset _, rConnComponent_subset_of_isRConnected hYS hYconn hy₀⟩
      rw [hempty, Finset.sum_empty, Finset.sum_empty]
  · obtain rfl : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY
    obtain ⟨c, rfl⟩ := localAlg_empty_eq_smul_one B
    set F := ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
      (fun p ↦ ¬ InSameSupercluster R (p.1.1 ∪ p.2.1 ∪ X ∪ ∅) X ∅)
    have hswap : ∀ p ∈ F, (p.2, p.1) ∈ F := fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
        Finset.mem_attach _ _⟩, by
          simpa only [Finset.union_comm p.2.1 p.1.1] using (Finset.mem_filter.mp hp).2⟩
    refine Finset.sum_bij' (fun p _ ↦ (p.2, p.1)) (fun p _ ↦ (p.2, p.1)) hswap hswap
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun p _ ↦ ?_
    dsimp only
    rw [obsConfigWeight_smul, obsConfigWeightTilde_smul, ← configWeight_def,
      ← configWeightTilde_def]
    ring

end LPPLSwappingTrick

/-! ### 4. LPPL Supercluster Slice Resummation (`sec:proof-LPPL`) -/

section LPPLSuperclusterResummation

variable {D q : ℕ}

private lemma not_isRConnectedSets_of_subset_interior_sdiff_closure {R : ℕ}
    {Λ S₀ K : Finset (Lattice D)} (hK : K ⊆ regionInterior R (Λ \ regionClosure R Λ S₀)) :
    ¬ IsRConnectedSets R S₀ K := by
  rw [isRConnectedSets_def]
  rintro ⟨y, hy, x, hx, hyx⟩
  exact (mem_regionInterior_sdiff_closure_iff.mp (hK hx)).2
    ((isRConnectedSets_def _ _ _).mpr
      ⟨x, Finset.mem_singleton_self x, y, hy, isRConnectedPair_symm hyx⟩)

private lemma union_sdiff_eq_right_of_interior_sdiff {R : ℕ} {Λ S₀ A K : Finset (Lattice D)}
    (hA : A ⊆ S₀) (hK : K ⊆ regionInterior R (Λ \ regionClosure R Λ S₀)) :
    (A ∪ K) \ S₀ = K := by
  have hKd : Disjoint K S₀ :=
    (not_isRConnectedSets_disjoint (not_isRConnectedSets_of_subset_interior_sdiff_closure hK)).symm
  rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hA, Finset.empty_union,
    Finset.sdiff_eq_self_of_disjoint hKd]

private lemma mem_superclusterSlice_inter_fst {R : ℕ} {Λ U I₀ J₀ : Finset (Lattice D)}
    {p : Finset (Lattice D) × Finset (Lattice D)} (hp : p ∈ superclusterSlice R Λ U I₀ J₀) :
    p.1 ∩ (I₀ ∪ J₀ ∪ U) = I₀ :=
  (Finset.mem_filter.mp (superclusterSlice_def R Λ U I₀ J₀ ▸ hp)).2.2.1

private lemma mem_superclusterSlice_inter_snd {R : ℕ} {Λ U I₀ J₀ : Finset (Lattice D)}
    {p : Finset (Lattice D) × Finset (Lattice D)} (hp : p ∈ superclusterSlice R Λ U I₀ J₀) :
    p.2 ∩ (I₀ ∪ J₀ ∪ U) = J₀ :=
  (Finset.mem_filter.mp (superclusterSlice_def R Λ U I₀ J₀ ▸ hp)).2.2.2

private lemma obsConfigWeight_factor_sdiff (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {Λ S₀ Ω A I : Finset (Lattice D)} (hA : A ⊆ regionInterior R Λ) (hAS₀ : A ⊆ S₀)
    (hΩS₀ : Ω ⊆ S₀) (hI : I ⊆ regionInterior R Λ) (hIint : I ∩ S₀ = A)
    (hI' : I \ S₀ ⊆ regionInterior R (Λ \ regionClosure R Λ S₀)) (O : LocalAlg Ω q) :
    obsConfigWeight R h v β Λ I Ω hI O =
      obsConfigWeight R h v β Λ A Ω hA O *
        configWeight R h v β (Λ \ regionClosure R Λ S₀) (I \ S₀) hI' := by
  have hsubΛ : regionInterior R (Λ \ regionClosure R Λ S₀) ⊆ regionInterior R Λ :=
    regionInterior_mono R Finset.sdiff_subset
  have hIeq : I = A ∪ (I \ S₀) :=
    (inter_union_sdiff_eq I S₀).symm.trans (congrArg (· ∪ (I \ S₀)) hIint)
  have hsep : ¬ IsRConnectedSets R (A ∪ Ω) (I \ S₀) :=
    not_isRConnectedSets_mono (Finset.union_subset hAS₀ hΩS₀) Subset.rfl
      (not_isRConnectedSets_of_subset_interior_sdiff_closure hI')
  rw [obsConfigWeight_congr_I R h v β Λ hIeq hI (Finset.union_subset hA (hI'.trans hsubΛ)),
    obsConfigWeight_union_right R h v β Λ hA (hI'.trans hsubΛ) hsep O,
    configWeight_eq_of_subset_interior R h v β (hI'.trans hsubΛ) hI']

private lemma obsConfigWeightTilde_factor_sdiff (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    {Λ S₀ Ω A I : Finset (Lattice D)} (hA : A ⊆ regionInterior R Λ) (hAS₀ : A ⊆ S₀)
    (hΩS₀ : Ω ⊆ S₀) (hXS₀ : X ⊆ S₀) (hI : I ⊆ regionInterior R Λ) (hIint : I ∩ S₀ = A)
    (hI' : I \ S₀ ⊆ regionInterior R (Λ \ regionClosure R Λ S₀)) (O : LocalAlg Ω q) :
    obsConfigWeightTilde R h v β W Λ I Ω hI O =
      obsConfigWeightTilde R h v β W Λ A Ω hA O *
        configWeight R h v β (Λ \ regionClosure R Λ S₀) (I \ S₀) hI' := by
  have hsubΛ : regionInterior R (Λ \ regionClosure R Λ S₀) ⊆ regionInterior R Λ :=
    regionInterior_mono R Finset.sdiff_subset
  have hIeq : I = A ∪ (I \ S₀) :=
    (inter_union_sdiff_eq I S₀).symm.trans (congrArg (· ∪ (I \ S₀)) hIint)
  have hsep : ¬ IsRConnectedSets R (A ∪ Ω ∪ X) (I \ S₀) :=
    not_isRConnectedSets_mono (Finset.union_subset (Finset.union_subset hAS₀ hΩS₀) hXS₀) Subset.rfl
      (not_isRConnectedSets_of_subset_interior_sdiff_closure hI')
  rw [obsConfigWeightTilde_congr_I R h v β W Λ hIeq hI (Finset.union_subset hA (hI'.trans hsubΛ)),
    obsConfigWeightTilde_union_right R h v β W Λ hA (hI'.trans hsubΛ) hsep O,
    configWeight_eq_of_subset_interior R h v β (hI'.trans hsubΛ) hI']

private lemma sum_superclusterSlice_factor [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ U I₀ J₀ : Finset (Lattice D))
    (hI₀ : I₀ ⊆ regionInterior R Λ) (hJ₀ : J₀ ⊆ regionInterior R Λ)
    (hS₀ne : (I₀ ∪ J₀ ∪ U).Nonempty) (hS₀conn : IsRConnected R (I₀ ∪ J₀ ∪ U))
    (f₁ f₂ : (K : Finset (Lattice D)) → K ⊆ regionInterior R Λ → ℂ)
    (hf₁ : ∀ (I : Finset (Lattice D)) (hI : I ⊆ regionInterior R Λ),
      I ∩ (I₀ ∪ J₀ ∪ U) = I₀ →
      ∀ (hI' : I \ (I₀ ∪ J₀ ∪ U) ⊆ regionInterior R (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ U))),
      f₁ I hI = f₁ I₀ hI₀ *
        configWeight R h v β (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ U)) (I \ (I₀ ∪ J₀ ∪ U)) hI')
    (hf₂ : ∀ (J : Finset (Lattice D)) (hJ : J ⊆ regionInterior R Λ),
      J ∩ (I₀ ∪ J₀ ∪ U) = J₀ →
      ∀ (hJ' : J \ (I₀ ∪ J₀ ∪ U) ⊆ regionInterior R (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ U))),
      f₂ J hJ = f₂ J₀ hJ₀ *
        configWeight R h v β (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ U)) (J \ (I₀ ∪ J₀ ∪ U)) hJ') :
    ∑ p ∈ (superclusterSlice R Λ U I₀ J₀).attach,
        f₁ p.1.1 (mem_superclusterSlice_fst_subset p.2) *
          f₂ p.1.2 (mem_superclusterSlice_snd_subset p.2) =
      f₁ I₀ hI₀ * f₂ J₀ hJ₀ *
        (Z R h v (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ U)) β /
          Z0 h (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ U)) β) ^ 2 := by
  set S₀ := I₀ ∪ J₀ ∪ U
  set Λ' := Λ \ regionClosure R Λ S₀
  have hI₀S₀ : I₀ ⊆ S₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have hJ₀S₀ : J₀ ⊆ S₀ := Finset.subset_union_right.trans Finset.subset_union_left
  have hmem_sdiff : ∀ p : {p // p ∈ superclusterSlice R Λ U I₀ J₀},
      p.1.1 \ S₀ ⊆ regionInterior R Λ' ∧ p.1.2 \ S₀ ⊆ regionInterior R Λ' := fun p ↦ by
    obtain ⟨I', J', hI', hJ', hIeq, hJeq⟩ :=
      (mem_superclusterSlice_iff hI₀ hJ₀ hS₀ne hS₀conn).mp p.2
    exact ⟨(hIeq.symm ▸ union_sdiff_eq_right_of_interior_sdiff hI₀S₀ hI').symm ▸ hI',
      (hJeq.symm ▸ union_sdiff_eq_right_of_interior_sdiff hJ₀S₀ hJ').symm ▸ hJ'⟩
  have hbij :
      ∑ p ∈ (superclusterSlice R Λ U I₀ J₀).attach,
          f₁ p.1.1 (mem_superclusterSlice_fst_subset p.2) *
            f₂ p.1.2 (mem_superclusterSlice_snd_subset p.2) =
        ∑ r ∈ (regionInterior R Λ').powerset.attach ×ˢ (regionInterior R Λ').powerset.attach,
          (f₁ I₀ hI₀ * f₂ J₀ hJ₀) *
            (configWeight R h v β Λ' r.1.1 (Finset.mem_powerset.mp r.1.2) *
              configWeight R h v β Λ' r.2.1 (Finset.mem_powerset.mp r.2.2)) := by
    refine Finset.sum_bij'
      (fun p _ ↦ (⟨p.1.1 \ S₀, Finset.mem_powerset.mpr (hmem_sdiff p).1⟩,
        ⟨p.1.2 \ S₀, Finset.mem_powerset.mpr (hmem_sdiff p).2⟩))
      (fun r _ ↦ ⟨(I₀ ∪ r.1.1, J₀ ∪ r.2.1),
        (mem_superclusterSlice_iff hI₀ hJ₀ hS₀ne hS₀conn).mpr
          ⟨r.1.1, r.2.1, Finset.mem_powerset.mp r.1.2, Finset.mem_powerset.mp r.2.2, rfl, rfl⟩⟩)
      (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩)
      (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
    · intro p _; apply Subtype.ext; apply Prod.ext <;> dsimp only
      · exact (congrArg (· ∪ (p.1.1 \ S₀)) (mem_superclusterSlice_inter_fst p.2).symm).trans
          (inter_union_sdiff_eq p.1.1 S₀)
      · exact (congrArg (· ∪ (p.1.2 \ S₀)) (mem_superclusterSlice_inter_snd p.2).symm).trans
          (inter_union_sdiff_eq p.1.2 S₀)
    · intro r _; apply Prod.ext <;> apply Subtype.ext <;> dsimp only
      · exact union_sdiff_eq_right_of_interior_sdiff hI₀S₀ (Finset.mem_powerset.mp r.1.2)
      · exact union_sdiff_eq_right_of_interior_sdiff hJ₀S₀ (Finset.mem_powerset.mp r.2.2)
    · intro p _
      rw [hf₁ p.1.1 (mem_superclusterSlice_fst_subset p.2) (mem_superclusterSlice_inter_fst p.2)
          (hmem_sdiff p).1,
        hf₂ p.1.2 (mem_superclusterSlice_snd_subset p.2) (mem_superclusterSlice_inter_snd p.2)
          (hmem_sdiff p).2]
      dsimp only; ring
  have hprod :
      (∑ x ∈ (regionInterior R Λ').powerset.attach,
          configWeight R h v β Λ' x.1 (Finset.mem_powerset.mp x.2)) *
        (∑ y ∈ (regionInterior R Λ').powerset.attach,
          configWeight R h v β Λ' y.1 (Finset.mem_powerset.mp y.2)) =
      ∑ r ∈ (regionInterior R Λ').powerset.attach ×ˢ (regionInterior R Λ').powerset.attach,
        configWeight R h v β Λ' r.1.1 (Finset.mem_powerset.mp r.1.2) *
          configWeight R h v β Λ' r.2.1 (Finset.mem_powerset.mp r.2.2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hbij, ← Finset.mul_sum, ← hprod, sum_configWeight_eq_Z_div_Z0 R h hh v β Λ', ← sq]

/-- First LPPL supercluster slice resummation identity (`sec:proof-LPPL`): summing
`obsConfigWeight ... I Y B * configWeightTilde ... W Λ J` over a supercluster slice factors out
`(Z_{Λ \ \overline{S₀}} / Z^0_{Λ \ \overline{S₀}})^2`. -/
theorem lem_LPPL_superclust_first [NeZero q] (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ X Y I₀ J₀ : Finset (Lattice D))
    (hI₀ : I₀ ⊆ regionInterior R Λ) (hJ₀ : J₀ ⊆ regionInterior R Λ)
    (hS₀ne : (I₀ ∪ J₀ ∪ (X ∪ Y)).Nonempty) (hS₀conn : IsRConnected R (I₀ ∪ J₀ ∪ (X ∪ Y)))
    (W : LocalAlg X q) (B : LocalAlg Y q) :
    ∑ p ∈ (superclusterSlice R Λ (X ∪ Y) I₀ J₀).attach,
        obsConfigWeight R h v β Λ p.1.1 Y (mem_superclusterSlice_fst_subset p.2) B *
          configWeightTilde R h v β W Λ p.1.2 (mem_superclusterSlice_snd_subset p.2) =
      obsConfigWeight R h v β Λ I₀ Y hI₀ B *
        configWeightTilde R h v β W Λ J₀ hJ₀ *
        (Z R h v (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ (X ∪ Y))) β /
          Z0 h (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ (X ∪ Y))) β) ^ 2 :=
  sum_superclusterSlice_factor R h hh v β Λ (X ∪ Y) I₀ J₀ hI₀ hJ₀ hS₀ne hS₀conn
    (fun I hI ↦ obsConfigWeight R h v β Λ I Y hI B)
    (fun J hJ ↦ configWeightTilde R h v β W Λ J hJ)
    (fun _ hI hIint hI' ↦ obsConfigWeight_factor_sdiff R h v β hI₀
      (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_right) hI hIint hI' B)
    (fun _ hJ hJint hJ' ↦ by
      simpa only [← configWeightTilde_def] using
        obsConfigWeightTilde_factor_sdiff R h v β W hJ₀
          (Finset.subset_union_right.trans Finset.subset_union_left) (Finset.empty_subset _)
          (Finset.subset_union_left.trans Finset.subset_union_right) hJ hJint hJ'
          (1 : LocalAlg ∅ q))

/-- Second LPPL supercluster slice resummation identity (`sec:proof-LPPL`): summing
`obsConfigWeightTilde ... W Λ I Y B * configWeight ... J` over a supercluster slice factors out
`(Z_{Λ \ \overline{S₀}} / Z^0_{Λ \ \overline{S₀}})^2`. -/
theorem lem_LPPL_superclust_second [NeZero q] (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ X Y I₀ J₀ : Finset (Lattice D))
    (hI₀ : I₀ ⊆ regionInterior R Λ) (hJ₀ : J₀ ⊆ regionInterior R Λ)
    (hS₀ne : (I₀ ∪ J₀ ∪ (X ∪ Y)).Nonempty) (hS₀conn : IsRConnected R (I₀ ∪ J₀ ∪ (X ∪ Y)))
    (W : LocalAlg X q) (B : LocalAlg Y q) :
    ∑ p ∈ (superclusterSlice R Λ (X ∪ Y) I₀ J₀).attach,
        obsConfigWeightTilde R h v β W Λ p.1.1 Y (mem_superclusterSlice_fst_subset p.2) B *
          configWeight R h v β Λ p.1.2 (mem_superclusterSlice_snd_subset p.2) =
      obsConfigWeightTilde R h v β W Λ I₀ Y hI₀ B *
        configWeight R h v β Λ J₀ hJ₀ *
        (Z R h v (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ (X ∪ Y))) β /
          Z0 h (Λ \ regionClosure R Λ (I₀ ∪ J₀ ∪ (X ∪ Y))) β) ^ 2 :=
  sum_superclusterSlice_factor R h hh v β Λ (X ∪ Y) I₀ J₀ hI₀ hJ₀ hS₀ne hS₀conn
    (fun I hI ↦ obsConfigWeightTilde R h v β W Λ I Y hI B)
    (fun J hJ ↦ configWeight R h v β Λ J hJ)
    (fun _ hI hIint hI' ↦ obsConfigWeightTilde_factor_sdiff R h v β W hI₀
      (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_right)
      (Finset.subset_union_left.trans Finset.subset_union_right) hI hIint hI' B)
    (fun _ hJ hJint hJ' ↦ by
      simpa only [← configWeight_def] using
        obsConfigWeight_factor_sdiff R h v β hJ₀
          (Finset.subset_union_right.trans Finset.subset_union_left) (Finset.empty_subset _)
          hJ hJint hJ' (1 : LocalAlg ∅ q))

end LPPLSuperclusterResummation

/-! ### 5. LPPL Locality Theorem and Constructive Constants (`thm:LPPL`) -/

section LPPLMainTheorem

variable {D q : ℕ}

private lemma gibbsExp_sub_gibbsExp_tilde_eq_zero_of_X_empty [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (Λ : Finset (Lattice D)) (hX : (∅ : Finset (Lattice D)) ⊆ Λ)
    (W : LocalAlg (D := D) ∅ q) (hH : (H R h v Λ).IsHermitian)
    (hH_tilde : (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W).IsHermitian)
    (β : ℝ) (A : LocalAlg Λ q) :
    gibbsExp R h v Λ hH β A - gibbsExp_tilde R h v W Λ hX hH_tilde β A = 0 := by
  obtain ⟨c, rfl⟩ := localAlg_empty_eq_smul_one W
  set z : ℂ := -(β • c)
  have hexp_eq :
      NormedSpace.exp (-(β • (H R h v Λ + TauCeti.QuantumSpin.inclusion hX (c • 1)))) =
        NormedSpace.exp z • NormedSpace.exp (-(β • H R h v Λ)) := by
    have harg : -(β • (H R h v Λ + TauCeti.QuantumSpin.inclusion hX (c • 1))) =
        -(β • H R h v Λ) + z • (1 : LocalAlg Λ q) := by
      rw [map_smul, map_one, smul_add, neg_add, ← IsScalarTower.smul_assoc,
        ← neg_smul (β • c) (1 : LocalAlg Λ q)]
    have hcomm : Commute (-(β • H R h v Λ)) (z • (1 : LocalAlg Λ q)) :=
      (Commute.one_right _).smul_right z
    have hscalar : NormedSpace.exp (z • (1 : LocalAlg Λ q)) =
        NormedSpace.exp z • (1 : LocalAlg Λ q) := by
      rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm (𝕂 := ℂ),
        Algebra.algebraMap_eq_smul_one]
    rw [harg, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
        (by simp [NormedSpace.expSeries_radius_eq_top])
        (by simp [NormedSpace.expSeries_radius_eq_top]),
      hscalar, mul_smul_comm, Matrix.mul_one]
  have hexp_ne : NormedSpace.exp z ≠ 0 := by
    rw [← Complex.exp_eq_exp_ℂ]; exact Complex.exp_ne_zero z
  rw [gibbsExp_eq_trace_mul_div, gibbsExp_tilde_eq_trace_mul_div, Z_tilde_def, hexp_eq,
    mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← Z_def,
    mul_div_mul_left _ _ hexp_ne, sub_self]

private lemma gibbsExp_sub_gibbsExp_tilde_eq_zero_of_Y_empty [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ) (hh : ∀ x, (h x).IsHermitian)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (hv : ∀ x, (v x).IsHermitian)
    {X : Finset (Lattice D)} (W : LocalAlg X q) (hW : W.IsHermitian)
    (Λ : Finset (Lattice D)) (hX : X ⊆ Λ) (hY : (∅ : Finset (Lattice D)) ⊆ Λ)
    (hH : (H R h v Λ).IsHermitian)
    (hH_tilde : (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W).IsHermitian)
    (β : ℝ) (B : LocalAlg (D := D) ∅ q) :
    gibbsExp R h v Λ hH β (TauCeti.QuantumSpin.inclusion hY B) -
      gibbsExp_tilde R h v W Λ hX hH_tilde β (TauCeti.QuantumSpin.inclusion hY B) = 0 := by
  obtain ⟨c, rfl⟩ := localAlg_empty_eq_smul_one B
  rw [gibbsExp_eq_trace_mul_div, gibbsExp_tilde_eq_trace_mul_div, map_smul, map_one,
    smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, ← Z_def, ← Z_tilde_def,
    mul_div_cancel_right₀ c (Z_ne_zero hh hv Λ β),
    mul_div_cancel_right₀ c (Z_tilde_ne_zero hh hv hW hX β), sub_self]

private lemma norm_obsConfigWeight_le [NeZero q] {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {β a : ℝ} {I Ω Λ : Finset (Lattice D)}
    (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hh : ∀ z, IsGappedOnSite (h z)) (hfb : IsRelFormBounded R h v a)
    (hI : I ⊆ regionInterior R Λ) (O : LocalAlg Ω q) :
    ‖obsConfigWeight R h v β Λ I Ω hI O‖ ≤
      ‖O‖ * (2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) ^ #I := by
  rw [obsConfigWeight_def]; exact norm_trace_mul_T_op_div_Z0_le hβ ha0 ha1 hh hfb hI O

private lemma norm_configWeight_le [NeZero q] {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {β a : ℝ} {I Λ : Finset (Lattice D)}
    (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hh : ∀ z, IsGappedOnSite (h z)) (hfb : IsRelFormBounded R h v a)
    (hI : I ⊆ regionInterior R Λ) :
    ‖configWeight R h v β Λ I hI‖ ≤ (2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) ^ #I := by
  have : Nonempty ((∅ : Finset (Lattice D)) → Fin q) :=
    ⟨fun x ↦ absurd x.2 (Finset.notMem_empty _)⟩
  rw [configWeight_def]
  simpa only [norm_one, one_mul] using
    norm_obsConfigWeight_le hβ ha0 ha1 hh hfb hI (1 : LocalAlg ∅ q)

private lemma norm_obsConfigWeightTilde_le [NeZero q] {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {β a : ℝ} {X I Ω Λ : Finset (Lattice D)} (W : LocalAlg X q)
    (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hh : ∀ z, IsGappedOnSite (h z)) (hfb : IsRelFormBounded R h v a)
    (hW : W.IsHermitian) (hI : I ⊆ regionInterior R Λ) (O : LocalAlg Ω q) :
    ‖obsConfigWeightTilde R h v β W Λ I Ω hI O‖ ≤
      ‖O‖ * Real.exp (2 * β * ‖W‖) * (q : ℝ) ^ #X *
        (2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) ^ #I := by
  rw [obsConfigWeightTilde_def]
  exact norm_trace_mul_T_tilde_op_div_Z0_tilde_le W hβ ha0 ha1 hh hfb hW hI O

private lemma norm_configWeightTilde_le [NeZero q] {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {β a : ℝ} {X I Λ : Finset (Lattice D)} (W : LocalAlg X q)
    (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hh : ∀ z, IsGappedOnSite (h z)) (hfb : IsRelFormBounded R h v a)
    (hW : W.IsHermitian) (hI : I ⊆ regionInterior R Λ) :
    ‖configWeightTilde R h v β W Λ I hI‖ ≤
      Real.exp (2 * β * ‖W‖) * (q : ℝ) ^ #X *
        (2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) ^ #I := by
  have : Nonempty ((∅ : Finset (Lattice D)) → Fin q) :=
    ⟨fun x ↦ absurd x.2 (Finset.notMem_empty _)⟩
  rw [configWeightTilde_def]
  simpa only [norm_one, one_mul] using
    norm_obsConfigWeightTilde_le W hβ ha0 ha1 hh hfb hW hI (1 : LocalAlg ∅ q)

private lemma sum_sameSupercluster_eq_sum_slices (R : ℕ) [DecidablePred (IsRConnected (D := D) R)]
    {Λ X Y : Finset (Lattice D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (hXconn : IsRConnected R X) {x₀ : Lattice D} (hx₀ : x₀ ∈ X)
    (g : (I J : Finset (Lattice D)) → I ⊆ regionInterior R Λ → J ⊆ regionInterior R Λ → ℂ) :
    ∑ u ∈ ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
        (fun u ↦ InSameSupercluster R (u.1.1 ∪ u.2.1 ∪ X ∪ Y) X Y),
        g u.1.1 u.2.1 (Finset.mem_powerset.mp u.1.2) (Finset.mem_powerset.mp u.2.2) =
      ∑ S₀ ∈ Λ.powerset.filter (fun S₀ ↦ x₀ ∈ S₀ ∧ IsRConnected R S₀ ∧ X ⊆ S₀ ∧ Y ⊆ S₀),
        ∑ s ∈ (((regionInterior R Λ).powerset ×ˢ (regionInterior R Λ).powerset).filter
            (fun s ↦ s.1 ∪ s.2 ∪ (X ∪ Y) = S₀)).attach,
          ∑ w ∈ (superclusterSlice R Λ (X ∪ Y) s.1.1 s.1.2).attach,
            g w.1.1 w.1.2 (mem_superclusterSlice_fst_subset w.2)
              (mem_superclusterSlice_snd_subset w.2) := by
  set P_same :=
    ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
      fun u ↦ InSameSupercluster R (u.1.1 ∪ u.2.1 ∪ X ∪ Y) X Y
  set 𝒮 := Λ.powerset.filter fun S₀ ↦ x₀ ∈ S₀ ∧ IsRConnected R S₀ ∧ X ⊆ S₀ ∧ Y ⊆ S₀
  let ℐ : Finset (Lattice D) → Finset (Finset (Lattice D) × Finset (Lattice D)) := fun S₀ ↦
    ((regionInterior R Λ).powerset ×ˢ (regionInterior R Λ).powerset).filter fun s ↦
      s.1 ∪ s.2 ∪ (X ∪ Y) = S₀
  have hmaps₁ : ∀ u ∈ P_same, rConnComponent R (u.1.1 ∪ u.2.1 ∪ (X ∪ Y)) x₀ ∈ 𝒮 := by
    intro u hu
    set U₀ := u.1.1 ∪ u.2.1 ∪ (X ∪ Y); set S₀ := rConnComponent R U₀ x₀
    have hU₀Λ : U₀ ⊆ Λ := Finset.union_subset
      (Finset.union_subset ((Finset.mem_powerset.mp u.1.2).trans (regionInterior_subset R Λ))
        ((Finset.mem_powerset.mp u.2.2).trans (regionInterior_subset R Λ)))
      (Finset.union_subset hX hY)
    have hXS₀ : X ⊆ S₀ := rConnComponent_subset_of_isRConnected
      (Finset.subset_union_left.trans Finset.subset_union_right) hXconn hx₀
    have hsame : InSameSupercluster R U₀ X Y := by
      simpa only [U₀, Finset.union_assoc] using (Finset.mem_filter.mp hu).2
    obtain ⟨C, hCmem, hXC, hYC⟩ := (inSameSupercluster_def R U₀ X Y).mp hsame
    obtain ⟨z, _, rfl⟩ := mem_superclusters_iff.mp hCmem
    have hYS₀ : Y ⊆ S₀ := by rwa [← rConnComponent_eq_of_mem (hXC hx₀)] at hYC
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((rConnComponent_subset R U₀ x₀).trans hU₀Λ), hXS₀ hx₀,
      isRConnected_rConnComponent R U₀ x₀, hXS₀, hYS₀⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps₁]
  refine Finset.sum_congr rfl fun S₀ hS₀ ↦ ?_
  obtain ⟨_, hx₀S₀, _, hXS₀, hYS₀⟩ := Finset.mem_filter.mp hS₀
  set F₁ := P_same.filter fun u ↦ rConnComponent R (u.1.1 ∪ u.2.1 ∪ (X ∪ Y)) x₀ = S₀
  have hmaps₂ : ∀ u ∈ F₁, (u.1.1 ∩ S₀, u.2.1 ∩ S₀) ∈ ℐ S₀ := by
    intro u hu
    obtain ⟨_, hcomp⟩ := Finset.mem_filter.mp hu
    have hS₀_sub : S₀ ⊆ u.1.1 ∪ u.2.1 ∪ (X ∪ Y) :=
      hcomp ▸ rConnComponent_subset R (u.1.1 ∪ u.2.1 ∪ (X ∪ Y)) x₀
    have hcov : (u.1.1 ∩ S₀) ∪ (u.2.1 ∩ S₀) ∪ (X ∪ Y) = S₀ := by
      ext y; simp only [Finset.mem_union, Finset.mem_inter]
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ((⟨_, hy⟩ | ⟨_, hy⟩) | (hy | hy))
        exacts [hy, hy, hXS₀ hy, hYS₀ hy]
      · have hyU := hS₀_sub hy
        simp only [Finset.mem_union] at hyU
        rcases hyU with (hyI | hyJ) | hyXY
        exacts [Or.inl (Or.inl ⟨hyI, hy⟩), Or.inl (Or.inr ⟨hyJ, hy⟩), Or.inr hyXY]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp u.1.2)),
       Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp u.2.2))⟩,
      hcov⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps₂, ← Finset.sum_attach (ℐ S₀)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcov : s.1.1 ∪ s.1.2 ∪ (X ∪ Y) = S₀ := (Finset.mem_filter.mp s.2).2
  refine Finset.sum_bij'
    (fun u hu ↦ ⟨(u.1.1, u.2.1), ?_⟩)
    (fun w _ ↦
      (⟨w.1.1, Finset.mem_powerset.mpr (mem_superclusterSlice_fst_subset w.2)⟩,
       ⟨w.1.2, Finset.mem_powerset.mpr (mem_superclusterSlice_snd_subset w.2)⟩))
    ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · obtain ⟨huF₁, hpair⟩ := Finset.mem_filter.mp hu
    obtain ⟨_, hcomp⟩ := Finset.mem_filter.mp huF₁
    have hx₀U : x₀ ∈ u.1.1 ∪ u.2.1 ∪ (X ∪ Y) :=
      Finset.mem_union_right _ (Finset.mem_union_left _ hx₀)
    have hIint : u.1.1 ∩ S₀ = s.1.1 := congrArg Prod.fst hpair
    have hJint : u.2.1 ∩ S₀ = s.1.2 := congrArg Prod.snd hpair
    rw [superclusterSlice_def]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨u.1.2, u.2.2⟩,
      hcov.symm ▸ mem_superclusters_iff.mpr ⟨x₀, hx₀U, hcomp⟩,
      by rw [hcov, hIint], by rw [hcov, hJint]⟩
  · intro _ _; exact Finset.mem_attach _ _
  · rintro ⟨p, hp⟩ _
    rw [superclusterSlice_def] at hp
    have hw' := (Finset.mem_filter.mp hp).2
    have hS₀mem : S₀ ∈ superclusters R (p.1 ∪ p.2 ∪ (X ∪ Y)) := by
      rw [← hcov]; exact hw'.1
    obtain ⟨z, _, hz⟩ := mem_superclusters_iff.mp hS₀mem
    have hcomp : rConnComponent R (p.1 ∪ p.2 ∪ (X ∪ Y)) x₀ = S₀ :=
      (rConnComponent_eq_of_mem (hz ▸ hx₀S₀)).trans hz
    have hsame : InSameSupercluster R (p.1 ∪ p.2 ∪ X ∪ Y) X Y := by
      rw [Finset.union_assoc]
      exact (inSameSupercluster_def _ _ _ _).mpr ⟨S₀, hS₀mem, hXS₀, hYS₀⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, hsame⟩, hcomp⟩,
      Prod.ext ((congrArg (p.1 ∩ ·) hcov.symm).trans hw'.2.1)
        ((congrArg (p.2 ∩ ·) hcov.symm).trans hw'.2.2)⟩

/-- Parametric LPPL bound for non-positive interactions `-v_x ≥ 0`: whenever `a ∈ (0, 1)` satisfies
the Kotecký–Preiss-type convergence condition `2 p (1 + p) C < 1` with
`p = 2 a q^{(2 R + 1)^D}` and `C = rConnCountConst D R`, the Gibbs expectation difference between
`H_Λ` and `H_Λ + W` decays exponentially in `setDist X Y`. -/
theorem thm_LPPL_of_nonpos [NeZero q] (R : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hrC : 2 * (2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) *
      (1 + 2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) * rConnCountConst D R < 1)
    (Λ : Finset (Lattice D))
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (hh : ∀ x, IsGappedOnSite (h x))
    (hv_nonpos : ∀ x, (-(v x)).PosSemidef)
    (hfb : IsRelFormBounded R h v a)
    (X : Finset (Lattice D)) (hX : X ⊆ Λ) (hXconn : IsRConnected R X)
    (W : LocalAlg X q) (hW : W.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β)
    (Y : Finset (Lattice D)) (hY : Y ⊆ Λ) (hYconn : IsRConnected R Y)
    (B : LocalAlg Y q) :
    let p := 2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)
    let θ := 2 * p * (1 + p) * rConnCountConst D R
    let C₁ := 2 / (1 - θ)
    let C₂ := Real.log ((q : ℝ) * ((1 + p) / (2 * p)))
    let ξ := (2 * (max R 1 : ℝ)) / (-Real.log θ)
    ‖gibbsExp R h v Λ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ) β
        (TauCeti.QuantumSpin.inclusion hY B) -
      gibbsExp_tilde R h v W Λ hX
        ((isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ).add
          (hW.isSelfAdjoint.map _).isHermitian) β
        (TauCeti.QuantumSpin.inclusion hY B)‖ ≤
      C₁ * ‖B‖ * Real.exp (2 * β * ‖W‖) * Real.exp (C₂ * ((#X + #Y : ℕ) : ℝ)) *
        Real.exp (-(setDist (X : Set (Lattice D)) (Y : Set (Lattice D)) : ℝ) / ξ) := by
  classical
  intro p θ C₁ C₂ ξ
  have hh_herm : ∀ x, (h x).IsHermitian := fun x ↦ (hh x).isHermitian
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hp_pos : 0 < p := mul_pos (mul_pos zero_lt_two ha0) (pow_pos (by positivity) _)
  have hC_ge1 : 1 ≤ rConnCountConst D R := one_le_rConnCountConst D R
  have hr_pos : 0 < 2 * p * (1 + p) := by positivity
  have h2p_lt1 : 2 * p < 1 := by nlinarith
  have hθ_pos : 0 < θ := mul_pos hr_pos (rConnCountConst_pos D R)
  have hC₁_pos : 0 < C₁ := div_pos zero_lt_two (sub_pos.mpr hrC)
  by_cases hXne : X.Nonempty
  · by_cases hYne : Y.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hXne
      set hH := isHermitian_H hh_herm hfb.isHermitian Λ
      set hH_tilde := hH.add (hW.isSelfAdjoint.map (TauCeti.QuantumSpin.inclusion hX)).isHermitian
      set r₁ : ℂ := Z0 h Λ β / Z R h v Λ β
      set r₂ : ℂ := Z0_tilde h W Λ hX β / Z_tilde R h v W Λ hX β
      set P := (regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach
      let diffW : (I J : Finset (Lattice D)) →
          I ⊆ regionInterior R Λ → J ⊆ regionInterior R Λ → ℂ :=
        fun I J hI hJ ↦
          obsConfigWeight R h v β Λ I Y hI B * configWeightTilde R h v β W Λ J hJ -
            obsConfigWeightTilde R h v β W Λ I Y hI B * configWeight R h v β Λ J hJ
      have hexp_diff :
          gibbsExp R h v Λ hH β (TauCeti.QuantumSpin.inclusion hY B) -
              gibbsExp_tilde R h v W Λ hX hH_tilde β (TauCeti.QuantumSpin.inclusion hY B) =
            (r₁ * r₂) * ∑ u ∈ P.filter (fun u ↦ InSameSupercluster R (u.1.1 ∪ u.2.1 ∪ X ∪ Y) X Y),
              diffW u.1.1 u.2.1 (Finset.mem_powerset.mp u.1.2) (Finset.mem_powerset.mp u.2.2) := by
        have hZ0 := Z0_ne_zero hh_herm Λ β
        have hZ := Z_ne_zero hh_herm hfb.isHermitian Λ β
        have hZ0t := Z0_tilde_ne_zero hh_herm hW hX β
        have hZt := Z_tilde_ne_zero hh_herm hfb.isHermitian hW hX β
        have hrat : ∀ N₁ N₂ : ℂ, N₁ / Z R h v Λ β - N₂ / Z_tilde R h v W Λ hX β =
            (r₁ * r₂) * ((N₁ / Z0 h Λ β) * (Z_tilde R h v W Λ hX β / Z0_tilde h W Λ hX β) -
              (N₂ / Z0_tilde h W Λ hX β) * (Z R h v Λ β / Z0 h Λ β)) := fun N₁ N₂ ↦ by
          dsimp only [r₁, r₂]; field_simp [hZ0, hZ, hZ0t, hZt]
        rw [gibbsExp_eq_trace_mul_div, gibbsExp_tilde_eq_trace_mul_div, hrat,
          ← sum_obsConfigWeight_eq_trace_div_Z0 R h hh_herm v β Λ Y hY B,
          ← sum_configWeightTilde_eq_Z_tilde_div_Z0_tilde R h hh_herm v β W Λ hX,
          ← sum_obsConfigWeightTilde_eq_trace_div_Z0_tilde R h hh_herm v β W Λ Y hX hY B,
          ← sum_configWeight_eq_Z_div_Z0 R h hh_herm v β Λ,
          Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product',
          ← Finset.sum_sub_distrib,
          ← Finset.sum_filter_add_sum_filter_not P
            (fun u ↦ InSameSupercluster R (u.1.1 ∪ u.2.1 ∪ X ∪ Y) X Y)]
        have hvanish :
            ∑ u ∈ P.filter (fun u ↦ ¬ InSameSupercluster R (u.1.1 ∪ u.2.1 ∪ X ∪ Y) X Y),
              diffW u.1.1 u.2.1 (Finset.mem_powerset.mp u.1.2)
                (Finset.mem_powerset.mp u.2.2) = 0 := by
          dsimp only [diffW]; rw [Finset.sum_sub_distrib, sub_eq_zero]
          exact thm_LPPL_swap_cancel R h v β Λ X Y hXconn hYconn W B
        dsimp only [diffW] at hvanish ⊢; rw [hvanish, add_zero]
      set 𝒮 := Λ.powerset.filter fun S₀ ↦ x₀ ∈ S₀ ∧ IsRConnected R S₀ ∧ X ⊆ S₀ ∧ Y ⊆ S₀
      let ℐ : Finset (Lattice D) → Finset (Finset (Lattice D) × Finset (Lattice D)) := fun S₀ ↦
        ((regionInterior R Λ).powerset ×ˢ (regionInterior R Λ).powerset).filter fun s ↦
          s.1 ∪ s.2 ∪ (X ∪ Y) = S₀
      have hstep1 :
          ‖gibbsExp R h v Λ hH β (TauCeti.QuantumSpin.inclusion hY B) -
              gibbsExp_tilde R h v W Λ hX hH_tilde β (TauCeti.QuantumSpin.inclusion hY B)‖ ≤
            ∑ S₀ ∈ 𝒮, ∑ s ∈ ℐ S₀,
              2 * ‖B‖ * Real.exp (2 * β * ‖W‖) * (q : ℝ) ^ #X * p ^ (#s.1 + #s.2) := by
        rw [hexp_diff, sum_sameSupercluster_eq_sum_slices R hX hY hXconn hx₀ diffW, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S₀ hS₀ ↦ ?_)
        obtain ⟨hS₀Λ_mem, hx₀S₀, hS₀conn, hXS₀, _⟩ := Finset.mem_filter.mp hS₀
        set zS₀ : ℂ := Z R h v (Λ \ regionClosure R Λ S₀) β /
          Z0 h (Λ \ regionClosure R Λ S₀) β
        have hresum : ∀ s ∈ (ℐ S₀).attach,
            ∑ w ∈ (superclusterSlice R Λ (X ∪ Y) s.1.1 s.1.2).attach,
              diffW w.1.1 w.1.2 (mem_superclusterSlice_fst_subset w.2)
                (mem_superclusterSlice_snd_subset w.2) =
              diffW s.1.1 s.1.2
                (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2).1).1)
                (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2).1).2) *
                zS₀ ^ 2 := by
          intro s _
          obtain ⟨hs_prod, hcov⟩ := Finset.mem_filter.mp s.2
          have hs1 := Finset.mem_powerset.mp (Finset.mem_product.mp hs_prod).1
          have hs2 := Finset.mem_powerset.mp (Finset.mem_product.mp hs_prod).2
          have hne : (s.1.1 ∪ s.1.2 ∪ (X ∪ Y)).Nonempty := hcov.symm ▸ ⟨x₀, hx₀S₀⟩
          have hconn : IsRConnected R (s.1.1 ∪ s.1.2 ∪ (X ∪ Y)) := hcov.symm ▸ hS₀conn
          have hΛ'eq : Λ \ regionClosure R Λ (s.1.1 ∪ s.1.2 ∪ (X ∪ Y)) =
              Λ \ regionClosure R Λ S₀ := by rw [hcov]
          dsimp only [diffW, zS₀]
          rw [Finset.sum_sub_distrib,
            lem_LPPL_superclust_first R h hh_herm v β Λ X Y s.1.1 s.1.2 hs1 hs2 hne hconn W B,
            lem_LPPL_superclust_second R h hh_herm v β Λ X Y s.1.1 s.1.2 hs1 hs2 hne hconn W B,
            hΛ'eq, ← sub_mul]
        rw [Finset.sum_congr rfl hresum, ← Finset.sum_mul, mul_comm _ (zS₀ ^ 2), ← mul_assoc]
        have hXS₀_cl : X ⊆ regionClosure R Λ S₀ :=
          hXS₀.trans (subset_regionClosure R (Finset.mem_powerset.mp hS₀Λ_mem))
        have hratio_le : ‖(r₁ * r₂) * zS₀ ^ 2‖ ≤ 1 := by
          rw [show (r₁ * r₂) * zS₀ ^ 2 = (r₁ * zS₀) * (r₂ * zS₀) by ring, norm_mul]
          exact (mul_le_mul (norm_ratiopartition_le hh_herm hv_nonpos Λ S₀ hβ)
            (norm_ratiopartition_perturbed_le hh_herm hv_nonpos hW hXS₀_cl hβ)
            (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        calc ‖((r₁ * r₂) * zS₀ ^ 2) * ∑ s ∈ (ℐ S₀).attach, _‖
            = ‖(r₁ * r₂) * zS₀ ^ 2‖ * ‖∑ s ∈ (ℐ S₀).attach, _‖ := norm_mul _ _
          _ ≤ 1 * ‖∑ s ∈ (ℐ S₀).attach, _‖ := mul_le_mul_of_nonneg_right hratio_le (norm_nonneg _)
          _ = ‖∑ s ∈ (ℐ S₀).attach, _‖ := one_mul _
          _ ≤ ∑ s ∈ (ℐ S₀).attach,
                2 * ‖B‖ * Real.exp (2 * β * ‖W‖) * (q : ℝ) ^ #X * p ^ (#s.1.1 + #s.1.2) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
              have hs_prod := (Finset.mem_filter.mp s.2).1
              have hs1 := Finset.mem_powerset.mp (Finset.mem_product.mp hs_prod).1
              have hs2 := Finset.mem_powerset.mp (Finset.mem_product.mp hs_prod).2
              have hb1 := norm_obsConfigWeight_le hβ ha0.le ha1 hh hfb hs1 B
              have hb2 := norm_configWeightTilde_le W hβ ha0.le ha1 hh hfb hW hs2
              have hb3 := norm_obsConfigWeightTilde_le W hβ ha0.le ha1 hh hfb hW hs1 B
              have hb4 := norm_configWeight_le hβ ha0.le ha1 hh hfb hs2
              dsimp only [diffW]
              calc ‖obsConfigWeight R h v β Λ s.1.1 Y hs1 B *
                      configWeightTilde R h v β W Λ s.1.2 hs2 -
                    obsConfigWeightTilde R h v β W Λ s.1.1 Y hs1 B *
                      configWeight R h v β Λ s.1.2 hs2‖
                  ≤ ‖obsConfigWeight R h v β Λ s.1.1 Y hs1 B‖ *
                      ‖configWeightTilde R h v β W Λ s.1.2 hs2‖ +
                    ‖obsConfigWeightTilde R h v β W Λ s.1.1 Y hs1 B‖ *
                      ‖configWeight R h v β Λ s.1.2 hs2‖ := by
                    rw [← norm_mul, ← norm_mul]; exact norm_sub_le _ _
                _ ≤ (‖B‖ * p ^ #s.1.1) * (Real.exp (2 * β * ‖W‖) * (q : ℝ) ^ #X * p ^ #s.1.2) +
                    (‖B‖ * Real.exp (2 * β * ‖W‖) * (q : ℝ) ^ #X * p ^ #s.1.1) * p ^ #s.1.2 :=
                    add_le_add (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity))
                      (mul_le_mul hb3 hb4 (norm_nonneg _) (by positivity))
                _ = 2 * ‖B‖ * Real.exp (2 * β * ‖W‖) * (q : ℝ) ^ #X * p ^ (#s.1.1 + #s.1.2) := by
                    rw [pow_add]; ring
          _ = ∑ s ∈ ℐ S₀, 2 * ‖B‖ * Real.exp (2 * β * ‖W‖) * (q : ℝ) ^ #X * p ^ (#s.1 + #s.2) :=
              Finset.sum_attach (ℐ S₀)
                (fun s ↦ 2 * ‖B‖ * Real.exp (2 * β * ‖W‖) * (q : ℝ) ^ #X * p ^ (#s.1 + #s.2))
      set K : ℝ := (q : ℝ) * ((1 + p) / (2 * p))
      have hratio_gt1 : 1 < (1 + p) / (2 * p) := (one_lt_div (by positivity)).mpr (by linarith)
      have hK_exp : K ^ (#X + #Y) = Real.exp (C₂ * ((#X + #Y : ℕ) : ℝ)) := by
        dsimp only [C₂]; rw [← Real.exp_log (by positivity : 0 < K), ← Real.exp_nat_mul, mul_comm]
      have hinner_bound : ∀ S₀ ∈ 𝒮, (q : ℝ) ^ #X * ∑ s ∈ ℐ S₀, p ^ (#s.1 + #s.2) ≤
          Real.exp (C₂ * ((#X + #Y : ℕ) : ℝ)) * (2 * p * (1 + p)) ^ #S₀ := by
        intro S₀ hS₀
        obtain ⟨_, _, _, hXS₀, hYS₀⟩ := Finset.mem_filter.mp hS₀
        have hUS₀ : X ∪ Y ⊆ S₀ := Finset.union_subset hXS₀ hYS₀
        have hsum_eq : ∑ s ∈ ℐ S₀, p ^ (#s.1 + #s.2) =
            ∑ I₀ ∈ (regionInterior R Λ).powerset, ∑ J₀ ∈ (regionInterior R Λ).powerset,
              if I₀ ∪ J₀ ∪ (X ∪ Y) = S₀ then p ^ (#I₀ + #J₀) else 0 := by
          dsimp only [ℐ]; rw [Finset.sum_filter]
          exact Finset.sum_product' _ _
            (fun I₀ J₀ ↦ if I₀ ∪ J₀ ∪ (X ∪ Y) = S₀ then p ^ (#I₀ + #J₀) else 0)
        have hcov_le := (inner_sum_interior_union_cover_le R Λ hUS₀ hp_pos.le).trans_eq
          (inner_sum_union_cover_le_total hUS₀ hp_pos)
        rw [← hsum_eq] at hcov_le
        have hpow_XY : (q : ℝ) ^ #X * ((1 + p) / (2 * p)) ^ #(X ∪ Y) ≤ K ^ (#X + #Y) :=
          (mul_le_mul (pow_le_pow_right₀ hq1 (Nat.le_add_right #X #Y))
            (pow_le_pow_right₀ hratio_gt1.le (Finset.card_union_le X Y))
            (by positivity) (by positivity)).trans_eq (mul_pow _ _ _).symm
        rw [← hK_exp]
        calc (q : ℝ) ^ #X * ∑ s ∈ ℐ S₀, p ^ (#s.1 + #s.2)
            ≤ (q : ℝ) ^ #X * (((1 + p) / (2 * p)) ^ #(X ∪ Y) * (2 * p * (1 + p)) ^ #S₀) :=
              mul_le_mul_of_nonneg_left hcov_le (by positivity)
          _ = ((q : ℝ) ^ #X * ((1 + p) / (2 * p)) ^ #(X ∪ Y)) * (2 * p * (1 + p)) ^ #S₀ :=
              (mul_assoc _ _ _).symm
          _ ≤ K ^ (#X + #Y) * (2 * p * (1 + p)) ^ #S₀ :=
              mul_le_mul_of_nonneg_right hpow_XY (by positivity)
      set d := setDist (X : Set (Lattice D)) (Y : Set (Lattice D))
      set m := 2 * max R 1
      have hm_pos : 0 < m := by positivity
      set k₀ := (d + m - 1) / m
      have h𝒮_sub : 𝒮 ⊆ Λ.powerset.filter (fun S ↦ x₀ ∈ S ∧ IsRConnected R S ∧ k₀ ≤ #S) := by
        intro S₀ hS₀
        obtain ⟨hS₀Λ, hx₀S₀, hS₀conn, hXS₀, hYS₀⟩ := Finset.mem_filter.mp hS₀
        have hd_le : d ≤ m * #S₀ :=
          (setDist_le_two_mul_R_mul_card_sub_one hS₀conn ⟨x₀, hx₀⟩ hYne hXS₀ hYS₀).trans
            (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (le_max_left R 1)) (Nat.sub_le #S₀ 1))
        have hmul : (#S₀ + 1) * m = m * #S₀ + m := by ring
        have hk₀_lt : k₀ < #S₀ + 1 := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega)
        exact Finset.mem_filter.mpr ⟨hS₀Λ, hx₀S₀, hS₀conn, by omega⟩
      have hd_le_mk₀ : d ≤ m * k₀ := by
        have hdiv : m * k₀ + (d + m - 1) % m = d + m - 1 := Nat.div_add_mod (d + m - 1) m
        have hmod := Nat.mod_lt (d + m - 1) hm_pos
        omega
      have hθ_pow : θ ^ k₀ ≤ Real.exp (-(d : ℝ) / ξ) := by
        have hlog_neg : Real.log θ < 0 := Real.log_neg hθ_pos hrC
        have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        have hd_div : (d : ℝ) / (m : ℝ) ≤ (k₀ : ℝ) := by
          rw [div_le_iff₀ hm_pos_r]
          have hcast : (d : ℝ) ≤ (m : ℝ) * (k₀ : ℝ) := by exact_mod_cast hd_le_mk₀
          linarith
        have hexp_arg : (k₀ : ℝ) * Real.log θ ≤ -(d : ℝ) / ξ := by
          dsimp only [ξ]
          have h1 : -(d : ℝ) / ((2 * (max R 1 : ℝ)) / (-Real.log θ)) =
              ((d : ℝ) / (m : ℝ)) * Real.log θ := by
            have hm_eq : (2 * (max R 1 : ℝ)) = (m : ℝ) := by push_cast [m]; rfl
            rw [hm_eq]; field_simp [hm_pos_r.ne', (neg_pos.mpr hlog_neg).ne']
          rw [h1]
          exact mul_le_mul_of_nonpos_right hd_div hlog_neg.le
        rw [← Real.exp_log hθ_pos, ← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr hexp_arg
      have hout_sum :
          ∑ S₀ ∈ 𝒮, (2 * p * (1 + p)) ^ #S₀ ≤ (1 / (1 - θ)) * Real.exp (-(d : ℝ) / ξ) := by
        calc ∑ S₀ ∈ 𝒮, (2 * p * (1 + p)) ^ #S₀
            ≤ ∑ S₀ ∈ Λ.powerset.filter (fun S ↦ x₀ ∈ S ∧ IsRConnected R S ∧ k₀ ≤ #S),
                (2 * p * (1 + p)) ^ #S₀ :=
              Finset.sum_le_sum_of_subset_of_nonneg h𝒮_sub fun _ _ _ ↦ by positivity
          _ ≤ θ ^ k₀ / (1 - θ) := sum_rConn_clusters_pow_le R x₀ Λ k₀ hr_pos.le hrC
          _ ≤ Real.exp (-(d : ℝ) / ξ) / (1 - θ) :=
              div_le_div_of_nonneg_right hθ_pow (sub_pos.mpr hrC).le
          _ = (1 / (1 - θ)) * Real.exp (-(d : ℝ) / ξ) := by ring
      calc ‖gibbsExp R h v Λ hH β (TauCeti.QuantumSpin.inclusion hY B) -
              gibbsExp_tilde R h v W Λ hX hH_tilde β (TauCeti.QuantumSpin.inclusion hY B)‖
          ≤ ∑ S₀ ∈ 𝒮, (2 * ‖B‖ * Real.exp (2 * β * ‖W‖)) *
              ((q : ℝ) ^ #X * ∑ s ∈ ℐ S₀, p ^ (#s.1 + #s.2)) :=
            hstep1.trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
              simp_rw [mul_assoc, ← Finset.mul_sum])
        _ ≤ ∑ S₀ ∈ 𝒮, (2 * ‖B‖ * Real.exp (2 * β * ‖W‖)) *
              (Real.exp (C₂ * ((#X + #Y : ℕ) : ℝ)) * (2 * p * (1 + p)) ^ #S₀) :=
            Finset.sum_le_sum fun S₀ hS₀ ↦
              mul_le_mul_of_nonneg_left (hinner_bound S₀ hS₀) (by positivity)
        _ = (2 * ‖B‖ * Real.exp (2 * β * ‖W‖) * Real.exp (C₂ * ((#X + #Y : ℕ) : ℝ))) *
              ∑ S₀ ∈ 𝒮, (2 * p * (1 + p)) ^ #S₀ := by
            simp_rw [← mul_assoc]; rw [← Finset.mul_sum]
        _ ≤ (2 * ‖B‖ * Real.exp (2 * β * ‖W‖) * Real.exp (C₂ * ((#X + #Y : ℕ) : ℝ))) *
              ((1 / (1 - θ)) * Real.exp (-(d : ℝ) / ξ)) :=
            mul_le_mul_of_nonneg_left hout_sum (by positivity)
        _ = C₁ * ‖B‖ * Real.exp (2 * β * ‖W‖) * Real.exp (C₂ * ((#X + #Y : ℕ) : ℝ)) *
              Real.exp (-(d : ℝ) / ξ) := by dsimp only [C₁]; ring
    · obtain rfl : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hYne
      rw [gibbsExp_sub_gibbsExp_tilde_eq_zero_of_Y_empty R h hh_herm v hfb.isHermitian W hW Λ hX
        hY _ _ β B, norm_zero]
      positivity
  · obtain rfl : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXne
    rw [gibbsExp_sub_gibbsExp_tilde_eq_zero_of_X_empty R h v Λ hX W _ _ β _, norm_zero]
    positivity

/-- Explicit relative form-bound threshold `a ∈ (0, 1)` for `thm_LPPL` (`thm:LPPL`). -/
noncomputable def lpplA (D q R : ℕ) : ℝ :=
  1 / (32 * (q : ℝ) ^ ((2 * R + 1) ^ D) * rConnCountConst D R)

/-- Definitional expansion of `lpplA`. -/
theorem lpplA_def (D q R : ℕ) :
    lpplA D q R = 1 / (32 * (q : ℝ) ^ ((2 * R + 1) ^ D) * rConnCountConst D R) :=
  (rfl)

/-- Effective cluster activity parameter `p = 4 a q^{(2 R + 1)^D}` after the WLOG interaction
shift (`sec:proof-LPPL`). -/
noncomputable def lpplP (D q R : ℕ) : ℝ :=
  4 * lpplA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)

/-- Definitional expansion of `lpplP`. -/
theorem lpplP_def (D q R : ℕ) :
    lpplP D q R = 4 * lpplA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D) :=
  (rfl)

/-- Effective cluster convergence ratio `θ = 2 p (1 + p) C` for `thm_LPPL`. -/
noncomputable def lpplTheta (D q R : ℕ) : ℝ :=
  2 * lpplP D q R * (1 + lpplP D q R) * rConnCountConst D R

/-- Definitional expansion of `lpplTheta`. -/
theorem lpplTheta_def (D q R : ℕ) :
    lpplTheta D q R = 2 * lpplP D q R * (1 + lpplP D q R) * rConnCountConst D R :=
  (rfl)

/-- Explicit prefactor constant `C₁ > 0` in `thm_LPPL` (`thm:LPPL`). -/
noncomputable def lpplC1 (D q R : ℕ) : ℝ :=
  2 / (1 - lpplTheta D q R)

/-- Definitional expansion of `lpplC1`. -/
theorem lpplC1_def (D q R : ℕ) :
    lpplC1 D q R = 2 / (1 - lpplTheta D q R) :=
  (rfl)

/-- Explicit support-volume growth constant `C₂ > 0` in `thm_LPPL` (`thm:LPPL`). -/
noncomputable def lpplC2 (D q R : ℕ) : ℝ :=
  Real.log ((q : ℝ) * ((1 + lpplP D q R) / (2 * lpplP D q R)))

/-- Definitional expansion of `lpplC2`. -/
theorem lpplC2_def (D q R : ℕ) :
    lpplC2 D q R = Real.log ((q : ℝ) * ((1 + lpplP D q R) / (2 * lpplP D q R))) :=
  (rfl)

/-- Explicit correlation length `ξ_{\mathrm{LPPL}} > 0` in `thm_LPPL` (`thm:LPPL`). -/
noncomputable def lpplXi (D q R : ℕ) : ℝ :=
  (2 * (max R 1 : ℝ)) / (-Real.log (lpplTheta D q R))

/-- Definitional expansion of `lpplXi`. -/
theorem lpplXi_def (D q R : ℕ) :
    lpplXi D q R = (2 * (max R 1 : ℝ)) / (-Real.log (lpplTheta D q R)) :=
  (rfl)

/-- The threshold `lpplA D q R` lies in `(0, 1)`. -/
theorem lpplA_mem_Ioo (D q R : ℕ) [NeZero q] : lpplA D q R ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [lpplA_def]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hden : (32 : ℝ) ≤ 32 * (q : ℝ) ^ ((2 * R + 1) ^ D) * rConnCountConst D R := by
    nlinarith [one_le_pow₀ (n := (2 * R + 1) ^ D) hq1, one_le_rConnCountConst D R]
  refine ⟨by positivity, ?_⟩
  have hle : 1 / (32 * (q : ℝ) ^ ((2 * R + 1) ^ D) * rConnCountConst D R) ≤ (1 : ℝ) / 32 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
  linarith

private lemma lpplP_eq_inv_eight_mul (D q R : ℕ) [NeZero q] :
    lpplP D q R = 1 / (8 * rConnCountConst D R) := by
  rw [lpplP_def, lpplA_def]
  have hq_ne : ((q : ℝ) ^ ((2 * R + 1) ^ D)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hC_ne : rConnCountConst D R ≠ 0 := (rConnCountConst_pos D R).ne'
  field_simp [hq_ne, hC_ne]; ring

private lemma lpplTheta_bounds (D q R : ℕ) [NeZero q] :
    0 < lpplTheta D q R ∧ lpplTheta D q R < 1 := by
  have hp_eq := lpplP_eq_inv_eight_mul D q R
  have hC1 : 1 ≤ rConnCountConst D R := one_le_rConnCountConst D R
  have hp_pos : 0 < lpplP D q R := by rw [hp_eq]; positivity
  have hp_le : lpplP D q R ≤ 1 / 8 := by
    rw [hp_eq]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hθ_eq : lpplTheta D q R = (1 / 4) * (1 + lpplP D q R) := by
    rw [lpplTheta_def, hp_eq]
    have hC_ne : rConnCountConst D R ≠ 0 := (rConnCountConst_pos D R).ne'
    field_simp [hC_ne]; ring
  exact ⟨by rw [hθ_eq]; positivity, by rw [hθ_eq]; linarith⟩

/-- Positivity of `lpplC1`. -/
theorem lpplC1_pos (D q R : ℕ) [NeZero q] : 0 < lpplC1 D q R := by
  rw [lpplC1_def]; exact div_pos zero_lt_two (sub_pos.mpr (lpplTheta_bounds D q R).2)

/-- Positivity of `lpplC2`. -/
theorem lpplC2_pos (D q R : ℕ) [NeZero q] : 0 < lpplC2 D q R := by
  rw [lpplC2_def]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hp_eq := lpplP_eq_inv_eight_mul D q R
  have hC1 : 1 ≤ rConnCountConst D R := one_le_rConnCountConst D R
  have hp_pos : 0 < lpplP D q R := by rw [hp_eq]; positivity
  have hp_le : lpplP D q R ≤ 1 / 8 := by
    rw [hp_eq]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hdiv : 1 < (1 + lpplP D q R) / (2 * lpplP D q R) :=
    (one_lt_div (by positivity)).mpr (by linarith)
  exact Real.log_pos (by nlinarith)

/-- Positivity of `lpplXi`. -/
theorem lpplXi_pos (D q R : ℕ) [NeZero q] : 0 < lpplXi D q R := by
  rw [lpplXi_def]
  obtain ⟨hθ0, hθ1⟩ := lpplTheta_bounds D q R
  exact div_pos (by positivity) (neg_pos.mpr (Real.log_neg hθ0 hθ1))

/-- Explicit-constant form of the LPPL theorem (`thm:LPPL`, `arXiv:2508.15907v2`, Section 4):
reduces general `lpplA`-form-bounded interactions to non-positive interactions via the WLOG shift
and applies `thm_LPPL_of_nonpos`. -/
theorem thm_LPPL_explicit (D q R : ℕ) [NeZero q]
    (Λ : Finset (Lattice D))
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (hh : ∀ x, IsGappedOnSite (h x))
    (hfb : IsRelFormBounded R h v (lpplA D q R))
    (X : Finset (Lattice D)) (hX : X ⊆ Λ) (hXconn : IsRConnected R X)
    (W : LocalAlg X q) (hW : W.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β)
    (Y : Finset (Lattice D)) (hY : Y ⊆ Λ) (hYconn : IsRConnected R Y)
    (B : LocalAlg Y q) :
    ‖gibbsExp R h v Λ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ) β
        (TauCeti.QuantumSpin.inclusion hY B) -
      gibbsExp_tilde R h v W Λ hX
        ((isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ).add
          (hW.isSelfAdjoint.map _).isHermitian) β
        (TauCeti.QuantumSpin.inclusion hY B)‖ ≤
      lpplC1 D q R * ‖B‖ * Real.exp (2 * β * ‖W‖) *
        Real.exp (lpplC2 D q R * ((#X + #Y : ℕ) : ℝ)) *
        Real.exp (-(setDist (X : Set (Lattice D)) (Y : Set (Lattice D)) : ℝ) /
          lpplXi D q R) := by
  set a := lpplA D q R
  have ha_pos : 0 < a := (lpplA_mem_Ioo D q R).1
  have h2a_lt1 : 2 * a < 1 := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hden : (32 : ℝ) ≤ 32 * (q : ℝ) ^ ((2 * R + 1) ^ D) * rConnCountConst D R := by
      nlinarith [one_le_pow₀ (n := (2 * R + 1) ^ D) hq1, one_le_rConnCountConst D R]
    have ha_le : a ≤ (1 : ℝ) / 32 := by
      dsimp only [a]; rw [lpplA_def]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
    linarith
  set h' := shiftedH R Λ h a
  set v' := shiftedV R h v a
  have hh' : ∀ z, IsGappedOnSite (h' z) := isGappedOnSite_shiftedH hh ha_pos.le
  have hv'_nonpos : ∀ x, (-(v' x)).PosSemidef := neg_shiftedV_posSemidef hh hfb
  have hfb' : IsRelFormBounded R h' v' (2 * a) := isRelFormBounded_shiftedV hh hfb ha_pos.le
  have hp_eq : 2 * (2 * a) * (q : ℝ) ^ ((2 * R + 1) ^ D) = lpplP D q R := by
    dsimp only [a]; rw [lpplP_def]; ring
  have hrC :
      2 * (2 * (2 * a) * (q : ℝ) ^ ((2 * R + 1) ^ D)) *
        (1 + 2 * (2 * a) * (q : ℝ) ^ ((2 * R + 1) ^ D)) * rConnCountConst D R < 1 := by
    rw [hp_eq, ← lpplTheta_def]; exact (lpplTheta_bounds D q R).2
  have hmain := thm_LPPL_of_nonpos R (mul_pos zero_lt_two ha_pos) h2a_lt1 hrC Λ h' v' hh'
    hv'_nonpos hfb' X hX hXconn W hW β hβ Y hY hYconn B
  have hgibbs_eq :
      gibbsExp R h' v' Λ (isHermitian_H (fun x ↦ (hh' x).isHermitian) hfb'.isHermitian Λ) β
        (TauCeti.QuantumSpin.inclusion hY B) =
      gibbsExp R h v Λ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ) β
        (TauCeti.QuantumSpin.inclusion hY B) := by
    rw [gibbsExp_eq_trace_mul_div, gibbsExp_eq_trace_mul_div, H_shifted_eq, Z_shifted_eq]
  have hgibbs_tilde_eq :
      gibbsExp_tilde R h' v' W Λ hX
        ((isHermitian_H (fun x ↦ (hh' x).isHermitian) hfb'.isHermitian Λ).add
          (hW.isSelfAdjoint.map _).isHermitian) β
        (TauCeti.QuantumSpin.inclusion hY B) =
      gibbsExp_tilde R h v W Λ hX
        ((isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ).add
          (hW.isSelfAdjoint.map _).isHermitian) β
        (TauCeti.QuantumSpin.inclusion hY B) := by
    rw [gibbsExp_tilde_eq_trace_mul_div, gibbsExp_tilde_eq_trace_mul_div, Z_tilde_def,
      Z_tilde_def, H_shifted_eq]
  dsimp only at hmain
  rw [hgibbs_eq, hgibbs_tilde_eq, hp_eq, ← lpplTheta_def, ← lpplC1_def, ← lpplC2_def,
    ← lpplXi_def] at hmain
  exact hmain

/-- Local perturbations perturb locally (`thm:LPPL`, `arXiv:2508.15907v2`, Section 4): for any
lattice dimension `D`, local Hilbert space dimension `q ≥ 1`, and interaction range `R`, there
exist `a ∈ (0, 1)` and constants `C₁, C₂, ξ > 0` such that any Hamiltonian `H_Λ = H^0_Λ + V_Λ`
with gapped on-site terms `h_x` and relatively `a`-form-bounded interactions `v_x` satisfies the
exponential LPPL bound under any Hermitian perturbation `W ∈ LocalAlg X q` supported on an
`R`-connected set `X ⊆ Λ`, for all `β ≥ 0` and all observables `B ∈ LocalAlg Y q` supported on an
`R`-connected set `Y ⊆ Λ`. -/
theorem thm_LPPL (D q R : ℕ) [NeZero q] :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ ξ > (0 : ℝ),
      ∀ (Λ : Finset (Lattice D))
        (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
        (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
        (hh : ∀ x, IsGappedOnSite (h x))
        (hfb : IsRelFormBounded R h v a)
        (X : Finset (Lattice D)) (hX : X ⊆ Λ), IsRConnected R X →
      ∀ (W : LocalAlg X q) (hW : W.IsHermitian)
        (β : ℝ), 0 ≤ β →
      ∀ (Y : Finset (Lattice D)) (hY : Y ⊆ Λ), IsRConnected R Y →
      ∀ (B : LocalAlg Y q),
        ‖gibbsExp R h v Λ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ) β
            (TauCeti.QuantumSpin.inclusion hY B) -
          gibbsExp_tilde R h v W Λ hX
            ((isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ).add
              (hW.isSelfAdjoint.map _).isHermitian) β
            (TauCeti.QuantumSpin.inclusion hY B)‖ ≤
          C₁ * ‖B‖ * Real.exp (2 * β * ‖W‖) * Real.exp (C₂ * ((#X + #Y : ℕ) : ℝ)) *
            Real.exp (-(setDist (X : Set (Lattice D)) (Y : Set (Lattice D)) : ℝ) / ξ) :=
  ⟨lpplA D q R, lpplA_mem_Ioo D q R, lpplC1 D q R, lpplC1_pos D q R,
    lpplC2 D q R, lpplC2_pos D q R, lpplXi D q R, lpplXi_pos D q R,
    thm_LPPL_explicit D q R⟩

end LPPLMainTheorem

end Papers.arxiv_2508_15907

end
