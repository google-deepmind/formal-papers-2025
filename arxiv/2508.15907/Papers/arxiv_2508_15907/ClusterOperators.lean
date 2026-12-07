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

public import Papers.arxiv_2508_15907.Defs
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Cluster Operators, Trace Factorization, and Partition Function Bounds

Cluster operators `T_op` ($T_{I_1}^{I_2}$) and `T_tilde_op` ($\tilde{T}_{I_1}^{I_2}$),
factorization across disjoint regions, trace factorization on complementary subregions, and
positivity / lower bounds for `Z0` and `Z`, matching Sections 3.2–3.3 and Section 4.1 of
`arXiv:2508.15907v2`.

## Main declarations

* `T_op`, `T_tilde_op`, `T_op_factor_H0`, `T_op_union_right`, `T_op_union_of_disjoint`,
  `T_tilde_op_factor_H0`, `T_tilde_op_union_right`, `T_tilde_op_union_of_disjoint`.
* `trace_inclusion_mul_inclusion_of_disjoint`, `trace_inclusion_eq_pow_mul_trace`,
  `Z0_union_of_disjoint`, `Z0_eq_prod`, `Z0_pos`, `Z0_ne_zero`, `Z0_ofReal_re`,
  `Z_pos`, `Z_ne_zero`, `Z_ofReal_re`, `one_le_re_Z0`.

## Source correspondence

Formalizes `arXiv:2508.15907v2`:
* `sec:analytic` ($T_{I_1}^{I_2}$ factorization), `sec:cluster` (trace factorization),
  and `sec:proof-LPPL` ($\tilde{T}_{I_1}^{I_2}$ factorization).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15907

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

/-! ### 1. Cluster Operators `T_op` and `T_tilde_op` -/

section ClusterOperators

variable {D q : ℕ}

private lemma matrix_exp_add_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    (by simp [NormedSpace.expSeries_radius_eq_top])
    (by simp [NormedSpace.expSeries_radius_eq_top])

private lemma inclusion_real_smul {A B : Finset (Lattice D)} (h : A ⊆ B)
    (c : ℝ) (M : LocalAlg A q) :
    TauCeti.QuantumSpin.inclusion h (c • M) = c • TauCeti.QuantumSpin.inclusion h M := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]

/-- The cluster operator `T_{I₁}^{I₂}` of the inclusion-exclusion decomposition. -/
noncomputable def T_op (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (I₁ I₂ : Finset (Lattice D)) (hsub : ∀ x ∈ I₁, latticeBall R x ⊆ I₂) : LocalAlg I₂ q :=
  ∑ M ∈ I₁.powerset.attach,
    ((-1 : ℂ) ^ (#I₁ - #M.1)) •
      NormedSpace.exp (-(β • (H0 h I₂ +
        ∑ x ∈ M.1.attach,
          TauCeti.QuantumSpin.inclusion (hsub x.1 (Finset.mem_powerset.mp M.2 x.2)) (v x.1))))

/-- Definitional expansion of `T_op`. -/
theorem T_op_def (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (I₁ I₂ : Finset (Lattice D)) (hsub : ∀ x ∈ I₁, latticeBall R x ⊆ I₂) :
    T_op R h v β I₁ I₂ hsub =
      ∑ M ∈ I₁.powerset.attach,
        ((-1 : ℂ) ^ (#I₁ - #M.1)) •
          NormedSpace.exp (-(β • (H0 h I₂ +
            ∑ x ∈ M.1.attach,
              TauCeti.QuantumSpin.inclusion (hsub x.1 (Finset.mem_powerset.mp M.2 x.2))
                (v x.1)))) :=
  (rfl)

/-- The perturbed cluster operator `T̃_{I₁}^{I₂}` with a local perturbation `W ∈ LocalAlg X q`. -/
noncomputable def T_tilde_op (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (I₁ I₂ : Finset (Lattice D)) (hX : X ⊆ I₂)
    (hsub : ∀ x ∈ I₁, latticeBall R x ⊆ I₂) : LocalAlg I₂ q :=
  ∑ M ∈ I₁.powerset.attach,
    ((-1 : ℂ) ^ (#I₁ - #M.1)) •
      NormedSpace.exp (-(β • (H0 h I₂ + TauCeti.QuantumSpin.inclusion hX W +
        ∑ x ∈ M.1.attach,
          TauCeti.QuantumSpin.inclusion (hsub x.1 (Finset.mem_powerset.mp M.2 x.2)) (v x.1))))

/-- Definitional expansion of `T_tilde_op`. -/
theorem T_tilde_op_def (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    (I₁ I₂ : Finset (Lattice D)) (hX : X ⊆ I₂)
    (hsub : ∀ x ∈ I₁, latticeBall R x ⊆ I₂) :
    T_tilde_op R h v β W I₁ I₂ hX hsub =
      ∑ M ∈ I₁.powerset.attach,
        ((-1 : ℂ) ^ (#I₁ - #M.1)) •
          NormedSpace.exp (-(β • (H0 h I₂ + TauCeti.QuantumSpin.inclusion hX W +
            ∑ x ∈ M.1.attach,
              TauCeti.QuantumSpin.inclusion (hsub x.1 (Finset.mem_powerset.mp M.2 x.2))
                (v x.1)))) :=
  (rfl)

@[simp]
theorem T_tilde_op_zero (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (I₁ I₂ : Finset (Lattice D)) (hX : X ⊆ I₂)
    (hsub : ∀ x ∈ I₁, latticeBall R x ⊆ I₂) :
    T_tilde_op R h v β (0 : LocalAlg X q) I₁ I₂ hX hsub = T_op R h v β I₁ I₂ hsub := by
  simp [T_tilde_op, T_op]

@[simp]
theorem T_tilde_op_empty (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q) (I₂ : Finset (Lattice D)) (hX : X ⊆ I₂)
    (hsub : ∀ x ∈ (∅ : Finset (Lattice D)), latticeBall R x ⊆ I₂) :
    T_tilde_op R h v β W ∅ I₂ hX hsub =
      NormedSpace.exp (-(β • (H0 h I₂ + TauCeti.QuantumSpin.inclusion hX W))) := by
  rw [T_tilde_op, Finset.sum_eq_single ⟨∅, Finset.empty_mem_powerset _⟩]
  · simp
  · rintro ⟨M, hM⟩ _ hne
    obtain rfl : M = ∅ := by simpa using hM
    exact absurd rfl hne
  · intro hnot; exact absurd (Finset.mem_attach _ _) hnot

@[simp]
theorem T_op_empty (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (I₂ : Finset (Lattice D)) (hsub : ∀ x ∈ (∅ : Finset (Lattice D)), latticeBall R x ⊆ I₂) :
    T_op R h v β ∅ I₂ hsub = NormedSpace.exp (-(β • H0 h I₂)) := by
  rw [← T_tilde_op_zero R h v β ∅ I₂ (Finset.empty_subset I₂) hsub, T_tilde_op_empty]
  simp

/-- Congruence of `T_op` in the interaction `v` on the index set `I₁`. -/
theorem T_op_congr_v (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {v₁ v₂ : (x : Lattice D) → LocalAlg (latticeBall R x) q} (β : ℝ)
    {I₁ I₂ : Finset (Lattice D)} (hsub : ∀ x ∈ I₁, latticeBall R x ⊆ I₂)
    (hv : ∀ x ∈ I₁, v₁ x = v₂ x) :
    T_op R h v₁ β I₁ I₂ hsub = T_op R h v₂ β I₁ I₂ hsub := by
  rw [T_op, T_op]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hsum :
      (∑ x ∈ M.1.attach,
        TauCeti.QuantumSpin.inclusion (hsub x.1 (Finset.mem_powerset.mp M.2 x.2)) (v₁ x.1)) =
      ∑ x ∈ M.1.attach,
        TauCeti.QuantumSpin.inclusion (hsub x.1 (Finset.mem_powerset.mp M.2 x.2)) (v₂ x.1) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [hv x.1 (Finset.mem_powerset.mp M.2 x.2)]
  rw [hsum]

/-- Factoring out disjoint unperturbed `H0` sites from `T_tilde_op`. -/
theorem T_tilde_op_factor_H0 (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    {I₁ I₂ Γ : Finset (Lattice D)} (hX : X ⊆ I₂)
    (hsub : ∀ x ∈ I₁, latticeBall R x ⊆ I₂) (hI₂Γ : I₂ ⊆ Γ) :
    T_tilde_op R h v β W I₁ Γ (hX.trans hI₂Γ) (fun x hx ↦ (hsub x hx).trans hI₂Γ) =
      TauCeti.QuantumSpin.inclusion hI₂Γ (T_tilde_op R h v β W I₁ I₂ hX hsub) *
        TauCeti.QuantumSpin.inclusion Finset.sdiff_subset
          (NormedSpace.exp (-(β • H0 h (Γ \ I₂)))) := by
  rw [T_tilde_op, T_tilde_op, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [map_smul, smul_mul_assoc]
  congr 1
  set A : LocalAlg I₂ q := H0 h I₂ + TauCeti.QuantumSpin.inclusion hX W +
    ∑ x ∈ M.1.attach,
      TauCeti.QuantumSpin.inclusion (hsub x.1 (Finset.mem_powerset.mp M.2 x.2)) (v x.1)
  have hsum :
      H0 h Γ + TauCeti.QuantumSpin.inclusion (hX.trans hI₂Γ) W +
          ∑ x ∈ M.1.attach,
            TauCeti.QuantumSpin.inclusion ((hsub x.1 (Finset.mem_powerset.mp M.2 x.2)).trans hI₂Γ)
              (v x.1) =
        TauCeti.QuantumSpin.inclusion hI₂Γ A +
          TauCeti.QuantumSpin.inclusion Finset.sdiff_subset (H0 h (Γ \ I₂)) := by
    rw [H0_eq_inclusion_add_sdiff h hI₂Γ, map_add, map_add, map_sum]
    simp only [TauCeti.QuantumSpin.inclusion_inclusion]
    abel
  have hexp :
      -(β • (TauCeti.QuantumSpin.inclusion hI₂Γ A +
          TauCeti.QuantumSpin.inclusion Finset.sdiff_subset (H0 h (Γ \ I₂)))) =
        TauCeti.QuantumSpin.inclusion hI₂Γ (-(β • A)) +
          TauCeti.QuantumSpin.inclusion Finset.sdiff_subset (-(β • H0 h (Γ \ I₂))) := by
    rw [smul_add, neg_add, ← inclusion_real_smul, ← inclusion_real_smul, ← map_neg, ← map_neg]
  rw [hsum, hexp, matrix_exp_add_of_commute
      (TauCeti.QuantumSpin.commute_inclusion_inclusion hI₂Γ Finset.sdiff_subset
        Finset.disjoint_sdiff _ _),
    TauCeti.QuantumSpin.exp_inclusion, TauCeti.QuantumSpin.exp_inclusion]

/-- Factoring out disjoint unperturbed `H0` sites from `T_op`. -/
theorem T_op_factor_H0 (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {I₁ I₂ Γ : Finset (Lattice D)} (hsub : ∀ x ∈ I₁, latticeBall R x ⊆ I₂) (hI₂Γ : I₂ ⊆ Γ) :
    T_op R h v β I₁ Γ (fun x hx ↦ (hsub x hx).trans hI₂Γ) =
      TauCeti.QuantumSpin.inclusion hI₂Γ (T_op R h v β I₁ I₂ hsub) *
        TauCeti.QuantumSpin.inclusion Finset.sdiff_subset
          (NormedSpace.exp (-(β • H0 h (Γ \ I₂)))) := by
  simpa using T_tilde_op_factor_H0 R h v β (0 : LocalAlg ∅ q) (Finset.empty_subset _) hsub hI₂Γ

/-- Specialization of `T_tilde_op_factor_H0` to `Γ = I₂ ∪ Ω`. -/
theorem T_tilde_op_union_right (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    {I₁ I₂ Ω : Finset (Lattice D)} (hX : X ⊆ I₂)
    (hsub : ∀ x ∈ I₁, latticeBall R x ⊆ I₂) :
    T_tilde_op R h v β W I₁ (I₂ ∪ Ω) (hX.trans Finset.subset_union_left)
        (fun x hx ↦ (hsub x hx).trans Finset.subset_union_left) =
      TauCeti.QuantumSpin.inclusion Finset.subset_union_left
          (T_tilde_op R h v β W I₁ I₂ hX hsub) *
        TauCeti.QuantumSpin.inclusion (Finset.sdiff_subset.trans Finset.subset_union_right)
          (NormedSpace.exp (-(β • H0 h (Ω \ I₂)))) := by
  rw [T_tilde_op_factor_H0 R h v β W hX hsub (Finset.subset_union_left (s₂ := Ω))]
  congr 1
  have hsdiff : Ω \ I₂ = (I₂ ∪ Ω) \ I₂ := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hcast : ∀ (S T : Finset (Lattice D)) (heq : S = T) (hT : T ⊆ I₂ ∪ Ω),
      TauCeti.QuantumSpin.inclusion hT (NormedSpace.exp (-(β • H0 h T))) =
        TauCeti.QuantumSpin.inclusion (heq ▸ hT) (NormedSpace.exp (-(β • H0 h S))) := by
    rintro S _ rfl _; rfl
  exact hcast (Ω \ I₂) ((I₂ ∪ Ω) \ I₂) hsdiff Finset.sdiff_subset

/-- Specialization of `T_op_factor_H0` to `Γ = I₂ ∪ Ω`. -/
theorem T_op_union_right (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {I₁ I₂ Ω : Finset (Lattice D)} (hsub : ∀ x ∈ I₁, latticeBall R x ⊆ I₂) :
    T_op R h v β I₁ (I₂ ∪ Ω) (fun x hx ↦ (hsub x hx).trans Finset.subset_union_left) =
      TauCeti.QuantumSpin.inclusion Finset.subset_union_left (T_op R h v β I₁ I₂ hsub) *
        TauCeti.QuantumSpin.inclusion (Finset.sdiff_subset.trans Finset.subset_union_right)
          (NormedSpace.exp (-(β • H0 h (Ω \ I₂)))) := by
  simpa using T_tilde_op_union_right R h v β (0 : LocalAlg ∅ q) (Finset.empty_subset _) hsub

private lemma disjoint_of_balls_subset_disjoint {R : ℕ} {I₁ I₂ Γ₁ Γ₂ : Finset (Lattice D)}
    (h₁ : ∀ x ∈ I₁, latticeBall R x ⊆ Γ₁) (h₂ : ∀ x ∈ I₂, latticeBall R x ⊆ Γ₂)
    (hΓ : Disjoint Γ₁ Γ₂) : Disjoint I₁ I₂ :=
  Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ Finset.disjoint_left.mp hΓ
    (h₁ x hx₁ (self_mem_latticeBall R x)) (h₂ x hx₂ (self_mem_latticeBall R x))

private lemma sum_attach_union_inclusion {R : ℕ}
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    {M₁ M₂ Γ₁ Γ₂ : Finset (Lattice D)}
    (h₁ : ∀ x ∈ M₁, latticeBall R x ⊆ Γ₁) (h₂ : ∀ x ∈ M₂, latticeBall R x ⊆ Γ₂)
    (hd : Disjoint M₁ M₂) :
    ∑ x ∈ (M₁ ∪ M₂).attach,
        TauCeti.QuantumSpin.inclusion
          ((Finset.mem_union.mp x.2).elim
            (fun hx ↦ (h₁ x.1 hx).trans Finset.subset_union_left)
            (fun hx ↦ (h₂ x.1 hx).trans Finset.subset_union_right))
          (v x.1) =
      TauCeti.QuantumSpin.inclusion Finset.subset_union_left
          (∑ x ∈ M₁.attach, TauCeti.QuantumSpin.inclusion (h₁ x.1 x.2) (v x.1)) +
        TauCeti.QuantumSpin.inclusion Finset.subset_union_right
          (∑ x ∈ M₂.attach, TauCeti.QuantumSpin.inclusion (h₂ x.1 x.2) (v x.1)) := by
  rw [map_sum, map_sum]
  simp only [TauCeti.QuantumSpin.inclusion_inclusion]
  rw [← Finset.sum_filter_add_sum_filter_not (M₁ ∪ M₂).attach (fun x ↦ x.1 ∈ M₁)]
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

/-- Factorization of `T_tilde_op` across disjoint support regions `Γ₁` (containing `X`) and `Γ₂`. -/
theorem T_tilde_op_union_of_disjoint (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q)
    {I₁ I₂ Γ₁ Γ₂ : Finset (Lattice D)} (hX : X ⊆ Γ₁)
    (h₁ : ∀ x ∈ I₁, latticeBall R x ⊆ Γ₁) (h₂ : ∀ x ∈ I₂, latticeBall R x ⊆ Γ₂)
    (hΓ : Disjoint Γ₁ Γ₂) :
    T_tilde_op R h v β W (I₁ ∪ I₂) (Γ₁ ∪ Γ₂) (hX.trans Finset.subset_union_left)
        (fun x hx ↦ (Finset.mem_union.mp hx).elim
          (fun hx₁ ↦ (h₁ x hx₁).trans Finset.subset_union_left)
          (fun hx₂ ↦ (h₂ x hx₂).trans Finset.subset_union_right)) =
      TauCeti.QuantumSpin.inclusion Finset.subset_union_left
          (T_tilde_op R h v β W I₁ Γ₁ hX h₁) *
        TauCeti.QuantumSpin.inclusion Finset.subset_union_right (T_op R h v β I₂ Γ₂ h₂) := by
  have hI : Disjoint I₁ I₂ := disjoint_of_balls_subset_disjoint h₁ h₂ hΓ
  rw [T_tilde_op, T_tilde_op, T_op, map_sum, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij'
    (fun M _ ↦
      (⟨M.1 ∩ I₁, Finset.mem_powerset.mpr Finset.inter_subset_right⟩,
        ⟨M.1 ∩ I₂, Finset.mem_powerset.mpr Finset.inter_subset_right⟩))
    (fun p _ ↦
      ⟨p.1.1 ∪ p.2.1, Finset.mem_powerset.mpr
        (Finset.union_subset_union (Finset.mem_powerset.mp p.1.2)
          (Finset.mem_powerset.mp p.2.2))⟩)
    (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
  · intro M _
    apply Subtype.ext
    dsimp only
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr (Finset.mem_powerset.mp M.2)
  · rintro ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ _
    have hM₁' := Finset.mem_powerset.mp hM₁
    have hM₂' := Finset.mem_powerset.mp hM₂
    have h12 : M₂ ∩ I₁ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hI.symm.mono_left hM₂')
    have h21 : M₁ ∩ I₂ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hI.mono_left hM₁')
    ext x <;> simp [Finset.union_inter_distrib_right, h12, h21, Finset.inter_eq_left.mpr hM₁',
      Finset.inter_eq_left.mpr hM₂']
  · intro M _
    have hMsub : M.1 ⊆ I₁ ∪ I₂ := Finset.mem_powerset.mp M.2
    set M₁ := M.1 ∩ I₁
    set M₂ := M.1 ∩ I₂
    have hM₁ : M₁ ⊆ I₁ := Finset.inter_subset_right
    have hM₂ : M₂ ⊆ I₂ := Finset.inter_subset_right
    have hMd : Disjoint M₁ M₂ := hI.mono hM₁ hM₂
    have hMeq : M₁ ∪ M₂ = M.1 := by
      rw [← Finset.inter_union_distrib_left]
      exact Finset.inter_eq_left.mpr hMsub
    have hcard : #(I₁ ∪ I₂) - #M.1 = (#I₁ - #M₁) + (#I₂ - #M₂) := by
      have := Finset.card_le_card hM₁
      have := Finset.card_le_card hM₂
      rw [← hMeq, Finset.card_union_of_disjoint hI, Finset.card_union_of_disjoint hMd]
      omega
    rw [map_smul, map_smul, smul_mul_smul_comm, hcard, pow_add]
    congr 1
    set A₁ : LocalAlg Γ₁ q := H0 h Γ₁ + TauCeti.QuantumSpin.inclusion hX W +
      ∑ x ∈ M₁.attach, TauCeti.QuantumSpin.inclusion (h₁ x.1 (hM₁ x.2)) (v x.1)
    set A₂ : LocalAlg Γ₂ q := H0 h Γ₂ +
      ∑ x ∈ M₂.attach, TauCeti.QuantumSpin.inclusion (h₂ x.1 (hM₂ x.2)) (v x.1)
    have hV :
        ∑ x ∈ M.1.attach,
            TauCeti.QuantumSpin.inclusion
              ((Finset.mem_union.mp (hMsub x.2)).elim
                (fun hx₁ ↦ (h₁ x.1 hx₁).trans Finset.subset_union_left)
                (fun hx₂ ↦ (h₂ x.1 hx₂).trans Finset.subset_union_right))
              (v x.1) =
          TauCeti.QuantumSpin.inclusion Finset.subset_union_left
              (∑ x ∈ M₁.attach, TauCeti.QuantumSpin.inclusion (h₁ x.1 (hM₁ x.2)) (v x.1)) +
            TauCeti.QuantumSpin.inclusion Finset.subset_union_right
              (∑ x ∈ M₂.attach, TauCeti.QuantumSpin.inclusion (h₂ x.1 (hM₂ x.2)) (v x.1)) := by
      rw [← sum_attach_union_inclusion v (fun x hx ↦ h₁ x (hM₁ hx))
        (fun x hx ↦ h₂ x (hM₂ hx)) hMd]
      refine Finset.sum_bij' (fun x _ ↦ ⟨x.1, hMeq.symm ▸ x.2⟩) (fun x _ ↦ ⟨x.1, hMeq ▸ x.2⟩)
        (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hH :
        H0 h (Γ₁ ∪ Γ₂) + TauCeti.QuantumSpin.inclusion (hX.trans Finset.subset_union_left) W +
            ∑ x ∈ M.1.attach,
              TauCeti.QuantumSpin.inclusion
                ((Finset.mem_union.mp (hMsub x.2)).elim
                  (fun hx₁ ↦ (h₁ x.1 hx₁).trans Finset.subset_union_left)
                  (fun hx₂ ↦ (h₂ x.1 hx₂).trans Finset.subset_union_right))
                (v x.1) =
          TauCeti.QuantumSpin.inclusion Finset.subset_union_left A₁ +
            TauCeti.QuantumSpin.inclusion Finset.subset_union_right A₂ := by
      rw [H0_union_of_disjoint h hΓ, hV, map_add, map_add, map_add,
        TauCeti.QuantumSpin.inclusion_inclusion]
      abel
    have hexp :
        -(β • (TauCeti.QuantumSpin.inclusion Finset.subset_union_left A₁ +
            TauCeti.QuantumSpin.inclusion Finset.subset_union_right A₂)) =
          TauCeti.QuantumSpin.inclusion Finset.subset_union_left (-(β • A₁)) +
            TauCeti.QuantumSpin.inclusion Finset.subset_union_right (-(β • A₂)) := by
      rw [smul_add, neg_add, ← inclusion_real_smul, ← inclusion_real_smul, ← map_neg, ← map_neg]
    rw [hH, hexp, matrix_exp_add_of_commute
        (TauCeti.QuantumSpin.commute_inclusion_inclusion Finset.subset_union_left
          Finset.subset_union_right hΓ _ _),
      TauCeti.QuantumSpin.exp_inclusion, TauCeti.QuantumSpin.exp_inclusion]

/-- Factorization of `T_op` across disjoint support regions `Γ₁` and `Γ₂`. -/
theorem T_op_union_of_disjoint (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {I₁ I₂ Γ₁ Γ₂ : Finset (Lattice D)}
    (h₁ : ∀ x ∈ I₁, latticeBall R x ⊆ Γ₁) (h₂ : ∀ x ∈ I₂, latticeBall R x ⊆ Γ₂)
    (hΓ : Disjoint Γ₁ Γ₂) :
    T_op R h v β (I₁ ∪ I₂) (Γ₁ ∪ Γ₂)
        (fun x hx ↦ (Finset.mem_union.mp hx).elim
          (fun hx₁ ↦ (h₁ x hx₁).trans Finset.subset_union_left)
          (fun hx₂ ↦ (h₂ x hx₂).trans Finset.subset_union_right)) =
      TauCeti.QuantumSpin.inclusion Finset.subset_union_left (T_op R h v β I₁ Γ₁ h₁) *
        TauCeti.QuantumSpin.inclusion Finset.subset_union_right (T_op R h v β I₂ Γ₂ h₂) := by
  simpa using T_tilde_op_union_of_disjoint R h v β (0 : LocalAlg ∅ q) (Finset.empty_subset _)
    h₁ h₂ hΓ

end ClusterOperators

/-! ### 2. Trace Factorization and Partition Function Identities -/

section TraceAndPartition

variable {D q : ℕ}

/-- Trace factorization for observables localized in complementary disjoint subregions
`A ⊔ B = Γ`. -/
theorem trace_inclusion_mul_inclusion_of_disjoint
    {A B Γ : Finset (Lattice D)} (hA : A ⊆ Γ) (hB : B ⊆ Γ) (hd : Disjoint A B)
    (hAB : A ∪ B = Γ) (X : LocalAlg A q) (Y : LocalAlg B q) :
    (TauCeti.QuantumSpin.inclusion hA X * TauCeti.QuantumSpin.inclusion hB Y).trace =
      X.trace * Y.trace := by
  have hdiag : ∀ σ : Γ → Fin q,
      (TauCeti.QuantumSpin.inclusion hA X * TauCeti.QuantumSpin.inclusion hB Y) σ σ =
        X (Finset.restrict₂ (π := fun _ ↦ Fin q) hA σ)
          (Finset.restrict₂ (π := fun _ ↦ Fin q) hA σ) *
        Y (Finset.restrict₂ (π := fun _ ↦ Fin q) hB σ)
          (Finset.restrict₂ (π := fun _ ↦ Fin q) hB σ) := by
    intro σ
    rw [Matrix.mul_apply, Finset.sum_eq_single σ]
    · simp [TauCeti.QuantumSpin.inclusion_apply]
    · intro ρ _ hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      rw [TauCeti.QuantumSpin.inclusion_apply, TauCeti.QuantumSpin.inclusion_apply]
      by_cases hiA : (i : Lattice D) ∈ A
      · have hnot : ¬ ∀ j : Γ, (j : Lattice D) ∉ B → ρ j = σ j :=
          fun h ↦ hi (h i (Finset.disjoint_left.mp hd hiA))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
      · have hnot : ¬ ∀ j : Γ, (j : Lattice D) ∉ A → σ j = ρ j :=
          fun h ↦ hi (h i hiA).symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ σ) hnot
  let eComp : {i : Γ // (i : Lattice D) ∉ A} ≃ B :=
    { toFun := fun i ↦ ⟨i.1.1, (Finset.mem_union.mp (hAB ▸ i.1.2)).resolve_left i.2⟩
      invFun := fun i ↦ ⟨⟨i.1, hB i.2⟩, Finset.disjoint_right.mp hd i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : (Γ → Fin q) ≃ (A → Fin q) × (B → Fin q) :=
    (TauCeti.QuantumSpin.configurationEquiv hA).trans
      ((Equiv.refl _).prodCongr (Equiv.arrowCongr eComp (Equiv.refl _)))
  have hfst : ∀ σ : Γ → Fin q, (e σ).1 = Finset.restrict₂ (π := fun _ ↦ Fin q) hA σ := fun σ ↦ by
    simp [e, TauCeti.QuantumSpin.configurationEquiv_apply_fst]
  have hsnd : ∀ σ : Γ → Fin q, (e σ).2 = Finset.restrict₂ (π := fun _ ↦ Fin q) hB σ := fun σ ↦ by
    ext i
    simp [e, eComp, TauCeti.QuantumSpin.configurationEquiv_apply_snd]
  simp only [Matrix.trace, Matrix.diag, hdiag]
  simp_rw [← hfst, ← hsnd]
  rw [Equiv.sum_comp e (fun p ↦ X p.1 p.1 * Y p.2 p.2), Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Trace of an included observable scales by `q^{#(Γ \ A)}`. -/
theorem trace_inclusion_eq_pow_mul_trace {A Γ : Finset (Lattice D)}
    (h : A ⊆ Γ) (X : LocalAlg A q) :
    (TauCeti.QuantumSpin.inclusion h X).trace = (q : ℂ) ^ #(Γ \ A) * X.trace := by
  rw [← TauCeti.QuantumSpin.trace_partialTrace h, TauCeti.QuantumSpin.partialTrace_inclusion,
    Matrix.trace_smul, smul_eq_mul]
  congr 1
  have hcard : Fintype.card {i : Γ // (i : Lattice D) ∉ A} = #(Γ \ A) := by
    let e : {i : Γ // (i : Lattice D) ∉ A} ≃ ↥(Γ \ A) :=
      { toFun := fun i ↦ ⟨i.1.1, Finset.mem_sdiff.mpr ⟨i.1.2, i.2⟩⟩
        invFun := fun i ↦ ⟨⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩, (Finset.mem_sdiff.mp i.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
  simp [hcard]

/-- Multiplicativity of the unperturbed partition function across disjoint regions. -/
theorem Z0_union_of_disjoint (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {A B : Finset (Lattice D)} (hd : Disjoint A B) (β : ℝ) :
    Z0 h (A ∪ B) β = Z0 h A β * Z0 h B β := by
  rw [Z0_def, Z0_def, Z0_def, H0_union_of_disjoint h hd, smul_add, neg_add, ← inclusion_real_smul,
    ← inclusion_real_smul, ← map_neg, ← map_neg,
    matrix_exp_add_of_commute
      (TauCeti.QuantumSpin.commute_inclusion_inclusion Finset.subset_union_left
        Finset.subset_union_right hd _ _),
    TauCeti.QuantumSpin.exp_inclusion, TauCeti.QuantumSpin.exp_inclusion,
    trace_inclusion_mul_inclusion_of_disjoint _ _ hd rfl]

/-- Product representation of `Z0 h Λ β` over individual sites. -/
theorem Z0_eq_prod (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (Λ : Finset (Lattice D)) (β : ℝ) :
    Z0 h Λ β = ∏ x ∈ Λ, (NormedSpace.exp (-(β • h x))).trace := by
  induction Λ using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hd : Disjoint ({x} : Finset (Lattice D)) s := Finset.disjoint_singleton_left.mpr hx
    rw [← Finset.singleton_union, Z0_union_of_disjoint h hd β, Z0_singleton, ih,
      Finset.prod_union hd, Finset.prod_singleton]

private lemma complex_pos_re_im {z : ℂ} (hz : (0 : ℂ) < z) : 0 < z.re ∧ z.im = 0 := by
  have hle := Complex.le_def.mp hz.le
  simp only [Complex.zero_re, Complex.zero_im] at hle
  have him : z.im = 0 := hle.2.symm
  exact ⟨lt_of_le_of_ne hle.1 fun h0 ↦ hz.ne' (Complex.ext h0.symm him), him⟩

/-- Positivity and reality of `Z0 h Λ β` when `h` is Hermitian and `q ≠ 0`. -/
theorem Z0_pos [NeZero q] {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    (hh : ∀ x, (h x).IsHermitian) (Λ : Finset (Lattice D)) (β : ℝ) :
    0 < (Z0 h Λ β).re ∧ (Z0 h Λ β).im = 0 := by
  rw [Z0_def]
  exact complex_pos_re_im (((isHermitian_H0 hh Λ).smul (IsSelfAdjoint.all β)).neg.trace_exp_pos)

/-- Nonvanishing of `Z0 h Λ β`. -/
theorem Z0_ne_zero [NeZero q] {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    (hh : ∀ x, (h x).IsHermitian) (Λ : Finset (Lattice D)) (β : ℝ) : Z0 h Λ β ≠ 0 :=
  fun h0 ↦ by have := (Z0_pos hh Λ β).1; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this

/-- `Z0 h Λ β` equals the complex coercion of its real part. -/
theorem Z0_ofReal_re [NeZero q] {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    (hh : ∀ x, (h x).IsHermitian) (Λ : Finset (Lattice D)) (β : ℝ) :
    ((Z0 h Λ β).re : ℂ) = Z0 h Λ β :=
  Complex.ext rfl (Z0_pos hh Λ β).2.symm

/-- Positivity and reality of `Z R h v Λ β` when `h` and `v` are Hermitian and `q ≠ 0`. -/
theorem Z_pos [NeZero q] {R : ℕ} {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (v x).IsHermitian)
    (Λ : Finset (Lattice D)) (β : ℝ) :
    0 < (Z R h v Λ β).re ∧ (Z R h v Λ β).im = 0 := by
  rw [Z_def]
  exact complex_pos_re_im (((isHermitian_H hh hv Λ).smul (IsSelfAdjoint.all β)).neg.trace_exp_pos)

/-- Nonvanishing of `Z R h v Λ β`. -/
theorem Z_ne_zero [NeZero q] {R : ℕ} {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (v x).IsHermitian)
    (Λ : Finset (Lattice D)) (β : ℝ) : Z R h v Λ β ≠ 0 :=
  fun h0 ↦ by have := (Z_pos hh hv Λ β).1; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this

/-- `Z R h v Λ β` equals the complex coercion of its real part. -/
theorem Z_ofReal_re [NeZero q] {R : ℕ} {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (v x).IsHermitian)
    (Λ : Finset (Lattice D)) (β : ℝ) :
    ((Z R h v Λ β).re : ℂ) = Z R h v Λ β :=
  Complex.ext rfl (Z_pos hh hv Λ β).2.symm

private lemma exp_toEuclideanLin_eq_self_of_ker {B : Matrix (Fin q) (Fin q) ℂ}
    {Ω : EuclideanSpace ℂ (Fin q)} (hΩ : B.toEuclideanLin Ω = 0) :
    (NormedSpace.exp B).toEuclideanLin Ω = Ω := by
  have hpow : ∀ k : ℕ, (B ^ k).toEuclideanLin Ω = if k = 0 then Ω else 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k _ =>
      rw [pow_succ, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      change (B ^ k).toEuclideanLin (B.toEuclideanLin Ω) = 0
      rw [hΩ, map_zero]
  let ev : Matrix (Fin q) (Fin q) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin q) :=
    { toFun := fun M ↦ M.toEuclideanLin Ω
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hcont : Continuous ev :=
    (ContinuousLinearMap.apply ℂ _ Ω).continuous.comp
      (LinearMap.continuous_of_finiteDimensional
        (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap)
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • (B ^ k).toEuclideanLin Ω)
      ((NormedSpace.exp B).toEuclideanLin Ω) := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).map ev.toAddMonoidHom hcont
    exact h.congr_fun fun k ↦ by simp [ev]
  have hsingle : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • (B ^ k).toEuclideanLin Ω) Ω :=
    (hasSum_ite_eq (0 : ℕ) Ω).congr_fun fun k ↦ by
      rw [hpow k]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk]
  exact hsum.unique hsingle

private lemma one_le_re_trace_exp_of_isGappedOnSite {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : IsGappedOnSite A) (β : ℝ) :
    1 ≤ (NormedSpace.exp (-(β • A))).trace.re ∧ (NormedSpace.exp (-(β • A))).trace.im = 0 := by
  obtain ⟨hpsd, Ω, hΩnorm, hΩker, _⟩ := (isGappedOnSite_def A).mp hA
  let B : Matrix (Fin q) (Fin q) ℂ := -(β • A)
  have hB : B.IsHermitian := (hpsd.isHermitian.smul (IsSelfAdjoint.all β)).neg
  have hBΩ : B.toEuclideanLin Ω = 0 := by
    change (-((β : ℂ) • A)).toEuclideanLin Ω = 0
    rw [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, hΩker, smul_zero, neg_zero]
  let Q : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j ↦ Ω i * star (Ω j)
  have hQ_herm : Q.IsHermitian := by
    ext i j; simp [Q, Matrix.conjTranspose_apply, mul_comm]
  have h1Q_psd : (1 - Q).PosSemidef := by
    rw [posSemidef_iff_inner_toEuclideanLin_nonneg]
    refine ⟨Matrix.isHermitian_one.sub hQ_herm, fun ψ ↦ ?_⟩
    have hinnerQ : ⟪ψ, Q.toEuclideanLin ψ⟫_ℂ = ⟪ψ, Ω⟫_ℂ * ⟪Ω, ψ⟫_ℂ := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      simp only [dotProduct, mulVec, Q, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply',
        Pi.star_apply, RCLike.star_def, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hinner1 : ⟪ψ, (1 - Q).toEuclideanLin ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ - ⟪ψ, Ω⟫_ℂ * ⟪Ω, ψ⟫_ℂ := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, hinnerQ]; simp
    have hcs : ‖⟪Ω, ψ⟫_ℂ‖ ≤ ‖ψ‖ := by
      calc ‖⟪Ω, ψ⟫_ℂ‖ ≤ ‖Ω‖ * ‖ψ‖ := norm_inner_le_norm Ω ψ
        _ = ‖ψ‖ := by rw [hΩnorm, one_mul]
    have hmul : (⟪ψ, Ω⟫_ℂ * ⟪Ω, ψ⟫_ℂ).re = ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 := by
      rw [← inner_conj_symm ψ Ω, RCLike.conj_mul]; norm_cast
    have hself : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hinner1, Complex.sub_re, hself, hmul]
    nlinarith [norm_nonneg ⟪Ω, ψ⟫_ℂ, norm_nonneg ψ]
  have hnonneg : (0 : ℂ) ≤ (NormedSpace.exp B * (1 - Q)).trace :=
    hB.trace_exp_mul_nonneg (Matrix.nonneg_iff_posSemidef.mpr h1Q_psd)
  have htrQ : (NormedSpace.exp B * Q).trace = 1 := by
    have h1 : (NormedSpace.exp B * Q).trace = ⟪Ω, (NormedSpace.exp B).toEuclideanLin Ω⟫_ℂ := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Q, Matrix.of_apply, dotProduct,
        mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, exp_toEuclideanLin_eq_self_of_ker hBΩ, inner_self_eq_norm_sq_to_K, hΩnorm]
    simp
  have hsplit : (NormedSpace.exp B).trace =
      (NormedSpace.exp B * Q).trace + (NormedSpace.exp B * (1 - Q)).trace := by
    rw [← Matrix.trace_add, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have hle := Complex.le_def.mp hnonneg
  simp only [Complex.zero_re, Complex.zero_im] at hle
  rw [hsplit, htrQ, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  exact ⟨by linarith [hle.1], by linarith [hle.2]⟩

/-- For gapped on-site Hamiltonians, the unperturbed partition function satisfies
`1 ≤ Re(Z^0_Λ)`. -/
theorem one_le_re_Z0 {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    (hh : ∀ x, IsGappedOnSite (h x)) (Λ : Finset (Lattice D)) (β : ℝ) :
    1 ≤ (Z0 h Λ β).re := by
  have hprod : 1 ≤ (Z0 h Λ β).re ∧ (Z0 h Λ β).im = 0 := by
    rw [Z0_eq_prod]
    induction Λ using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx]
      have hx1 := one_le_re_trace_exp_of_isGappedOnSite (hh x) β
      rw [Complex.mul_re, Complex.mul_im, hx1.2, ih.2]
      exact ⟨by nlinarith [hx1.1, ih.1], by ring⟩
  exact hprod.1

/-- Perturbed unperturbed partition function `Z̃^0_Γ = Tr exp(-β (H^0_Γ + W))` for `X ⊆ Γ`. -/
noncomputable def Z0_tilde (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {X : Finset (Lattice D)} (W : LocalAlg X q) (Γ : Finset (Lattice D)) (hX : X ⊆ Γ)
    (β : ℝ) : ℂ :=
  (NormedSpace.exp (-(β • (H0 h Γ + TauCeti.QuantumSpin.inclusion hX W)))).trace

/-- Definitional expansion of `Z0_tilde`. -/
theorem Z0_tilde_def (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {X : Finset (Lattice D)} (W : LocalAlg X q) (Γ : Finset (Lattice D)) (hX : X ⊆ Γ)
    (β : ℝ) :
    Z0_tilde h W Γ hX β =
      (NormedSpace.exp (-(β • (H0 h Γ + TauCeti.QuantumSpin.inclusion hX W)))).trace :=
  (rfl)

/-- Perturbed full partition function `Z̃_Λ = Tr exp(-β (H_Λ + W))` for `X ⊆ Λ`. -/
noncomputable def Z_tilde (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    {X : Finset (Lattice D)} (W : LocalAlg X q) (Λ : Finset (Lattice D)) (hX : X ⊆ Λ)
    (β : ℝ) : ℂ :=
  (NormedSpace.exp (-(β • (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W)))).trace

/-- Definitional expansion of `Z_tilde`. -/
theorem Z_tilde_def (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    {X : Finset (Lattice D)} (W : LocalAlg X q) (Λ : Finset (Lattice D)) (hX : X ⊆ Λ)
    (β : ℝ) :
    Z_tilde R h v W Λ hX β =
      (NormedSpace.exp (-(β • (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W)))).trace :=
  (rfl)

/-- `Z0_tilde` factorizes across a disjoint union `A ∪ B` when `X ⊆ A`. -/
theorem Z0_tilde_union_of_disjoint (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {X A B : Finset (Lattice D)} (W : LocalAlg X q) (hX : X ⊆ A) (hd : Disjoint A B) (β : ℝ) :
    Z0_tilde h W (A ∪ B) (hX.trans Finset.subset_union_left) β =
      Z0_tilde h W A hX β * Z0 h B β := by
  rw [Z0_tilde_def, Z0_tilde_def, Z0_def, H0_union_of_disjoint h hd]
  have hsum :
      TauCeti.QuantumSpin.inclusion Finset.subset_union_left (H0 h A) +
          TauCeti.QuantumSpin.inclusion Finset.subset_union_right (H0 h B) +
          TauCeti.QuantumSpin.inclusion (hX.trans Finset.subset_union_left) W =
        TauCeti.QuantumSpin.inclusion Finset.subset_union_left
            (H0 h A + TauCeti.QuantumSpin.inclusion hX W) +
          TauCeti.QuantumSpin.inclusion Finset.subset_union_right (H0 h B) := by
    rw [map_add, TauCeti.QuantumSpin.inclusion_inclusion]
    abel
  rw [hsum, smul_add, neg_add, ← inclusion_real_smul, ← inclusion_real_smul, ← map_neg, ← map_neg,
    matrix_exp_add_of_commute
      (TauCeti.QuantumSpin.commute_inclusion_inclusion Finset.subset_union_left
        Finset.subset_union_right hd _ _),
    TauCeti.QuantumSpin.exp_inclusion, TauCeti.QuantumSpin.exp_inclusion,
    trace_inclusion_mul_inclusion_of_disjoint _ _ hd rfl]

/-- Positivity and reality of `Z0_tilde h W Γ hX β`. -/
theorem Z0_tilde_pos [NeZero q] {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {X Γ : Finset (Lattice D)} {W : LocalAlg X q}
    (hh : ∀ x, (h x).IsHermitian) (hW : W.IsHermitian) (hX : X ⊆ Γ) (β : ℝ) :
    0 < (Z0_tilde h W Γ hX β).re ∧ (Z0_tilde h W Γ hX β).im = 0 := by
  rw [Z0_tilde_def]
  have hH : (H0 h Γ + TauCeti.QuantumSpin.inclusion hX W).IsHermitian :=
    (isHermitian_H0 hh Γ).add (hW.isSelfAdjoint.map _).isHermitian
  exact complex_pos_re_im ((hH.smul (IsSelfAdjoint.all β)).neg.trace_exp_pos)

/-- Nonvanishing of `Z0_tilde h W Γ hX β`. -/
theorem Z0_tilde_ne_zero [NeZero q] {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {X Γ : Finset (Lattice D)} {W : LocalAlg X q}
    (hh : ∀ x, (h x).IsHermitian) (hW : W.IsHermitian) (hX : X ⊆ Γ) (β : ℝ) :
    Z0_tilde h W Γ hX β ≠ 0 :=
  fun h0 ↦ by
    have := (Z0_tilde_pos hh hW hX β).1
    rw [h0, Complex.zero_re] at this
    exact lt_irrefl 0 this

/-- `Z0_tilde h W Γ hX β` equals the complex coercion of its real part. -/
theorem Z0_tilde_ofReal_re [NeZero q] {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {X Γ : Finset (Lattice D)} {W : LocalAlg X q}
    (hh : ∀ x, (h x).IsHermitian) (hW : W.IsHermitian) (hX : X ⊆ Γ) (β : ℝ) :
    ((Z0_tilde h W Γ hX β).re : ℂ) = Z0_tilde h W Γ hX β :=
  Complex.ext rfl (Z0_tilde_pos hh hW hX β).2.symm

/-- Positivity and reality of `Z_tilde R h v W Λ hX β`. -/
theorem Z_tilde_pos [NeZero q] {R : ℕ} {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {X Λ : Finset (Lattice D)} {W : LocalAlg X q}
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (v x).IsHermitian) (hW : W.IsHermitian)
    (hX : X ⊆ Λ) (β : ℝ) :
    0 < (Z_tilde R h v W Λ hX β).re ∧ (Z_tilde R h v W Λ hX β).im = 0 := by
  rw [Z_tilde_def]
  have hH : (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W).IsHermitian :=
    (isHermitian_H hh hv Λ).add (hW.isSelfAdjoint.map _).isHermitian
  exact complex_pos_re_im ((hH.smul (IsSelfAdjoint.all β)).neg.trace_exp_pos)

/-- Nonvanishing of `Z_tilde R h v W Λ hX β`. -/
theorem Z_tilde_ne_zero [NeZero q] {R : ℕ} {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {X Λ : Finset (Lattice D)} {W : LocalAlg X q}
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (v x).IsHermitian) (hW : W.IsHermitian)
    (hX : X ⊆ Λ) (β : ℝ) :
    Z_tilde R h v W Λ hX β ≠ 0 :=
  fun h0 ↦ by
    have := (Z_tilde_pos hh hv hW hX β).1
    rw [h0, Complex.zero_re] at this
    exact lt_irrefl 0 this

/-- `Z_tilde R h v W Λ hX β` equals the complex coercion of its real part. -/
theorem Z_tilde_ofReal_re [NeZero q] {R : ℕ} {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {X Λ : Finset (Lattice D)} {W : LocalAlg X q}
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (v x).IsHermitian) (hW : W.IsHermitian)
    (hX : X ⊆ Λ) (β : ℝ) :
    ((Z_tilde R h v W Λ hX β).re : ℂ) = Z_tilde R h v W Λ hX β :=
  Complex.ext rfl (Z_tilde_pos hh hv hW hX β).2.symm

/-- Expectation value of `A ∈ LocalAlg Λ q` in the perturbed finite-volume Gibbs state
associated to `H_Λ + W`. -/
noncomputable def gibbsExp_tilde [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    {X : Finset (Lattice D)} (W : LocalAlg X q) (Λ : Finset (Lattice D)) (hX : X ⊆ Λ)
    (hH : (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W).IsHermitian) (β : ℝ)
    (A : LocalAlg Λ q) : ℂ :=
  Matrix.gibbsState (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W) hH β A

/-- Definitional expansion of `gibbsExp_tilde`. -/
theorem gibbsExp_tilde_def [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    {X : Finset (Lattice D)} (W : LocalAlg X q) (Λ : Finset (Lattice D)) (hX : X ⊆ Λ)
    (hH : (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W).IsHermitian) (β : ℝ)
    (A : LocalAlg Λ q) :
    gibbsExp_tilde R h v W Λ hX hH β A =
      Matrix.gibbsState (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W) hH β A :=
  (rfl)

/-- Perturbed Gibbs expectation written as `Tr(A exp(-β (H_Λ + W))) / Z̃_Λ`. -/
theorem gibbsExp_tilde_eq_trace_mul_div [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    {X : Finset (Lattice D)} (W : LocalAlg X q) (Λ : Finset (Lattice D)) (hX : X ⊆ Λ)
    (hH : (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W).IsHermitian) (β : ℝ)
    (A : LocalAlg Λ q) :
    gibbsExp_tilde R h v W Λ hX hH β A =
      (A * NormedSpace.exp (-(β • (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W)))).trace /
        Z_tilde R h v W Λ hX β := by
  rw [gibbsExp_tilde, hH.gibbsState_apply, Matrix.trace_mul_comm, Z_tilde_def]

end TraceAndPartition

end Papers.arxiv_2508_15907

end
