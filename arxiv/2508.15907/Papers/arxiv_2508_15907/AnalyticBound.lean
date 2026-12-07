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

public import Mathlib.Analysis.Complex.Schwarz
public import Papers.arxiv_2508_15907.ClusterOperators
import PaperLib.Analysis.Matrix.LiebConcavity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Inclusion-Exclusion Decomposition, Yarotsky Analyticity Bounds, and Trace-Norm Estimates

Inclusion-exclusion expansions of `exp(-β H_Λ)` and `exp(-β (H_Λ + W))` into cluster operators
`T_op` and `T_tilde_op`, Gibbs numerator expansions over `Z0` and `Z0_tilde`, contraction
semigroup norm bounds via quadratic forms, Yarotsky's multivariate Schwarz lemma on polydisks,
operator-norm bounds for `T_op` (`lem:TInorm`) and `T_tilde_op` (`lem:LPPL-TInorm`), and
trace-norm bounds for cluster weights, matching Sections 3.2, 3.3, 3.5, and 4.1 of
`arXiv:2508.15907v2`.

## Main declarations

* Inclusion-exclusion and Gibbs numerator expansions: `inclusion_exclusion_finset`,
  `exp_neg_beta_H_eq_sum_T_op`, `exp_neg_beta_H_add_W_eq_sum_T_tilde_op`,
  `trace_mul_exp_div_Z0_eq_sum`, `trace_exp_div_Z0_eq_sum`,
  `trace_mul_exp_add_W_div_Z0_tilde_eq_sum`, `trace_exp_add_W_div_Z0_tilde_eq_sum`.
* Contraction semigroup and polydisk Schwarz lemma: `norm_exp_neg_smul_le_of_re_inner_ge`,
  `polydisk_schwarz_bound`.
* Cluster operator norm bounds: `norm_T_tilde_op_le`, `norm_T_op_le`.
* Trace-norm bounds: `norm_trace_mul_inclusion_exp_le`, `norm_trace_mul_T_op_div_Z0_le`,
  `exp_neg_le_re_Z0_tilde`, `norm_trace_mul_T_tilde_op_div_Z0_tilde_le`.

## Source correspondence

Formalizes `arXiv:2508.15907v2`:
* `sec:analytic` (inclusion-exclusion decomposition and `lem:TInorm`);
* `sec:cluster` (Gibbs numerator cluster expansion over `Z0`);
* `sec:pfmain` (trace-norm bound for unperturbed cluster weights);
* `sec:proof-LPPL` (`lem:LPPL-TInorm`, perturbed Gibbs expansion, lower bound on `Z0_tilde`,
  and trace-norm bound for perturbed cluster weights).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15907

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

/-! ### 1. Inclusion-Exclusion and Gibbs Numerator Expansions -/

section InclusionExclusion

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ K ∈ S.powerset, (-1 : ℤ) ^ #K = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun K₁ hK₁ K₂ hK₂ heq ↦ by
        have h1 : a ∉ K₁ := fun h ↦ ha (Finset.mem_powerset.mp hK₁ h)
        have h2 : a ∉ K₂ := fun h ↦ ha (Finset.mem_powerset.mp hK₂ h)
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
          congrArg (fun t ↦ t.erase a) heq)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun K hK ↦ ?_
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hK h)), pow_succ]; ring
    · rw [Finset.disjoint_left]
      intro K hK₁ hK₂
      obtain ⟨K', _, rfl⟩ := Finset.mem_image.mp hK₂
      exact ha (Finset.mem_powerset.mp hK₁ (Finset.mem_insert_self a K'))

/-- Inclusion-exclusion identity on finite sets:
`∑_{I ⊆ Γ} ∑_{M ⊆ I} (-1)^{|I| - |M|} f(M) = f(Γ)`. -/
theorem inclusion_exclusion_finset {α E : Type*} [AddCommGroup E]
    (f : Finset α → E) (Γ : Finset α) :
    ∑ I ∈ Γ.powerset, ∑ M ∈ I.powerset, ((-1 : ℤ) ^ (#I - #M)) • f M = f Γ := by
  classical
  have hinner : ∀ I ∈ Γ.powerset,
      ∑ M ∈ I.powerset, ((-1 : ℤ) ^ (#I - #M)) • f M =
        ∑ M ∈ Γ.powerset, if M ⊆ I then ((-1 : ℤ) ^ (#I - #M)) • f M else 0 := fun I hI ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext M
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hMI ↦ ⟨hMI.trans (Finset.mem_powerset.mp hI), hMI⟩, fun h ↦ h.2⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have houter : ∀ M ∈ Γ.powerset,
      (∑ I ∈ Γ.powerset, if M ⊆ I then ((-1 : ℤ) ^ (#I - #M)) • f M else 0) =
        if M = Γ then f M else 0 := fun M hM ↦ by
    have hMsub : M ⊆ Γ := Finset.mem_powerset.mp hM
    rw [← Finset.sum_filter, ← Finset.sum_smul]
    have hbij :
        ∑ I ∈ Γ.powerset.filter (fun I ↦ M ⊆ I), (-1 : ℤ) ^ (#I - #M) =
          ∑ K ∈ (Γ \ M).powerset, (-1 : ℤ) ^ #K := by
      refine Finset.sum_bij' (fun I _ ↦ I \ M) (fun K _ ↦ M ∪ K) ?_ ?_ ?_ ?_ ?_
      · intro I hI
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1) Subset.rfl)
      · intro K hK
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hMsub
          ((Finset.mem_powerset.mp hK).trans Finset.sdiff_subset)), Finset.subset_union_left⟩
      · intro I hI; exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hI).2
      · intro K hK
        exact Finset.union_sdiff_cancel_left
          (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hK))
      · intro I hI; rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hI).2]
    rw [hbij, sum_powerset_neg_one_pow_card]
    by_cases hMG : M = Γ
    · subst hMG; simp
    · have hne : Γ \ M ≠ ∅ := fun h ↦
        hMG (Finset.Subset.antisymm hMsub (Finset.sdiff_eq_empty_iff_subset.mp h))
      simp [hMG, hne]
  rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq']
  simp

variable {D q : ℕ}

private lemma zsmul_neg_one_pow_eq_smul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (n : ℕ) (x : E) :
    ((-1 : ℤ) ^ n) • x = ((-1 : ℂ) ^ n) • x := by
  rw [← Int.cast_smul_eq_zsmul ℂ]; simp

/-- Inclusion-exclusion expansion of `exp(-β (H_Λ + W))` into perturbed cluster operators
`T_tilde_op` (`sec:proof-LPPL`). -/
theorem exp_neg_beta_H_add_W_eq_sum_T_tilde_op (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X : Finset (Lattice D)} (W : LocalAlg X q) (Λ : Finset (Lattice D)) (hX : X ⊆ Λ) :
    NormedSpace.exp (-(β • (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W))) =
      ∑ I ∈ (regionInterior R Λ).powerset.attach,
        T_tilde_op R h v β W I.1 Λ hX
          (fun _ hx ↦ (mem_regionInterior.mp (Finset.mem_powerset.mp I.2 hx)).2) := by
  classical
  let f : Finset (Lattice D) → LocalAlg Λ q := fun M ↦
    if hM : M ⊆ regionInterior R Λ then
      NormedSpace.exp (-(β • (H0 h Λ + TauCeti.QuantumSpin.inclusion hX W +
        ∑ x ∈ M.attach,
          TauCeti.QuantumSpin.inclusion (mem_regionInterior.mp (hM x.2)).2 (v x.1))))
    else 0
  have hf_top : f (regionInterior R Λ) =
      NormedSpace.exp (-(β • (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W))) := by
    simp only [f, Subset.rfl, ↓reduceDIte, H_def, V_def]
    rw [add_right_comm]
  rw [← hf_top, ← inclusion_exclusion_finset f (regionInterior R Λ), ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [T_tilde_op_def, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hMsub : M.1 ⊆ regionInterior R Λ :=
    (Finset.mem_powerset.mp M.2).trans (Finset.mem_powerset.mp I.2)
  rw [zsmul_neg_one_pow_eq_smul]
  simp only [f, hMsub, ↓reduceDIte]

/-- Inclusion-exclusion expansion of `exp(-β H_Λ)` into cluster operators `T_op`
(`sec:analytic`). -/
theorem exp_neg_beta_H_eq_sum_T_op (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ : Finset (Lattice D)) :
    NormedSpace.exp (-(β • H R h v Λ)) =
      ∑ I ∈ (regionInterior R Λ).powerset.attach,
        T_op R h v β I.1 Λ
          (fun _ hx ↦ (mem_regionInterior.mp (Finset.mem_powerset.mp I.2 hx)).2) := by
  simpa only [map_zero, add_zero, T_tilde_op_zero] using
    exp_neg_beta_H_add_W_eq_sum_T_tilde_op R h v β (0 : LocalAlg ∅ q) Λ (Finset.empty_subset Λ)

private lemma Z0_eq_mul_sdiff (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {A Λ : Finset (Lattice D)} (hA : A ⊆ Λ) (β : ℝ) :
    Z0 h Λ β = Z0 h A β * Z0 h (Λ \ A) β := by
  conv_lhs => rw [← Finset.union_sdiff_of_subset hA]
  exact Z0_union_of_disjoint h Finset.disjoint_sdiff β

private lemma Z0_tilde_eq_mul_sdiff (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {X A Λ : Finset (Lattice D)} (W : LocalAlg X q) (hX : X ⊆ A) (hA : A ⊆ Λ) (β : ℝ) :
    Z0_tilde h W Λ (hX.trans hA) β = Z0_tilde h W A hX β * Z0 h (Λ \ A) β := by
  have hcast : ∀ (S T : Finset (Lattice D)) (heq : S = T) (hXS : X ⊆ S),
      Z0_tilde h W T (heq ▸ hXS) β = Z0_tilde h W S hXS β := by
    rintro S _ rfl _; rfl
  rw [← Z0_tilde_union_of_disjoint h W hX Finset.disjoint_sdiff β]
  exact hcast (A ∪ (Λ \ A)) Λ (Finset.union_sdiff_of_subset hA) (hX.trans Finset.subset_union_left)

/-- Cluster expansion of `Tr(O exp(-β H_Λ)) / Z^0_Λ` (`sec:cluster`). -/
theorem trace_mul_exp_div_Z0_eq_sum [NeZero q] (R : ℕ)
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {Ω Λ : Finset (Lattice D)} (hh : ∀ x, (h x).IsHermitian) (hΩ : Ω ⊆ Λ)
    (O : LocalAlg Ω q) :
    (TauCeti.QuantumSpin.inclusion hΩ O * NormedSpace.exp (-(β • H R h v Λ))).trace /
        Z0 h Λ β =
      ∑ I ∈ (regionInterior R Λ).powerset.attach,
        (TauCeti.QuantumSpin.inclusion Finset.subset_union_right O *
          T_op R h v β I.1 (regionClosure R Λ I.1 ∪ Ω)
            (fun _ hx ↦
              (latticeBall_subset_regionClosure R hx
                (mem_regionInterior.mp (Finset.mem_powerset.mp I.2 hx)).2).trans
                Finset.subset_union_left)).trace /
          Z0 h (regionClosure R Λ I.1 ∪ Ω) β := by
  rw [exp_neg_beta_H_eq_sum_T_op, Finset.mul_sum, Matrix.trace_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  set Γ := regionClosure R Λ I.1 ∪ Ω
  have hΓ : Γ ⊆ Λ := Finset.union_subset (regionClosure_subset_left R Λ I.1) hΩ
  have hsubΓ : ∀ x ∈ I.1, latticeBall R x ⊆ Γ := fun _ hx ↦
    (latticeBall_subset_regionClosure R hx
      (mem_regionInterior.mp (Finset.mem_powerset.mp I.2 hx)).2).trans Finset.subset_union_left
  have hmul :
      TauCeti.QuantumSpin.inclusion hΩ O *
          T_op R h v β I.1 Λ
            (fun _ hx ↦ (mem_regionInterior.mp (Finset.mem_powerset.mp I.2 hx)).2) =
        TauCeti.QuantumSpin.inclusion hΓ
            (TauCeti.QuantumSpin.inclusion Finset.subset_union_right O *
              T_op R h v β I.1 Γ hsubΓ) *
          TauCeti.QuantumSpin.inclusion Finset.sdiff_subset
            (NormedSpace.exp (-(β • H0 h (Λ \ Γ)))) := by
    rw [T_op_factor_H0 R h v β hsubΓ hΓ, ← mul_assoc, map_mul,
      TauCeti.QuantumSpin.inclusion_inclusion]
  rw [hmul, trace_inclusion_mul_inclusion_of_disjoint hΓ Finset.sdiff_subset Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset hΓ), ← Z0_def, Z0_eq_mul_sdiff h hΓ β]
  exact mul_div_mul_right _ _ (Z0_ne_zero hh (Λ \ Γ) β)

/-- Cluster expansion of `Z_Λ / Z^0_Λ` (`sec:cluster`, `O = 1`, `Ω = ∅`). -/
theorem trace_exp_div_Z0_eq_sum [NeZero q] (R : ℕ)
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ : Finset (Lattice D)) (hh : ∀ x, (h x).IsHermitian) :
    Z R h v Λ β / Z0 h Λ β =
      ∑ I ∈ (regionInterior R Λ).powerset.attach,
        (T_op R h v β I.1 (regionClosure R Λ I.1)
          (fun _ hx ↦
            latticeBall_subset_regionClosure R hx
              (mem_regionInterior.mp (Finset.mem_powerset.mp I.2 hx)).2)).trace /
          Z0 h (regionClosure R Λ I.1) β := by
  have h1 := trace_mul_exp_div_Z0_eq_sum R v β hh (Finset.empty_subset Λ) (1 : LocalAlg ∅ q)
  rw [map_one, one_mul, ← Z_def] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hcast : ∀ (S T : Finset (Lattice D)) (heq : S = T)
      (hsub : ∀ x ∈ I.1, latticeBall R x ⊆ S),
      (T_op R h v β I.1 S hsub).trace / Z0 h S β =
        (T_op R h v β I.1 T (heq ▸ hsub)).trace / Z0 h T β := by
    rintro S _ rfl _; rfl
  rw [map_one, one_mul]
  exact hcast (regionClosure R Λ I.1 ∪ ∅) (regionClosure R Λ I.1) (Finset.union_empty _) _

/-- Cluster expansion of `Tr(O exp(-β (H_Λ + W))) / Z̃^0_Λ` (`sec:proof-LPPL`). -/
theorem trace_mul_exp_add_W_div_Z0_tilde_eq_sum [NeZero q] (R : ℕ)
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X Ω Λ : Finset (Lattice D)} (W : LocalAlg X q)
    (hh : ∀ x, (h x).IsHermitian) (hX : X ⊆ Λ) (hΩ : Ω ⊆ Λ) (O : LocalAlg Ω q) :
    (TauCeti.QuantumSpin.inclusion hΩ O *
        NormedSpace.exp (-(β • (H R h v Λ + TauCeti.QuantumSpin.inclusion hX W)))).trace /
        Z0_tilde h W Λ hX β =
      ∑ I ∈ (regionInterior R Λ).powerset.attach,
        (TauCeti.QuantumSpin.inclusion
            (Finset.subset_union_right.trans Finset.subset_union_left) O *
          T_tilde_op R h v β W I.1 (regionClosure R Λ I.1 ∪ Ω ∪ X) Finset.subset_union_right
            (fun _ hx ↦
              (latticeBall_subset_regionClosure R hx
                (mem_regionInterior.mp (Finset.mem_powerset.mp I.2 hx)).2).trans
                (Finset.subset_union_left.trans Finset.subset_union_left))).trace /
          Z0_tilde h W (regionClosure R Λ I.1 ∪ Ω ∪ X) Finset.subset_union_right β := by
  rw [exp_neg_beta_H_add_W_eq_sum_T_tilde_op, Finset.mul_sum, Matrix.trace_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  set Γ := regionClosure R Λ I.1 ∪ Ω ∪ X
  have hΓ : Γ ⊆ Λ :=
    Finset.union_subset (Finset.union_subset (regionClosure_subset_left R Λ I.1) hΩ) hX
  have hsubΓ : ∀ x ∈ I.1, latticeBall R x ⊆ Γ := fun _ hx ↦
    (latticeBall_subset_regionClosure R hx
      (mem_regionInterior.mp (Finset.mem_powerset.mp I.2 hx)).2).trans
      (Finset.subset_union_left.trans Finset.subset_union_left)
  have hmul :
      TauCeti.QuantumSpin.inclusion hΩ O *
          T_tilde_op R h v β W I.1 Λ hX
            (fun _ hx ↦ (mem_regionInterior.mp (Finset.mem_powerset.mp I.2 hx)).2) =
        TauCeti.QuantumSpin.inclusion hΓ
            (TauCeti.QuantumSpin.inclusion
                (Finset.subset_union_right.trans Finset.subset_union_left) O *
              T_tilde_op R h v β W I.1 Γ Finset.subset_union_right hsubΓ) *
          TauCeti.QuantumSpin.inclusion Finset.sdiff_subset
            (NormedSpace.exp (-(β • H0 h (Λ \ Γ)))) := by
    rw [T_tilde_op_factor_H0 R h v β W
        (Finset.subset_union_right (s₁ := regionClosure R Λ I.1 ∪ Ω)) hsubΓ hΓ,
      ← mul_assoc, map_mul, TauCeti.QuantumSpin.inclusion_inclusion]
  rw [hmul, trace_inclusion_mul_inclusion_of_disjoint hΓ Finset.sdiff_subset Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset hΓ), ← Z0_def,
    Z0_tilde_eq_mul_sdiff h W Finset.subset_union_right hΓ β]
  exact mul_div_mul_right _ _ (Z0_ne_zero hh (Λ \ Γ) β)

/-- Cluster expansion of `Z̃_Λ / Z̃^0_Λ` (`sec:proof-LPPL`, `O = 1`, `Ω = ∅`). -/
theorem trace_exp_add_W_div_Z0_tilde_eq_sum [NeZero q] (R : ℕ)
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    {X Λ : Finset (Lattice D)} (W : LocalAlg X q)
    (hh : ∀ x, (h x).IsHermitian) (hX : X ⊆ Λ) :
    Z_tilde R h v W Λ hX β / Z0_tilde h W Λ hX β =
      ∑ I ∈ (regionInterior R Λ).powerset.attach,
        (T_tilde_op R h v β W I.1 (regionClosure R Λ I.1 ∪ X) Finset.subset_union_right
          (fun _ hx ↦
            (latticeBall_subset_regionClosure R hx
              (mem_regionInterior.mp (Finset.mem_powerset.mp I.2 hx)).2).trans
              Finset.subset_union_left)).trace /
          Z0_tilde h W (regionClosure R Λ I.1 ∪ X) Finset.subset_union_right β := by
  have h1 := trace_mul_exp_add_W_div_Z0_tilde_eq_sum R v β W hh hX (Finset.empty_subset Λ)
    (1 : LocalAlg ∅ q)
  rw [map_one, one_mul, ← Z_tilde_def] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hcast : ∀ (S T : Finset (Lattice D)) (heq : S = T) (hXS : X ⊆ S)
      (hsub : ∀ x ∈ I.1, latticeBall R x ⊆ S),
      (T_tilde_op R h v β W I.1 S hXS hsub).trace / Z0_tilde h W S hXS β =
        (T_tilde_op R h v β W I.1 T (heq ▸ hXS) (heq ▸ hsub)).trace /
          Z0_tilde h W T (heq ▸ hXS) β := by
    rintro S _ rfl _ _; rfl
  rw [map_one, one_mul]
  exact hcast (regionClosure R Λ I.1 ∪ ∅ ∪ X) (regionClosure R Λ I.1 ∪ X)
    (by rw [Finset.union_empty]) Finset.subset_union_right _

end InclusionExclusion

/-! ### 2. Contraction Semigroup Bound and Yarotsky Polydisk Schwarz Lemma -/

section SemigroupAndSchwarz

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin ψ = A.toEuclideanLin (B.toEuclideanLin ψ) := by
  change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A * B) ψ =
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B ψ)
  rw [map_mul]; rfl

private lemma norm_toEuclideanLin_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖A.toEuclideanLin ψ‖ ≤ ‖A‖ * ‖ψ‖ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm ψ

/-- Contraction semigroup bound: if `Re ⟪ψ, B ψ⟫ ≥ c ‖ψ‖²` for all `ψ`, then
`‖exp(-β B)‖ ≤ exp(-β c)` for every `β ≥ 0`. -/
theorem norm_exp_neg_smul_le_of_re_inner_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} {c β : ℝ} (hβ : 0 ≤ β)
    (hB : ∀ ψ : EuclideanSpace ℂ ι, c * ‖ψ‖ ^ 2 ≤ (⟪ψ, B.toEuclideanLin ψ⟫_ℂ).re) :
    ‖NormedSpace.exp (-(β • B))‖ ≤ Real.exp (-β * c) := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun ψ ↦ ?_
  let evCLin : Matrix ι ι ℂ →ₗ[ℂ] EuclideanSpace ℂ ι :=
    { toFun := fun M ↦ M.toEuclideanLin ψ
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun r M ↦ by simp }
  let evC : Matrix ι ι ℂ →L[ℂ] EuclideanSpace ℂ ι := evCLin.toContinuousLinearMap
  let φ : ℝ → EuclideanSpace ℂ ι := fun t ↦ (NormedSpace.exp (-(t • B))).toEuclideanLin ψ
  have hφ_eq : ∀ t : ℝ, φ t = evC (NormedSpace.exp ((t : ℂ) • (-B))) := fun t ↦ by
    have hsmul : -(t • B) = (t : ℂ) • (-B) := by rw [Complex.coe_smul, smul_neg]
    change (NormedSpace.exp (-(t • B))).toEuclideanLin ψ =
      (NormedSpace.exp ((t : ℂ) • (-B))).toEuclideanLin ψ
    rw [hsmul]
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ((-B).toEuclideanLin (φ t)) t := fun t ↦ by
    have hφ_c : HasDerivAt (fun z : ℂ ↦ evC (NormedSpace.exp (z • (-B))))
        ((-B).toEuclideanLin (φ t)) (t : ℂ) := by
      have hev := evC.hasFDerivAt.comp_hasDerivAt (t : ℂ) (hasDerivAt_exp_smul_const' (-B) (t : ℂ))
      have hval : evC ((-B) * NormedSpace.exp ((t : ℂ) • (-B))) = (-B).toEuclideanLin (φ t) := by
        rw [hφ_eq]; exact toEuclideanLin_mul_apply _ _ _
      rwa [hval] at hev
    have hφ_r : HasDerivAt (fun u : ℝ ↦ evC (NormedSpace.exp ((u : ℂ) • (-B))))
        ((-B).toEuclideanLin (φ t)) t := by
      have hcomp := (hφ_c.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
        Complex.ofRealCLM.hasDerivAt
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using hcomp
    exact hφ_r.congr_of_eventuallyEq (Filter.Eventually.of_forall hφ_eq)
  have hnorm_deriv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ ↦ ‖φ u‖ ^ 2) (-2 * (⟪φ t, B.toEuclideanLin (φ t)⟫_ℂ).re) t := by
    intro t
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.inner ℂ (hφ_deriv t) (hφ_deriv t))
    have hre_eq :
        Complex.reCLM (⟪φ t, (-B).toEuclideanLin (φ t)⟫_ℂ + ⟪(-B).toEuclideanLin (φ t), φ t⟫_ℂ) =
          -2 * (⟪φ t, B.toEuclideanLin (φ t)⟫_ℂ).re := by
      change (⟪φ t, (-B).toEuclideanLin (φ t)⟫_ℂ + ⟪(-B).toEuclideanLin (φ t), φ t⟫_ℂ).re = _
      rw [Complex.add_re, ← inner_conj_symm ((-B).toEuclideanLin (φ t)) (φ t), Complex.conj_re]
      simp only [map_neg, LinearMap.neg_apply, inner_neg_right, Complex.neg_re]; ring
    rw [hre_eq] at h2
    exact h2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (φ u)).symm)
  let F : ℝ → ℝ := fun t ↦ Real.exp (2 * c * t) * ‖φ t‖ ^ 2
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F
        (2 * Real.exp (2 * c * t) *
          (c * ‖φ t‖ ^ 2 - (⟪φ t, B.toEuclideanLin (φ t)⟫_ℂ).re)) t := fun t ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * c * u) (2 * c) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * c)
    convert hlin.exp.mul (hnorm_deriv t) using 1; ring
  have hFβ : F β ≤ ‖ψ‖ ^ 2 := by
    have hanti := antitone_of_hasDerivAt_nonpos hF_deriv fun t ↦
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hB (φ t)))
    simpa [F, φ] using hanti hβ
  have hsq : ‖φ β‖ ^ 2 ≤ (Real.exp (-β * c) * ‖ψ‖) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hFβ (Real.exp_nonneg (-(2 * c * β)))
    have hcancel : Real.exp (-(2 * c * β)) * F β = ‖φ β‖ ^ 2 := by
      dsimp only [F]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hrhs : Real.exp (-(2 * c * β)) * ‖ψ‖ ^ 2 = (Real.exp (-β * c) * ‖ψ‖) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Yarotsky's multivariate Schwarz lemma on a polydisk (`Yarotsky2006`, Lemma 2): if `F` is
coordinatewise holomorphic on `|z_x| < R` (`x ∈ I`), uniformly bounded by `M` there, and vanishes
whenever any coordinate `z_y = 0` (`y ∈ I`), then
`‖F z‖ ≤ M * ∏_{y ∈ I} (‖z_y‖ / R)`. -/
theorem polydisk_schwarz_bound {α E : Type*} [DecidableEq α]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (I : Finset α) {R M : ℝ} (hR : 0 < R) (F : (α → ℂ) → E)
    (hdiff : ∀ x ∈ I, ∀ z : α → ℂ, (∀ y ∈ I, ‖z y‖ < R) →
      DifferentiableOn ℂ (fun w : ℂ ↦ F (Function.update z x w)) (Metric.ball 0 R))
    (hbound : ∀ z : α → ℂ, (∀ y ∈ I, ‖z y‖ < R) → ‖F z‖ ≤ M)
    (hzero : ∀ z : α → ℂ, (∀ y ∈ I, ‖z y‖ < R) → (∃ y ∈ I, z y = 0) → F z = 0)
    (z : α → ℂ) (hz : ∀ y ∈ I, ‖z y‖ < R) :
    ‖F z‖ ≤ M * ∏ y ∈ I, (‖z y‖ / R) := by
  induction I using Finset.induction_on generalizing F z with
  | empty => simpa using hbound z hz
  | @insert x s hx ih =>
    let g : ℂ → E := fun w ↦ F (Function.update z x w)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R) :=
      hdiff x (Finset.mem_insert_self x s) z hz
    have hz0 : ∀ y ∈ insert x s, ‖Function.update z x (0 : ℂ) y‖ < R := fun y hy ↦ by
      by_cases hyx : y = x
      · subst hyx; simpa using hR
      · simp [hyx, hz y hy]
    have hg0 : g 0 = 0 :=
      hzero (Function.update z x 0) hz0 ⟨x, Finset.mem_insert_self x s, by simp⟩
    set R₂ : ℝ := M * ∏ y ∈ s, (‖z y‖ / R)
    have hg_maps : Set.MapsTo g (Metric.ball 0 R) (Metric.closedBall (g 0) R₂) := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [Metric.mem_closedBall, hg0, dist_zero_right]
      let Fw : (α → ℂ) → E := fun u ↦ F (Function.update u x w)
      have hFw_mem : ∀ u : α → ℂ, (∀ y ∈ s, ‖u y‖ < R) →
          ∀ y ∈ insert x s, ‖Function.update u x w y‖ < R := fun u hu y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hys
        · simpa using hw
        · have hyx : y ≠ x := fun h ↦ hx (h ▸ hys)
          simpa [hyx] using hu y hys
      have hFw_diff : ∀ y ∈ s, ∀ u : α → ℂ, (∀ y' ∈ s, ‖u y'‖ < R) →
          DifferentiableOn ℂ (fun w' : ℂ ↦ Fw (Function.update u y w')) (Metric.ball 0 R) := by
        intro y hy u hu
        have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
        have hcomm : (fun w' : ℂ ↦ Fw (Function.update u y w')) =
            fun w' : ℂ ↦ F (Function.update (Function.update u x w) y w') := by
          funext w'; dsimp only [Fw]; rw [Function.update_comm hyx.symm]
        rw [hcomm]
        exact hdiff y (Finset.mem_insert_of_mem hy) (Function.update u x w) (hFw_mem u hu)
      have hFw_zero : ∀ u : α → ℂ, (∀ y ∈ s, ‖u y‖ < R) → (∃ y ∈ s, u y = 0) → Fw u = 0 := by
        intro u hu ⟨y, hys, huy⟩
        have hyx : y ≠ x := fun h ↦ hx (h ▸ hys)
        exact hzero (Function.update u x w) (hFw_mem u hu)
          ⟨y, Finset.mem_insert_of_mem hys, by simp [hyx, huy]⟩
      exact ih Fw hFw_diff (fun u hu ↦ hbound _ (hFw_mem u hu)) hFw_zero z
        (fun y hy ↦ hz y (Finset.mem_insert_of_mem hy))
    have hzx : z x ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; exact hz x (Finset.mem_insert_self x s)
    have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg_diff hg_maps hzx
    have hgzx : g (z x) = F z := by simp [g]
    rw [hgzx, hg0, dist_zero_right, dist_zero_right] at hschwarz
    calc ‖F z‖ ≤ R₂ / R * ‖z x‖ := hschwarz
      _ = M * ∏ y ∈ insert x s, (‖z y‖ / R) := by rw [Finset.prod_insert hx]; dsimp only [R₂]; ring

end SemigroupAndSchwarz

/-! ### 3. Operator-Norm Bounds for `T_op` and `T_tilde_op` (`lem:TInorm`, `lem:LPPL-TInorm`) -/

section ClusterNormBounds

variable {D q : ℕ}

private lemma norm_inclusion_le {A B : Finset (Lattice D)} (hsub : A ⊆ B) (M : LocalAlg A q) :
    ‖TauCeti.QuantumSpin.inclusion hsub M‖ ≤ ‖M‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun ψ ↦ ?_
  let e := TauCeti.QuantumSpin.configurationEquiv (S := Fin q) hsub
  let sl : ({i : B // (i : Lattice D) ∉ A} → Fin q) → EuclideanSpace ℂ (A → Fin q) :=
    fun ζ ↦ WithLp.toLp 2 fun σ₀ : A → Fin q ↦ ψ (e.symm (σ₀, ζ))
  have hmul_apply : ∀ (σ₀ : A → Fin q) (ζ : {i : B // (i : Lattice D) ∉ A} → Fin q),
      ((TauCeti.QuantumSpin.inclusion hsub M).toEuclideanLin ψ) (e.symm (σ₀, ζ)) =
        (M.toEuclideanLin (sl ζ)) σ₀ := fun σ₀ ζ ↦ by
    simp only [Matrix.toLpLin_apply, mulVec, dotProduct]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    have hkr : ∀ (η : {i : B // (i : Lattice D) ∉ A} → Fin q) (τ₀ : A → Fin q),
        TauCeti.QuantumSpin.inclusion hsub M (e.symm (σ₀, ζ)) (e.symm (τ₀, η)) =
          if ζ = η then M σ₀ τ₀ else 0 := fun η τ₀ ↦ by
      have hsubm :=
        congrFun (congrFun (TauCeti.QuantumSpin.submatrix_inclusion (S := Fin q) hsub M)
          (σ₀, ζ)) (τ₀, η)
      simpa [e, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] using hsubm
    simp_rw [hkr]
    rw [Finset.sum_eq_single ζ]
    · simp [sl]
    · intro η _ hη; simp [Ne.symm hη]
    · intro hnot; exact absurd (Finset.mem_univ ζ) hnot
  have hsq : ‖(TauCeti.QuantumSpin.inclusion hsub M).toEuclideanLin ψ‖ ^ 2 ≤ (‖M‖ * ‖ψ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    simp_rw [hmul_apply]
    have hsum_sl : ∑ ζ, ‖sl ζ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun ζ _ ↦ EuclideanSpace.norm_sq_eq (sl ζ)
    calc ∑ ζ, ∑ σ₀, ‖(M.toEuclideanLin (sl ζ)) σ₀‖ ^ 2
        = ∑ ζ, ‖M.toEuclideanLin (sl ζ)‖ ^ 2 :=
          Finset.sum_congr rfl fun ζ _ ↦ (EuclideanSpace.norm_sq_eq _).symm
      _ ≤ ∑ ζ, (‖M‖ * ‖sl ζ‖) ^ 2 := Finset.sum_le_sum fun ζ _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le M (sl ζ)) 2
      _ = ‖M‖ ^ 2 * ∑ ζ, ‖sl ζ‖ ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
      _ = (‖M‖ * ‖ψ‖) ^ 2 := by rw [hsum_sl, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma norm_inner_toEuclideanLin_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖⟪ψ, M.toEuclideanLin ψ⟫_ℂ‖ ≤ ‖M‖ * ‖ψ‖ ^ 2 := by
  calc ‖⟪ψ, M.toEuclideanLin ψ⟫_ℂ‖
      ≤ ‖ψ‖ * ‖M.toEuclideanLin ψ‖ := norm_inner_le_norm ψ (M.toEuclideanLin ψ)
    _ ≤ ‖ψ‖ * (‖M‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le M ψ) (norm_nonneg _)
    _ = ‖M‖ * ‖ψ‖ ^ 2 := by ring

private lemma norm_T_tilde_op_le_of_pos {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {β a : ℝ} {X I Γ : Finset (Lattice D)} (W : LocalAlg X q)
    (hβ : 0 ≤ β) (ha0 : 0 < a) (ha1 : a < 1)
    (hh : ∀ z, (h z).PosSemidef) (hfb : IsRelFormBounded R h v a)
    (hX : X ⊆ Γ) (hsub : ∀ x ∈ I, latticeBall R x ⊆ Γ) :
    ‖T_tilde_op R h v β W I Γ hX hsub‖ ≤ (2 * a) ^ #I * Real.exp (β * ‖W‖) := by
  let g : (M : {M // M ∈ I.powerset}) → (Lattice D → ℂ) → LocalAlg Γ q := fun M z ↦
    H0 h Γ + TauCeti.QuantumSpin.inclusion hX W +
      ∑ x ∈ M.1.attach,
        z x.1 • TauCeti.QuantumSpin.inclusion (hsub x.1 (Finset.mem_powerset.mp M.2 x.2)) (v x.1)
  let F : (Lattice D → ℂ) → LocalAlg Γ q := fun z ↦
    ∑ M ∈ I.powerset.attach, ((-1 : ℂ) ^ (#I - #M.1)) • NormedSpace.exp (-(β • g M z))
  have hF_one : F (fun _ ↦ 1) = T_tilde_op R h v β W I Γ hX hsub := by
    rw [T_tilde_op_def]; simp [F, g]
  have hF_diff : ∀ x ∈ I, ∀ z : Lattice D → ℂ, (∀ y ∈ I, ‖z y‖ < 1 / a) →
      DifferentiableOn ℂ (fun w : ℂ ↦ F (Function.update z x w)) (Metric.ball 0 (1 / a)) := by
    intro x _ z _
    have hexp_diff : Differentiable ℂ (NormedSpace.exp : LocalAlg Γ q → LocalAlg Γ q) :=
      fun A ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) A).differentiableAt
    refine Differentiable.differentiableOn (Differentiable.fun_sum fun M _ ↦ ?_)
    have hsmul_eq :
        (fun w : ℂ ↦ -(β • g M (Function.update z x w))) =
          fun w : ℂ ↦ -((β : ℂ) • g M (Function.update z x w)) := by
      funext w; rw [Complex.coe_smul]
    have hg_diff : Differentiable ℂ (fun w : ℂ ↦ g M (Function.update z x w)) := by
      refine (differentiable_const _).add (Differentiable.fun_sum fun y _ ↦ ?_)
      have hcoord : Differentiable ℂ (fun w : ℂ ↦ Function.update z x w y.1) := by
        by_cases hyx : y.1 = x
        · subst hyx; simp
        · simp [hyx]
      exact hcoord.smul_const _
    have harg : Differentiable ℂ (fun w : ℂ ↦ -(β • g M (Function.update z x w))) := by
      rw [hsmul_eq]; exact (hg_diff.const_smul (β : ℂ)).neg
    exact (hexp_diff.comp harg).const_smul ((-1 : ℂ) ^ (#I - #M.1))
  have hF_bound : ∀ z : Lattice D → ℂ, (∀ y ∈ I, ‖z y‖ < 1 / a) →
      ‖F z‖ ≤ (2 : ℝ) ^ #I * Real.exp (β * ‖W‖) := by
    intro z hz
    have hterm : ∀ M ∈ I.powerset.attach,
        ‖((-1 : ℂ) ^ (#I - #M.1)) • NormedSpace.exp (-(β • g M z))‖ ≤ Real.exp (β * ‖W‖) := by
      intro M _
      rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hre : ∀ ψ : EuclideanSpace ℂ (Γ → Fin q),
          (-‖W‖) * ‖ψ‖ ^ 2 ≤ (⟪ψ, (g M z).toEuclideanLin ψ⟫_ℂ).re := by
        intro ψ
        set Vsum : LocalAlg Γ q := ∑ x ∈ M.1.attach,
          z x.1 • TauCeti.QuantumSpin.inclusion (hsub x.1 (Finset.mem_powerset.mp M.2 x.2)) (v x.1)
        have hball_pos : (0 : ℝ) < (#(latticeBall R (0 : Lattice D)) : ℝ) :=
          Nat.cast_pos.mpr (card_latticeBall_pos R 0)
        have hVnorm : ‖⟪ψ, Vsum.toEuclideanLin ψ⟫_ℂ‖ ≤ (⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ).re := by
          rw [show Vsum = _ from rfl, map_sum, LinearMap.sum_apply, inner_sum]
          calc ‖∑ x ∈ M.1.attach,
                  ⟪ψ, (z x.1 • TauCeti.QuantumSpin.inclusion
                    (hsub x.1 (Finset.mem_powerset.mp M.2 x.2)) (v x.1)).toEuclideanLin ψ⟫_ℂ‖
              ≤ ∑ x ∈ M.1.attach,
                  ‖⟪ψ, (z x.1 • TauCeti.QuantumSpin.inclusion
                    (hsub x.1 (Finset.mem_powerset.mp M.2 x.2)) (v x.1)).toEuclideanLin ψ⟫_ℂ‖ :=
                norm_sum_le _ _
            _ ≤ ∑ x ∈ M.1.attach,
                  (1 / a) * ((a / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
                    (⟪ψ, (TauCeti.QuantumSpin.inclusion
                      (hsub x.1 (Finset.mem_powerset.mp M.2 x.2))
                      (H0 h (latticeBall R x.1))).toEuclideanLin ψ⟫_ℂ).re) :=
                Finset.sum_le_sum fun x _ ↦ by
                  rw [map_smul, LinearMap.smul_apply, inner_smul_right, norm_mul]
                  exact mul_le_mul (hz x.1 (Finset.mem_powerset.mp M.2 x.2)).le
                    (isRelFormBounded_inclusion hfb _ ψ) (norm_nonneg _) (by positivity)
            _ = (1 / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
                  ∑ x ∈ M.1.attach,
                    (⟪ψ, (TauCeti.QuantumSpin.inclusion
                      (hsub x.1 (Finset.mem_powerset.mp M.2 x.2))
                      (H0 h (latticeBall R x.1))).toEuclideanLin ψ⟫_ℂ).re := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [ha0.ne', hball_pos.ne']
            _ ≤ (1 / (#(latticeBall R (0 : Lattice D)) : ℝ)) *
                  ((#(latticeBall R (0 : Lattice D)) : ℝ) *
                    (⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ).re) :=
                mul_le_mul_of_nonneg_left
                  (sum_re_inner_H0_latticeBall_le hh
                    (fun x hx ↦ hsub x (Finset.mem_powerset.mp M.2 hx)) ψ) (by positivity)
            _ = (⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ).re := by field_simp [hball_pos.ne']
        have hWbound :
            (-‖W‖) * ‖ψ‖ ^ 2 ≤
              (⟪ψ, (TauCeti.QuantumSpin.inclusion hX W).toEuclideanLin ψ⟫_ℂ).re := by
          have h1 := (norm_inner_toEuclideanLin_le (TauCeti.QuantumSpin.inclusion hX W) ψ).trans
            (mul_le_mul_of_nonneg_right (norm_inclusion_le hX W) (sq_nonneg _))
          have h2 := Complex.abs_re_le_norm
            ⟪ψ, (TauCeti.QuantumSpin.inclusion hX W).toEuclideanLin ψ⟫_ℂ
          linarith [neg_abs_le (⟪ψ, (TauCeti.QuantumSpin.inclusion hX W).toEuclideanLin ψ⟫_ℂ).re]
        have hVre : -(⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ).re ≤ (⟪ψ, Vsum.toEuclideanLin ψ⟫_ℂ).re := by
          linarith [Complex.abs_re_le_norm ⟪ψ, Vsum.toEuclideanLin ψ⟫_ℂ,
            neg_abs_le (⟪ψ, Vsum.toEuclideanLin ψ⟫_ℂ).re]
        have hsplit : (⟪ψ, (g M z).toEuclideanLin ψ⟫_ℂ).re =
            (⟪ψ, (H0 h Γ).toEuclideanLin ψ⟫_ℂ).re +
            (⟪ψ, (TauCeti.QuantumSpin.inclusion hX W).toEuclideanLin ψ⟫_ℂ).re +
            (⟪ψ, Vsum.toEuclideanLin ψ⟫_ℂ).re := by
          simp only [g, Vsum, map_add, LinearMap.add_apply, inner_add_right, Complex.add_re]
        linarith
      simpa [mul_neg, neg_neg] using norm_exp_neg_smul_le_of_re_inner_ge hβ hre
    calc ‖F z‖
        ≤ ∑ M ∈ I.powerset.attach,
            ‖((-1 : ℂ) ^ (#I - #M.1)) • NormedSpace.exp (-(β • g M z))‖ := norm_sum_le _ _
      _ ≤ ∑ _M ∈ I.powerset.attach, Real.exp (β * ‖W‖) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ #I * Real.exp (β * ‖W‖) := by simp [Finset.card_powerset]
  have hF_zero : ∀ z : Lattice D → ℂ, (∀ y ∈ I, ‖z y‖ < 1 / a) →
      (∃ y ∈ I, z y = 0) → F z = 0 := by
    intro z _ ⟨y, hyI, hzy⟩
    dsimp only [F]
    rw [← Finset.sum_filter_add_sum_filter_not I.powerset.attach (fun M ↦ y ∈ M.1)]
    have hpair :
        ∑ M ∈ I.powerset.attach.filter (fun M ↦ y ∈ M.1),
            ((-1 : ℂ) ^ (#I - #M.1)) • NormedSpace.exp (-(β • g M z)) =
          -∑ M ∈ I.powerset.attach.filter (fun M ↦ y ∉ M.1),
            ((-1 : ℂ) ^ (#I - #M.1)) • NormedSpace.exp (-(β • g M z)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij'
        (fun M _ ↦ ⟨M.1.erase y, Finset.mem_powerset.mpr
          ((Finset.erase_subset y M.1).trans (Finset.mem_powerset.mp M.2))⟩)
        (fun M _ ↦ ⟨insert y M.1, Finset.mem_powerset.mpr
          (Finset.insert_subset hyI (Finset.mem_powerset.mp M.2))⟩)
        (fun M _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Finset.notMem_erase y M.1⟩)
        (fun M _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Finset.mem_insert_self y M.1⟩)
        (fun M hM ↦ Subtype.ext (Finset.insert_erase (Finset.mem_filter.mp hM).2))
        (fun M hM ↦ Subtype.ext (Finset.erase_insert (Finset.mem_filter.mp hM).2))
        fun M hM ↦ ?_
      have hyM : y ∈ M.1 := (Finset.mem_filter.mp hM).2
      let M' : {M // M ∈ I.powerset} :=
        ⟨M.1.erase y, Finset.mem_powerset.mpr
          ((Finset.erase_subset y M.1).trans (Finset.mem_powerset.mp M.2))⟩
      have hg_eq : g M z = g M' z := by
        dsimp only [g]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not M.1.attach (fun x ↦ x.1 = y)]
        have hfirst :
            ∑ x ∈ M.1.attach.filter (fun x ↦ x.1 = y),
              z x.1 • TauCeti.QuantumSpin.inclusion
                (hsub x.1 (Finset.mem_powerset.mp M.2 x.2)) (v x.1) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hzx : z x.1 = 0 := by rw [(Finset.mem_filter.mp hx).2, hzy]
            rw [hzx, zero_smul]
        rw [hfirst, zero_add]
        refine Finset.sum_bij'
          (fun x hx ↦ ⟨x.1, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩⟩)
          (fun x _ ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
          (fun _ _ ↦ Finset.mem_attach _ _)
          (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_erase.mp x.2).1⟩)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have hcard : #I - #M'.1 = (#I - #M.1) + 1 := by
        have hle : #M.1 ≤ #I := Finset.card_le_card (Finset.mem_powerset.mp M.2)
        have hpos : 0 < #M.1 := Finset.card_pos.mpr ⟨y, hyM⟩
        have herase : #M'.1 = #M.1 - 1 := Finset.card_erase_of_mem hyM
        omega
      change ((-1 : ℂ) ^ (#I - #M.1)) • NormedSpace.exp (-(β • g M z)) =
        -(((-1 : ℂ) ^ (#I - #M'.1)) • NormedSpace.exp (-(β • g M' z)))
      rw [hg_eq, hcard, pow_succ, mul_neg_one, neg_smul, neg_neg]
    rw [hpair, neg_add_cancel]
  have h1_lt : ∀ y ∈ I, ‖(1 : ℂ)‖ < 1 / a := fun _ _ ↦ by
    rw [norm_one, lt_div_iff₀ ha0, one_mul]; exact ha1
  have hschwarz := polydisk_schwarz_bound I (by positivity : 0 < 1 / a) F hF_diff hF_bound hF_zero
    (fun _ ↦ 1) h1_lt
  rw [hF_one] at hschwarz
  have hprod : ∏ _y ∈ I, (‖(1 : ℂ)‖ / (1 / a)) = a ^ #I := by simp
  rw [hprod] at hschwarz
  calc ‖T_tilde_op R h v β W I Γ hX hsub‖
      ≤ (2 : ℝ) ^ #I * Real.exp (β * ‖W‖) * a ^ #I := hschwarz
    _ = (2 * a) ^ #I * Real.exp (β * ‖W‖) := by rw [mul_pow]; ring

/-- Analyticity norm bound for perturbed cluster operators (`lem:LPPL-TInorm`):
`‖T̃_I^Γ‖ ≤ (2a)^{|I|} exp(β ‖W‖)`. -/
theorem norm_T_tilde_op_le {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {β a : ℝ} {X I Γ : Finset (Lattice D)} (W : LocalAlg X q)
    (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hh : ∀ z, (h z).PosSemidef) (hfb : IsRelFormBounded R h v a)
    (hX : X ⊆ Γ) (hsub : ∀ x ∈ I, latticeBall R x ⊆ Γ) :
    ‖T_tilde_op R h v β W I Γ hX hsub‖ ≤ (2 * a) ^ #I * Real.exp (β * ‖W‖) := by
  rcases ha0.eq_or_lt with rfl | ha_pos
  · have hev : ∀ᶠ a' in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖T_tilde_op R h v β W I Γ hX hsub‖ ≤ (2 * a') ^ #I * Real.exp (β * ‖W‖) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a' ha'
      have hfb' : IsRelFormBounded R h v a' := by
        rw [isRelFormBounded_def] at hfb ⊢
        refine ⟨hfb.1, fun x ψ ↦ (hfb.2 x ψ).trans ?_⟩
        have hre : 0 ≤ (⟪ψ, (H0 h (latticeBall R x)).toEuclideanLin ψ⟫_ℂ).re :=
          (posSemidef_iff_inner_toEuclideanLin_nonneg.mp (H0_posSemidef hh _)).2 ψ
        have hcoeff : (0 : ℝ) / (#(latticeBall R (0 : Lattice D)) : ℝ) ≤
            a' / (#(latticeBall R (0 : Lattice D)) : ℝ) := by
          rw [zero_div]; exact div_nonneg ha'.1.le (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hcoeff hre
      exact norm_T_tilde_op_le_of_pos W hβ ha'.1 ha'.2 hh hfb' hX hsub
    exact ge_of_tendsto ((Continuous.tendsto (by fun_prop) (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      hev
  · exact norm_T_tilde_op_le_of_pos W hβ ha_pos ha1 hh hfb hX hsub

/-- Analyticity norm bound for unperturbed cluster operators (`lem:TInorm`):
`‖T_I^Γ‖ ≤ (2a)^{|I|}`. -/
theorem norm_T_op_le {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {β a : ℝ} {I Γ : Finset (Lattice D)}
    (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hh : ∀ z, (h z).PosSemidef) (hfb : IsRelFormBounded R h v a)
    (hsub : ∀ x ∈ I, latticeBall R x ⊆ Γ) :
    ‖T_op R h v β I Γ hsub‖ ≤ (2 * a) ^ #I := by
  simpa only [T_tilde_op_zero, norm_zero, mul_zero, Real.exp_zero, mul_one] using
    norm_T_tilde_op_le (0 : LocalAlg ∅ q) hβ ha0 ha1 hh hfb (Finset.empty_subset Γ) hsub

end ClusterNormBounds

/-! ### 4. Trace-Norm Bounds for Cluster Weights (`sec:pfmain`, `sec:proof-LPPL`) -/

section TraceNormBounds

variable {D q : ℕ}

private lemma matrix_trace_eq_sum_inner {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι ι ℂ) (b : OrthonormalBasis κ ℂ (EuclideanSpace ℂ ι)) :
    M.trace = ∑ p : κ, ⟪b p, M.toEuclideanLin (b p)⟫_ℂ := by
  have h1 : M.trace = ∑ i : ι,
      ⟪EuclideanSpace.basisFun ι ℂ i, M.toEuclideanLin (EuclideanSpace.basisFun ι ℂ i)⟫_ℂ := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_toEuclideanLin_eq_dotProduct, dotProduct, Finset.sum_eq_single i]
    · simp [mulVec, dotProduct, EuclideanSpace.basisFun_apply]
    · intro j _ hji; simp [EuclideanSpace.basisFun_apply, Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1, ← LinearMap.trace_eq_sum_inner M.toEuclideanLin (EuclideanSpace.basisFun ι ℂ),
    LinearMap.trace_eq_sum_inner M.toEuclideanLin b]

/-- Trace-norm estimate for a product `O * (T ⊗ E)` on a disjoint decomposition `A ⊔ B = Γ`
with positive semidefinite `E`:
`‖Tr(O (T ⊗ E))‖ ≤ ‖O‖ ‖T‖ q^{|A|} Re(Tr E)`. -/
theorem norm_trace_mul_inclusion_exp_le {A B Γ : Finset (Lattice D)}
    (hA : A ⊆ Γ) (hB : B ⊆ Γ) (hd : Disjoint A B) (hAB : A ∪ B = Γ)
    (O : LocalAlg Γ q) (T : LocalAlg A q) (E : LocalAlg B q) (hE : E.PosSemidef) :
    ‖(O * (TauCeti.QuantumSpin.inclusion hA T * TauCeti.QuantumSpin.inclusion hB E)).trace‖ ≤
      ‖O‖ * ‖T‖ * (q : ℝ) ^ #A * E.trace.re := by
  have hE_tr : E.trace.re = ∑ j : B → Fin q, hE.isHermitian.eigenvalues j := by
    rw [hE.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
  have hE_tr_nonneg : 0 ≤ E.trace.re := by
    rw [hE_tr]; exact Finset.sum_nonneg fun j _ ↦ hE.eigenvalues_nonneg j
  rcases isEmpty_or_nonempty (Γ → Fin q) with _ | _
  · have htr0 :
        (O * (TauCeti.QuantumSpin.inclusion hA T * TauCeti.QuantumSpin.inclusion hB E)).trace =
          0 := by simp [Matrix.trace]
    rw [htr0, norm_zero]; positivity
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
    ext i; simp [e, eComp, TauCeti.QuantumSpin.configurationEquiv_apply_snd]
  have : Nonempty ((A → Fin q) × (B → Fin q)) := Equiv.nonempty e.symm
  let φ := hE.isHermitian.eigenvectorBasis
  let v : (A → Fin q) × (B → Fin q) → EuclideanSpace ℂ (Γ → Fin q) := fun p ↦
    WithLp.toLp 2 fun σ : Γ → Fin q ↦ if (e σ).1 = p.1 then (φ p.2).ofLp (e σ).2 else 0
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro p₁ p₂
    simp only [PiLp.inner_apply, RCLike.inner_apply', v]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    by_cases h1 : p₁.1 = p₂.1
    · rw [Finset.sum_eq_single p₁.1]
      · simp only [↓reduceIte, h1]
        have hinner : ∑ x : B → Fin q, starRingEnd ℂ ((φ p₁.2).ofLp x) * (φ p₂.2).ofLp x =
            ⟪φ p₁.2, φ p₂.2⟫_ℂ := by simp [PiLp.inner_apply, mul_comm]
        rw [hinner, orthonormal_iff_ite.mp φ.orthonormal]
        by_cases h2 : p₁.2 = p₂.2
        · have hp : p₁ = p₂ := Prod.ext h1 h2; simp [hp]
        · have hp : p₁ ≠ p₂ := fun h ↦ h2 (congrArg Prod.snd h); simp [h2, hp]
      · intro a _ ha; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have hp : p₁ ≠ p₂ := fun h ↦ h1 (congrArg Prod.fst h)
      simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      by_cases ha : a = p₁.1
      · simp [ha, h1]
      · simp [ha]
  have hcard : Fintype.card ((A → Fin q) × (B → Fin q)) =
      Module.finrank ℂ (EuclideanSpace ℂ (Γ → Fin q)) := by
    rw [finrank_euclideanSpace, Fintype.card_congr e.symm]
  let b : OrthonormalBasis ((A → Fin q) × (B → Fin q)) ℂ (EuclideanSpace ℂ (Γ → Fin q)) :=
    (basisOfOrthonormalOfCardEqFinrank hv_ortho hcard).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hb_apply : ∀ p, b p = v p := fun p ↦ by
    change ((basisOfOrthonormalOfCardEqFinrank hv_ortho hcard).toOrthonormalBasis _ : _ → _) p = _
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hE_eigen : ∀ p : (A → Fin q) × (B → Fin q),
      (TauCeti.QuantumSpin.inclusion hB E).toEuclideanLin (v p) =
        (hE.isHermitian.eigenvalues p.2 : ℂ) • v p := fun p ↦ by
    apply PiLp.ext fun σ ↦ ?_
    simp only [Matrix.toLpLin_apply, mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, v]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinc : ∀ (a : A → Fin q) (c : B → Fin q),
        TauCeti.QuantumSpin.inclusion hB E σ (e.symm (a, c)) =
          if (e σ).1 = a then E (e σ).2 c else 0 := fun a c ↦ by
      rw [TauCeti.QuantumSpin.inclusion_apply, ← hsnd σ, ← hsnd (e.symm (a, c)),
        Equiv.apply_symm_apply]
      have hcond : (∀ i : Γ, (i : Lattice D) ∉ B → σ i = e.symm (a, c) i) ↔ (e σ).1 = a := by
        constructor
        · intro h; rw [hfst]; funext i
          have hi := h ⟨i.1, hA i.2⟩ (Finset.disjoint_left.mp hd i.2)
          have hfst' : Finset.restrict₂ (π := fun _ ↦ Fin q) hA (e.symm (a, c)) = a := by
            rw [← hfst]; simp
          simpa [Finset.restrict₂] using hi.trans (congrFun hfst' i)
        · intro h i hiB
          have hiA : (i : Lattice D) ∈ A := (Finset.mem_union.mp (hAB ▸ i.2)).resolve_right hiB
          rw [hfst] at h
          have hfst' : Finset.restrict₂ (π := fun _ ↦ Fin q) hA (e.symm (a, c)) = a := by
            rw [← hfst]; simp
          simpa [Finset.restrict₂] using
            (congrFun h ⟨i.1, hiA⟩).trans (congrFun hfst' ⟨i.1, hiA⟩).symm
      simp only [hcond]
    simp_rw [hinc, Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single (e σ).1]
    · simp only [↓reduceIte]
      by_cases hσ : (e σ).1 = p.1
      · simp only [hσ, ↓reduceIte]
        simpa [mulVec, dotProduct, φ, Algebra.smul_def] using
          congrFun (hE.isHermitian.mulVec_eigenvectorBasis p.2) (e σ).2
      · simp [hσ]
    · intro a _ ha; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm ha]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [matrix_trace_eq_sum_inner _ b]
  have hterm : ∀ p : (A → Fin q) × (B → Fin q),
      ⟪b p, (O * (TauCeti.QuantumSpin.inclusion hA T *
        TauCeti.QuantumSpin.inclusion hB E)).toEuclideanLin (b p)⟫_ℂ =
        (hE.isHermitian.eigenvalues p.2 : ℂ) *
          ⟪v p, (O * TauCeti.QuantumSpin.inclusion hA T).toEuclideanLin (v p)⟫_ℂ := fun p ↦ by
    rw [hb_apply, ← Matrix.mul_assoc, toEuclideanLin_mul_apply, hE_eigen, map_smul,
      inner_smul_right]
  simp_rw [hterm]
  calc ‖∑ p : (A → Fin q) × (B → Fin q),
          (hE.isHermitian.eigenvalues p.2 : ℂ) *
            ⟪v p, (O * TauCeti.QuantumSpin.inclusion hA T).toEuclideanLin (v p)⟫_ℂ‖
      ≤ ∑ p : (A → Fin q) × (B → Fin q),
          ‖(hE.isHermitian.eigenvalues p.2 : ℂ) *
            ⟪v p, (O * TauCeti.QuantumSpin.inclusion hA T).toEuclideanLin (v p)⟫_ℂ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p : (A → Fin q) × (B → Fin q), hE.isHermitian.eigenvalues p.2 * (‖O‖ * ‖T‖) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hE.eigenvalues_nonneg p.2)]
        have hv1 : ‖v p‖ = 1 := hv_ortho.1 p
        have hinner :
            ‖⟪v p, (O * TauCeti.QuantumSpin.inclusion hA T).toEuclideanLin (v p)⟫_ℂ‖ ≤
              ‖O‖ * ‖T‖ := by
          calc _ ≤ ‖O * TauCeti.QuantumSpin.inclusion hA T‖ * ‖v p‖ ^ 2 :=
                norm_inner_toEuclideanLin_le _ _
            _ = ‖O * TauCeti.QuantumSpin.inclusion hA T‖ := by rw [hv1]; ring
            _ ≤ ‖O‖ * ‖TauCeti.QuantumSpin.inclusion hA T‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ ‖O‖ * ‖T‖ := mul_le_mul_of_nonneg_left (norm_inclusion_le hA T) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left hinner (hE.eigenvalues_nonneg p.2)
    _ = ‖O‖ * ‖T‖ * (q : ℝ) ^ #A * E.trace.re := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.sum_mul, ← hE_tr, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]; ring

/-- Trace-norm bound on unperturbed cluster weights (`sec:pfmain`):
`‖Tr(O T_I^{\overline{I} ∪ Ω}) / Z^0_{\overline{I} ∪ Ω}‖ ≤ ‖O‖ (2a q^{(2R+1)^D})^{|I|}`. -/
theorem norm_trace_mul_T_op_div_Z0_le [NeZero q] {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {β a : ℝ} {I Ω Λ : Finset (Lattice D)}
    (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hh : ∀ z, IsGappedOnSite (h z)) (hfb : IsRelFormBounded R h v a)
    (hI : I ⊆ regionInterior R Λ) (O : LocalAlg Ω q) :
    ‖(TauCeti.QuantumSpin.inclusion Finset.subset_union_right O *
        T_op R h v β I (regionClosure R Λ I ∪ Ω)
          (fun _ hx ↦
            (latticeBall_subset_regionClosure R hx (mem_regionInterior.mp (hI hx)).2).trans
              Finset.subset_union_left)).trace /
        Z0 h (regionClosure R Λ I ∪ Ω) β‖ ≤
      ‖O‖ * (2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) ^ #I := by
  set C := regionClosure R Λ I
  have hsubC : ∀ x ∈ I, latticeBall R x ⊆ C := fun _ hx ↦
    latticeBall_subset_regionClosure R hx (mem_regionInterior.mp (hI hx)).2
  have hE_psd : (NormedSpace.exp (-(β • H0 h (Ω \ C)))).PosSemidef :=
    (((isHermitian_H0 (fun z ↦ (hh z).isHermitian) (Ω \ C)).smul
      (IsSelfAdjoint.all β)).neg).posDef_exp.posSemidef
  have hZ0C_pos := (Z0_pos (fun z ↦ (hh z).isHermitian) C β).1
  have hZ0s_pos := (Z0_pos (fun z ↦ (hh z).isHermitian) (Ω \ C) β).1
  have hnum :
      ‖(TauCeti.QuantumSpin.inclusion Finset.subset_union_right O *
          T_op R h v β I (C ∪ Ω) (fun x hx ↦ (hsubC x hx).trans Finset.subset_union_left)).trace‖ ≤
        ‖O‖ * (2 * a) ^ #I * (q : ℝ) ^ #C * (Z0 h (Ω \ C) β).re := by
    rw [T_op_union_right R h v β (Ω := Ω) hsubC]
    have htr := norm_trace_mul_inclusion_exp_le Finset.subset_union_left
      (Finset.sdiff_subset.trans Finset.subset_union_right) Finset.disjoint_sdiff
      Finset.union_sdiff_self_eq_union (TauCeti.QuantumSpin.inclusion Finset.subset_union_right O)
      (T_op R h v β I C hsubC) (NormedSpace.exp (-(β • H0 h (Ω \ C)))) hE_psd
    rw [norm_inclusion, ← Z0_def] at htr
    have hT := norm_T_op_le hβ ha0 ha1 (fun z ↦ (hh z).posSemidef) hfb hsubC
    calc _ ≤ ‖O‖ * ‖T_op R h v β I C hsubC‖ * (q : ℝ) ^ #C * (Z0 h (Ω \ C) β).re := htr
      _ ≤ ‖O‖ * (2 * a) ^ #I * (q : ℝ) ^ #C * (Z0 h (Ω \ C) β).re := by
          have := hZ0s_pos.le; gcongr
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hpow : (q : ℝ) ^ #C ≤ ((q : ℝ) ^ ((2 * R + 1) ^ D)) ^ #I := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hq1 (card_regionClosure_le R Λ I)
  have hden_norm : ‖Z0 h (C ∪ Ω) β‖ = (Z0 h C β).re * (Z0 h (Ω \ C) β).re := by
    have hden_eq : Z0 h (C ∪ Ω) β = Z0 h C β * Z0 h (Ω \ C) β := by
      rw [← Finset.union_sdiff_self_eq_union, Z0_union_of_disjoint h Finset.disjoint_sdiff β]
    conv_lhs =>
      rw [hden_eq, norm_mul, ← Z0_ofReal_re (fun z ↦ (hh z).isHermitian) C β,
        ← Z0_ofReal_re (fun z ↦ (hh z).isHermitian) (Ω \ C) β]
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hZ0C_pos.le,
      Real.norm_of_nonneg hZ0s_pos.le]
  rw [norm_div, hden_norm]
  calc _ ≤ (‖O‖ * (2 * a) ^ #I * (q : ℝ) ^ #C * (Z0 h (Ω \ C) β).re) /
            ((Z0 h C β).re * (Z0 h (Ω \ C) β).re) :=
          div_le_div_of_nonneg_right hnum (mul_nonneg hZ0C_pos.le hZ0s_pos.le)
    _ = (‖O‖ * (2 * a) ^ #I * (q : ℝ) ^ #C) / (Z0 h C β).re :=
          mul_div_mul_right _ _ hZ0s_pos.ne'
    _ ≤ ‖O‖ * (2 * a) ^ #I * (q : ℝ) ^ #C := div_le_self (by positivity) (one_le_re_Z0 hh C β)
    _ ≤ ‖O‖ * (2 * a) ^ #I * ((q : ℝ) ^ ((2 * R + 1) ^ D)) ^ #I := by gcongr
    _ = ‖O‖ * (2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) ^ #I := by simp only [mul_pow]; ring

/-- Lower bound on the perturbed unperturbed partition function `Z̃^0_Γ` (`sec:proof-LPPL`):
`exp(-β ‖W‖) ≤ Re(Z̃^0_Γ)`. -/
theorem exp_neg_le_re_Z0_tilde {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {X Γ : Finset (Lattice D)} {W : LocalAlg X q} {β : ℝ}
    (hβ : 0 ≤ β) (hh : ∀ z, IsGappedOnSite (h z)) (hW : W.IsHermitian) (hX : X ⊆ Γ) :
    Real.exp (-(β * ‖W‖)) ≤ (Z0_tilde h W Γ hX β).re := by
  let A : LocalAlg Γ q := -(β • H0 h Γ) + ((-(β * ‖W‖) : ℝ) : ℂ) • (1 : LocalAlg Γ q)
  let B : LocalAlg Γ q := -(β • (H0 h Γ + TauCeti.QuantumSpin.inclusion hX W))
  have h1_herm : ∀ r : ℝ, ((r : ℂ) • (1 : LocalAlg Γ q)).IsHermitian := fun r ↦ by
    rw [Matrix.isHermitian_iff_isSelfAdjoint]
    exact IsSelfAdjoint.smul (Complex.conj_ofReal r) Matrix.isHermitian_one.isSelfAdjoint
  have hA_herm : A.IsHermitian :=
    ((isHermitian_H0 (fun z ↦ (hh z).isHermitian) Γ).smul (IsSelfAdjoint.all β)).neg.add
      (h1_herm (-(β * ‖W‖)))
  have hAB : A ≤ B := by
    rw [Matrix.le_iff]
    have hdiff : B - A = (β : ℂ) • ((((‖W‖ : ℝ) : ℂ) • (1 : LocalAlg Γ q)) -
        TauCeti.QuantumSpin.inclusion hX W) := by
      simp only [A, B, smul_add, neg_add, ← Complex.coe_smul]
      ext σ τ
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_mul]; ring
    rw [hdiff]
    have hM_psd : ((((‖W‖ : ℝ) : ℂ) • (1 : LocalAlg Γ q)) -
        TauCeti.QuantumSpin.inclusion hX W).PosSemidef := by
      rw [posSemidef_iff_inner_toEuclideanLin_nonneg]
      refine ⟨(h1_herm ‖W‖).sub (hW.isSelfAdjoint.map _).isHermitian, fun ψ ↦ ?_⟩
      have hre1 : (⟪ψ, ((((‖W‖ : ℝ) : ℂ) • (1 : LocalAlg Γ q))).toEuclideanLin ψ⟫_ℂ).re =
          ‖W‖ * ‖ψ‖ ^ 2 := by
        rw [map_smul, LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
        have h1ψ : (1 : LocalAlg Γ q).toEuclideanLin ψ = ψ := by simp
        rw [h1ψ, inner_self_eq_norm_sq_to_K]; norm_cast
      have hreW : (⟪ψ, (TauCeti.QuantumSpin.inclusion hX W).toEuclideanLin ψ⟫_ℂ).re ≤
          ‖W‖ * ‖ψ‖ ^ 2 :=
        (Complex.re_le_norm _).trans <| (norm_inner_toEuclideanLin_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_inclusion_le hX W) (sq_nonneg _))
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re, hre1]; linarith
    exact hM_psd.smul (Complex.le_def.mpr ⟨by simpa using hβ, by simp⟩)
  have hmono := Matrix.re_trace_exp_le_of_le hA_herm hAB
  have hcomm : Commute (-(β • H0 h Γ)) (((-(β * ‖W‖) : ℝ) : ℂ) • (1 : LocalAlg Γ q)) :=
    (Commute.one_right _).smul_right _
  have hexpA : NormedSpace.exp A =
      (Real.exp (-(β * ‖W‖)) : ℂ) • NormedSpace.exp (-(β • H0 h Γ)) := by
    dsimp only [A]
    rw [NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
      (by simp [NormedSpace.expSeries_radius_eq_top])
      (by simp [NormedSpace.expSeries_radius_eq_top])]
    have hscalar : NormedSpace.exp (((-(β * ‖W‖) : ℝ) : ℂ) • (1 : LocalAlg Γ q)) =
        (Real.exp (-(β * ‖W‖)) : ℂ) • (1 : LocalAlg Γ q) := by
      have h1 : (((-(β * ‖W‖) : ℝ) : ℂ) • (1 : LocalAlg Γ q)) =
          algebraMap ℂ (LocalAlg Γ q) ((-(β * ‖W‖) : ℝ) : ℂ) :=
        (Algebra.algebraMap_eq_smul_one _).symm
      rw [h1, ← NormedSpace.algebraMap_exp_comm (𝕂 := ℂ), Algebra.algebraMap_eq_smul_one,
        ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
    rw [hscalar, mul_smul_comm, Matrix.mul_one]
  have htrA : RCLike.re (NormedSpace.exp A).trace =
      Real.exp (-(β * ‖W‖)) * (Z0 h Γ β).re := by
    rw [hexpA, Matrix.trace_smul, smul_eq_mul, ← Z0_def]; exact Complex.re_ofReal_mul _ _
  rw [htrA] at hmono
  calc Real.exp (-(β * ‖W‖))
      = Real.exp (-(β * ‖W‖)) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-(β * ‖W‖)) * (Z0 h Γ β).re :=
        mul_le_mul_of_nonneg_left (one_le_re_Z0 hh Γ β) (Real.exp_nonneg _)
    _ ≤ (Z0_tilde h W Γ hX β).re := by
        simpa only [Z0_tilde_def, B, RCLike.re_to_complex] using hmono

/-- Trace-norm bound on perturbed cluster weights (`sec:proof-LPPL`):
`‖Tr(O T̃_I^{\overline{I} ∪ Ω ∪ X}) / Z̃^0_{\overline{I} ∪ Ω ∪ X}‖` is bounded by
`‖O‖ e^{2β‖W‖} q^{|X|} (2a q^{(2R+1)^D})^{|I|}`. -/
theorem norm_trace_mul_T_tilde_op_div_Z0_tilde_le [NeZero q] {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {β a : ℝ} {X I Ω Λ : Finset (Lattice D)} (W : LocalAlg X q)
    (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hh : ∀ z, IsGappedOnSite (h z)) (hfb : IsRelFormBounded R h v a)
    (hW : W.IsHermitian) (hI : I ⊆ regionInterior R Λ) (O : LocalAlg Ω q) :
    ‖(TauCeti.QuantumSpin.inclusion (Finset.subset_union_right.trans Finset.subset_union_left) O *
        T_tilde_op R h v β W I (regionClosure R Λ I ∪ Ω ∪ X) Finset.subset_union_right
          (fun _ hx ↦
            (latticeBall_subset_regionClosure R hx (mem_regionInterior.mp (hI hx)).2).trans
              (Finset.subset_union_left.trans Finset.subset_union_left))).trace /
        Z0_tilde h W (regionClosure R Λ I ∪ Ω ∪ X) Finset.subset_union_right β‖ ≤
      ‖O‖ * Real.exp (2 * β * ‖W‖) * (q : ℝ) ^ #X *
        (2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) ^ #I := by
  set A := regionClosure R Λ I ∪ X
  set Γ := regionClosure R Λ I ∪ Ω ∪ X
  have hAΓ : A ⊆ Γ := Finset.union_subset
    (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right
  have hXA : X ⊆ A := Finset.subset_union_right
  have hsubA : ∀ x ∈ I, latticeBall R x ⊆ A := fun _ hx ↦
    (latticeBall_subset_regionClosure R hx (mem_regionInterior.mp (hI hx)).2).trans
      Finset.subset_union_left
  have hE_psd : (NormedSpace.exp (-(β • H0 h (Γ \ A)))).PosSemidef :=
    (((isHermitian_H0 (fun z ↦ (hh z).isHermitian) (Γ \ A)).smul
      (IsSelfAdjoint.all β)).neg).posDef_exp.posSemidef
  have hZ0A_pos := (Z0_tilde_pos (fun z ↦ (hh z).isHermitian) hW hXA β).1
  have hZ0s_pos := (Z0_pos (fun z ↦ (hh z).isHermitian) (Γ \ A) β).1
  have hnum :
      ‖(TauCeti.QuantumSpin.inclusion (Finset.subset_union_right.trans Finset.subset_union_left) O *
          T_tilde_op R h v β W I Γ Finset.subset_union_right
            (fun x hx ↦ (hsubA x hx).trans hAΓ)).trace‖ ≤
        ‖O‖ * ((2 * a) ^ #I * Real.exp (β * ‖W‖)) * (q : ℝ) ^ #A * (Z0 h (Γ \ A) β).re := by
    rw [T_tilde_op_factor_H0 R h v β W hXA hsubA hAΓ]
    have htr := norm_trace_mul_inclusion_exp_le hAΓ Finset.sdiff_subset Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset hAΓ)
      (TauCeti.QuantumSpin.inclusion (Finset.subset_union_right.trans Finset.subset_union_left) O)
      (T_tilde_op R h v β W I A hXA hsubA) (NormedSpace.exp (-(β • H0 h (Γ \ A)))) hE_psd
    rw [norm_inclusion, ← Z0_def] at htr
    have hT := norm_T_tilde_op_le W hβ ha0 ha1 (fun z ↦ (hh z).posSemidef) hfb hXA hsubA
    calc _ ≤ ‖O‖ * ‖T_tilde_op R h v β W I A hXA hsubA‖ * (q : ℝ) ^ #A * (Z0 h (Γ \ A) β).re := htr
      _ ≤ ‖O‖ * ((2 * a) ^ #I * Real.exp (β * ‖W‖)) * (q : ℝ) ^ #A * (Z0 h (Γ \ A) β).re := by
          have := hZ0s_pos.le; gcongr
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hpow : (q : ℝ) ^ #A ≤ ((q : ℝ) ^ ((2 * R + 1) ^ D)) ^ #I * (q : ℝ) ^ #X := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hq1
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (card_regionClosure_le R Λ I) #X))
  have hden_norm : ‖Z0_tilde h W Γ Finset.subset_union_right β‖ =
      (Z0_tilde h W A hXA β).re * (Z0 h (Γ \ A) β).re := by
    conv_lhs =>
      rw [Z0_tilde_eq_mul_sdiff h W hXA hAΓ β, norm_mul,
        ← Z0_tilde_ofReal_re (fun z ↦ (hh z).isHermitian) hW hXA β,
        ← Z0_ofReal_re (fun z ↦ (hh z).isHermitian) (Γ \ A) β]
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hZ0A_pos.le,
      Real.norm_of_nonneg hZ0s_pos.le]
  rw [norm_div, hden_norm]
  calc _ ≤ (‖O‖ * ((2 * a) ^ #I * Real.exp (β * ‖W‖)) * (q : ℝ) ^ #A * (Z0 h (Γ \ A) β).re) /
            ((Z0_tilde h W A hXA β).re * (Z0 h (Γ \ A) β).re) :=
          div_le_div_of_nonneg_right hnum (mul_nonneg hZ0A_pos.le hZ0s_pos.le)
    _ = (‖O‖ * ((2 * a) ^ #I * Real.exp (β * ‖W‖)) * (q : ℝ) ^ #A) / (Z0_tilde h W A hXA β).re :=
          mul_div_mul_right _ _ hZ0s_pos.ne'
    _ ≤ (‖O‖ * ((2 * a) ^ #I * Real.exp (β * ‖W‖)) * (q : ℝ) ^ #A) / Real.exp (-(β * ‖W‖)) :=
          div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
            (exp_neg_le_re_Z0_tilde hβ hh hW hXA)
    _ = ‖O‖ * Real.exp (2 * β * ‖W‖) * (2 * a) ^ #I * (q : ℝ) ^ #A := by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
          have hexp2 : Real.exp (β * ‖W‖) * Real.exp (β * ‖W‖) = Real.exp (2 * β * ‖W‖) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ = ‖O‖ * (Real.exp (β * ‖W‖) * Real.exp (β * ‖W‖)) * (2 * a) ^ #I * (q : ℝ) ^ #A :=
                by ring
            _ = _ := by rw [hexp2]
    _ ≤ ‖O‖ * Real.exp (2 * β * ‖W‖) * (2 * a) ^ #I *
          (((q : ℝ) ^ ((2 * R + 1) ^ D)) ^ #I * (q : ℝ) ^ #X) := by gcongr
    _ = ‖O‖ * Real.exp (2 * β * ‖W‖) * (q : ℝ) ^ #X *
          (2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) ^ #I := by simp only [mul_pow]; ring

end TraceNormBounds

end Papers.arxiv_2508_15907

end
