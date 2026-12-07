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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2508_15907.ClusterExpansion
public import Papers.arxiv_2508_15907.Defs
public import Papers.arxiv_2508_15907.PartitionAndCounting

import Papers.arxiv_2508_15907.AnalyticBound
import Papers.arxiv_2508_15907.WlogShift
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Local Indistinguishability Uniformly in Temperature

Local indistinguishability (LI) for weakly interacting gapped quantum spin systems on `ℤ^D`,
uniformly in the inverse temperature `β ≥ 0` and finite volumes `Λ' ⊆ Λ`, matching Theorem
`thm:LI` (`eq:thm-LI`) and Section 3.6 (`sec:proof-LI`, including `thm:LI_swap`) of
`arXiv:2508.15907v2`.

## Main declarations

* Truncated interaction and Gibbs identity (`sec:proof-LI`): `vTrunc`, `vTrunc_def`,
  `vTrunc_eq_of_mem_interior`, `isHermitian_vTrunc`, `V_vTrunc_eq`, `H_vTrunc_eq`,
  `gibbsExp_truncated_eq`, `gibbsExp_vTrunc_eq`.
* LI swapping cancellation (`thm:LI_swap`): `thm_LI_swap` (verbatim event `E(Y, (Λ')°)`) and
  `thm_LI_swap_boundary` (sharper boundary event `E'(Y, Λ° \ (Λ')°)`).
* Non-positive interaction estimate and explicit constants: `thm_LI_of_nonpos`, `liA`, `liC1`,
  `liC2`, `liXi`, `liA_mem_Ioo`, `liC1_pos`, `liC2_pos`, `liXi_pos`.
* Main theorems (`thm:LI`, `eq:thm-LI`): `thm_LI_explicit`, `thm_LI`.

## Source correspondence

Formalizes `arXiv:2508.15907v2`:
* Section 2.2 (`thm:LI`, `eq:thm-LI`);
* Section 3.6 (`sec:proof-LI`, `thm:LI_swap`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15907

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-! ### 1. Truncated Interaction and Gibbs State Factorization (`sec:proof-LI`) -/

section TruncatedGibbs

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

/-- Truncated interaction supported inside `Λ'`: equals `v x` for `x ∈ regionInterior R Λ'`
(i.e. `B_R(x) ⊆ Λ'`) and `0` otherwise (`sec:proof-LI`). -/
def vTrunc (R : ℕ) (Λ' : Finset (Lattice D))
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (x : Lattice D) :
    LocalAlg (latticeBall R x) q :=
  if x ∈ regionInterior R Λ' then v x else 0

/-- Definitional expansion of `vTrunc`. -/
theorem vTrunc_def (R : ℕ) (Λ' : Finset (Lattice D))
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (x : Lattice D) :
    vTrunc R Λ' v x = if x ∈ regionInterior R Λ' then v x else 0 :=
  (rfl)

/-- Inside `regionInterior R Λ'`, `vTrunc` agrees identically with `v`. -/
theorem vTrunc_eq_of_mem_interior (R : ℕ) (Λ' : Finset (Lattice D))
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) {x : Lattice D}
    (hx : x ∈ regionInterior R Λ') :
    vTrunc R Λ' v x = v x := by
  simp [vTrunc_def, hx]

/-- `vTrunc` preserves Hermiticity of interaction terms. -/
theorem isHermitian_vTrunc {R : ℕ} {Λ' : Finset (Lattice D)}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    (hv : ∀ x, (v x).IsHermitian) (x : Lattice D) :
    (vTrunc R Λ' v x).IsHermitian := by
  rw [vTrunc_def]; split_ifs
  · exact hv x
  · exact Matrix.isHermitian_zero

/-- The interaction sum `V R (vTrunc R Λ' v) Λ` coincides with `ι_{Λ'→Λ}(V R v Λ')`. -/
theorem V_vTrunc_eq (R : ℕ) {Λ' Λ : Finset (Lattice D)} (hΛ' : Λ' ⊆ Λ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) :
    V R (vTrunc R Λ' v) Λ = TauCeti.QuantumSpin.inclusion hΛ' (V R v Λ') := by
  rw [V_def, V_def, map_sum]
  simp only [vTrunc_def, TauCeti.QuantumSpin.inclusion_inclusion]
  have hite : ∀ x : {x // x ∈ regionInterior R Λ},
      TauCeti.QuantumSpin.inclusion (mem_regionInterior.mp x.2).2
        (if x.1 ∈ regionInterior R Λ' then v x.1 else 0) =
        if x.1 ∈ regionInterior R Λ' then
          TauCeti.QuantumSpin.inclusion (mem_regionInterior.mp x.2).2 (v x.1)
        else 0 := fun x ↦ by split_ifs <;> simp
  simp_rw [hite, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
    (fun x _ ↦ ⟨x.1, regionInterior_mono R hΛ' x.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, x.2⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The truncated Hamiltonian `H R h (vTrunc R Λ' v) Λ` equals `H^0_Λ + ι_{Λ'→Λ}(V_{Λ'})`. -/
theorem H_vTrunc_eq (R : ℕ) {Λ' Λ : Finset (Lattice D)} (hΛ' : Λ' ⊆ Λ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) :
    H R h (vTrunc R Λ' v) Λ = H0 h Λ + TauCeti.QuantumSpin.inclusion hΛ' (V R v Λ') := by
  rw [H_def, V_vTrunc_eq R hΛ' v]

/-- Gibbs expectation equality for any truncated Hamiltonian
`H R hT vT Λ = H^0_Λ + ι_{Λ'→Λ}(V_{Λ'})` on observables supported inside `Y ⊆ Λ' ⊆ Λ`
(`sec:proof-LI`). -/
theorem gibbsExp_truncated_eq [NeZero q] (R : ℕ)
    (h hT : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v vT : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    {Λ' Λ Y : Finset (Lattice D)} (hΛ' : Λ' ⊆ Λ) (hYΛ' : Y ⊆ Λ')
    (hh : ∀ x, (h x).IsHermitian)
    (hHT : (H R hT vT Λ).IsHermitian) (hH' : (H R h v Λ').IsHermitian)
    (heq : H R hT vT Λ = H0 h Λ + TauCeti.QuantumSpin.inclusion hΛ' (V R v Λ'))
    (β : ℝ) (B : LocalAlg Y q) :
    gibbsExp R hT vT Λ hHT β (TauCeti.QuantumSpin.inclusion (hYΛ'.trans hΛ') B) =
      gibbsExp R h v Λ' hH' β (TauCeti.QuantumSpin.inclusion hYΛ' B) := by
  rw [gibbsExp_eq_trace_mul_div, gibbsExp_eq_trace_mul_div, Z_def, Z_def]
  have hsplit : H R hT vT Λ =
      TauCeti.QuantumSpin.inclusion hΛ' (H R h v Λ') +
        TauCeti.QuantumSpin.inclusion Finset.sdiff_subset (H0 h (Λ \ Λ')) :=
    heq.trans (H0_add_inclusion_V_eq R h v hΛ')
  have hexp : NormedSpace.exp (-(β • H R hT vT Λ)) =
      TauCeti.QuantumSpin.inclusion hΛ' (NormedSpace.exp (-(β • H R h v Λ'))) *
        TauCeti.QuantumSpin.inclusion Finset.sdiff_subset
          (NormedSpace.exp (-(β • H0 h (Λ \ Λ')))) := by
    rw [hsplit, smul_add, neg_add, ← inclusion_real_smul, ← inclusion_real_smul,
      ← map_neg, ← map_neg,
      matrix_exp_add_of_commute (TauCeti.QuantumSpin.commute_inclusion_inclusion hΛ'
        Finset.sdiff_subset Finset.disjoint_sdiff _ _),
      TauCeti.QuantumSpin.exp_inclusion, TauCeti.QuantumSpin.exp_inclusion]
  have hB : TauCeti.QuantumSpin.inclusion (hYΛ'.trans hΛ') B =
      TauCeti.QuantumSpin.inclusion hΛ' (TauCeti.QuantumSpin.inclusion hYΛ' B) := by
    rw [TauCeti.QuantumSpin.inclusion_inclusion]
  rw [hexp, hB, ← mul_assoc, ← map_mul,
    trace_inclusion_mul_inclusion_of_disjoint hΛ' Finset.sdiff_subset Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset hΛ'),
    trace_inclusion_mul_inclusion_of_disjoint hΛ' Finset.sdiff_subset Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset hΛ'),
    ← Z0_def, mul_div_mul_right _ _ (Z0_ne_zero hh (Λ \ Λ') β)]

/-- Specialized truncated Gibbs state identity for `vTrunc R Λ' v` (`sec:proof-LI`). -/
theorem gibbsExp_vTrunc_eq [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    {Λ' Λ Y : Finset (Lattice D)} (hΛ' : Λ' ⊆ Λ) (hYΛ' : Y ⊆ Λ')
    (hh : ∀ x, (h x).IsHermitian)
    (hHT : (H R h (vTrunc R Λ' v) Λ).IsHermitian) (hH' : (H R h v Λ').IsHermitian)
    (β : ℝ) (B : LocalAlg Y q) :
    gibbsExp R h (vTrunc R Λ' v) Λ hHT β (TauCeti.QuantumSpin.inclusion (hYΛ'.trans hΛ') B) =
      gibbsExp R h v Λ' hH' β (TauCeti.QuantumSpin.inclusion hYΛ' B) :=
  gibbsExp_truncated_eq R h h v (vTrunc R Λ' v) hΛ' hYΛ' hh hHT hH' (H_vTrunc_eq R hΛ' h v) β B

private lemma gibbsExp_congr_H [NeZero q] (R : ℕ)
    {h₁ h₂ : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v₁ v₂ : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {Λ : Finset (Lattice D)}
    (hH₁ : (H R h₁ v₁ Λ).IsHermitian) (hH₂ : (H R h₂ v₂ Λ).IsHermitian)
    (heq : H R h₁ v₁ Λ = H R h₂ v₂ Λ) (β : ℝ) (A : LocalAlg Λ q) :
    gibbsExp R h₁ v₁ Λ hH₁ β A = gibbsExp R h₂ v₂ Λ hH₂ β A := by
  rw [gibbsExp_eq_trace_mul_div, gibbsExp_eq_trace_mul_div, Z_def, Z_def, heq]

end TruncatedGibbs

/-! ### 2. Local Indistinguishability Swapping Theorems (`thm:LI_swap`) -/

section LISwapping

variable {D q : ℕ}

private lemma not_isRConnectedSets_mono {R : ℕ} {A₁ A₂ B₁ B₂ : Finset (Lattice D)}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (h : ¬ IsRConnectedSets R A₂ B₂) :
    ¬ IsRConnectedSets R A₁ B₁ := by
  rw [isRConnectedSets_def] at h ⊢
  rintro ⟨x, hx, y, hy, hxy⟩
  exact h ⟨x, hA hx, y, hB hy, hxy⟩

private lemma thm_LI_swap_of_event (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {v₁ v₂ : (x : Lattice D) → LocalAlg (latticeBall R x) q} (β : ℝ)
    (Λ Y : Finset (Lattice D)) (hYconn : IsRConnected R Y)
    {y₀ : Lattice D} (hy₀ : y₀ ∈ Y)
    (E : Finset (Lattice D) → Prop) [DecidablePred E]
    (hE : ∀ S₁, E S₁ → ∀ x ∈ S₁, x ∈ regionInterior R Λ → v₁ x = v₂ x)
    (B : LocalAlg Y q) :
    ∑ p ∈ ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
        (fun p ↦ E (rConnComponent R (p.1.1 ∪ p.2.1 ∪ Y) y₀)),
        obsConfigWeight R h v₁ β Λ p.1.1 Y (Finset.mem_powerset.mp p.1.2) B *
          configWeight R h v₂ β Λ p.2.1 (Finset.mem_powerset.mp p.2.2) =
      ∑ p ∈ ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
          (fun p ↦ E (rConnComponent R (p.1.1 ∪ p.2.1 ∪ Y) y₀)),
          obsConfigWeight R h v₂ β Λ p.1.1 Y (Finset.mem_powerset.mp p.1.2) B *
            configWeight R h v₁ β Λ p.2.1 (Finset.mem_powerset.mp p.2.2) := by
  set P := (regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach
  set F := P.filter (fun p ↦ E (rConnComponent R (p.1.1 ∪ p.2.1 ∪ Y) y₀))
  let swapFun :
      {I // I ∈ (regionInterior R Λ).powerset} × {J // J ∈ (regionInterior R Λ).powerset} →
      {I // I ∈ (regionInterior R Λ).powerset} × {J // J ∈ (regionInterior R Λ).powerset} :=
    fun p ↦
      let S₁ := rConnComponent R (p.1.1 ∪ p.2.1 ∪ Y) y₀
      (⟨(p.1.1 ∩ S₁) ∪ (p.2.1 \ S₁), Finset.mem_powerset.mpr
          (Finset.union_subset (Finset.inter_subset_left.trans (Finset.mem_powerset.mp p.1.2))
            (Finset.sdiff_subset.trans (Finset.mem_powerset.mp p.2.2)))⟩,
       ⟨(p.2.1 ∩ S₁) ∪ (p.1.1 \ S₁), Finset.mem_powerset.mpr
          (Finset.union_subset (Finset.inter_subset_left.trans (Finset.mem_powerset.mp p.2.2))
            (Finset.sdiff_subset.trans (Finset.mem_powerset.mp p.1.2)))⟩)
  have hunion : ∀ p, (swapFun p).1.1 ∪ (swapFun p).2.1 = p.1.1 ∪ p.2.1 := fun p ↦ by
    ext z; simp only [swapFun, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hmem : ∀ p ∈ F, swapFun p ∈ F := fun p hp ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
      Finset.mem_attach _ _⟩, ?_⟩
    rw [hunion p]; exact (Finset.mem_filter.mp hp).2
  have hinv : ∀ p ∈ F, swapFun (swapFun p) = p := fun p _ ↦ by
    have hS₁ : rConnComponent R ((swapFun p).1.1 ∪ (swapFun p).2.1 ∪ Y) y₀ =
        rConnComponent R (p.1.1 ∪ p.2.1 ∪ Y) y₀ := by rw [hunion p]
    apply Prod.ext <;> apply Subtype.ext <;> ext z <;>
      simp only [swapFun, hS₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] <;> tauto
  refine Finset.sum_bij' (fun p _ ↦ swapFun p) (fun p _ ↦ swapFun p) hmem hmem hinv hinv ?_
  intro p hp
  set I := p.1.1; set J := p.2.1
  have hI : I ⊆ regionInterior R Λ := Finset.mem_powerset.mp p.1.2
  have hJ : J ⊆ regionInterior R Λ := Finset.mem_powerset.mp p.2.2
  set S := I ∪ J ∪ Y; set S₁ := rConnComponent R S y₀
  have hES₁ : E S₁ := (Finset.mem_filter.mp hp).2
  have hIS : I ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hJS : J ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hYS₁ : Y ⊆ S₁ := rConnComponent_subset_of_isRConnected Finset.subset_union_right hYconn hy₀
  have hsep : ¬ IsRConnectedSets R S₁ (S \ S₁) := not_isRConnectedSets_rConnComponent_sdiff R S y₀
  have hI'_split :
      obsConfigWeight R h v₂ β Λ ((I ∩ S₁) ∪ (J \ S₁)) Y
          (Finset.union_subset (Finset.inter_subset_left.trans hI)
            (Finset.sdiff_subset.trans hJ)) B =
        obsConfigWeight R h v₂ β Λ (I ∩ S₁) Y (Finset.inter_subset_left.trans hI) B *
          configWeight R h v₂ β Λ (J \ S₁) (Finset.sdiff_subset.trans hJ) :=
    obsConfigWeight_union_right R h v₂ β Λ (Finset.inter_subset_left.trans hI)
      (Finset.sdiff_subset.trans hJ)
      (not_isRConnectedSets_mono (Finset.union_subset Finset.inter_subset_right hYS₁)
        (Finset.sdiff_subset_sdiff hJS Subset.rfl) hsep) B
  have hJ'_split :
      configWeight R h v₁ β Λ ((J ∩ S₁) ∪ (I \ S₁))
          (Finset.union_subset (Finset.inter_subset_left.trans hJ)
            (Finset.sdiff_subset.trans hI)) =
        configWeight R h v₁ β Λ (J ∩ S₁) (Finset.inter_subset_left.trans hJ) *
          configWeight R h v₁ β Λ (I \ S₁) (Finset.sdiff_subset.trans hI) := by
    rw [configWeight_def, configWeight_def]
    exact obsConfigWeight_union_right R h v₁ β Λ (Finset.inter_subset_left.trans hJ)
      (Finset.sdiff_subset.trans hI)
      (not_isRConnectedSets_mono (by simp)
        (Finset.sdiff_subset_sdiff hIS Subset.rfl) hsep) (1 : LocalAlg ∅ q)
  have hcongrI :
      obsConfigWeight R h v₁ β Λ (I ∩ S₁) Y (Finset.inter_subset_left.trans hI) B =
        obsConfigWeight R h v₂ β Λ (I ∩ S₁) Y (Finset.inter_subset_left.trans hI) B :=
    obsConfigWeight_congr_v R h β Λ (I ∩ S₁) Y (Finset.inter_subset_left.trans hI) B
      fun x hx ↦ hE S₁ hES₁ x (Finset.mem_inter.mp hx).2 (hI (Finset.mem_inter.mp hx).1)
  have hcongrJ :
      configWeight R h v₂ β Λ (J ∩ S₁) (Finset.inter_subset_left.trans hJ) =
        configWeight R h v₁ β Λ (J ∩ S₁) (Finset.inter_subset_left.trans hJ) :=
    (configWeight_congr_v R h β Λ (J ∩ S₁) (Finset.inter_subset_left.trans hJ)
      fun x hx ↦ hE S₁ hES₁ x (Finset.mem_inter.mp hx).2 (hJ (Finset.mem_inter.mp hx).1)).symm
  dsimp only [swapFun]
  rw [obsConfigWeight_split_supercluster R h v₁ β Λ hI hIS hYS₁ hsep B,
    configWeight_split_supercluster R h v₂ β Λ hJ hJS hsep,
    hI'_split, hJ'_split, hcongrI, hcongrJ]
  ring

/-- **Theorem `thm:LI_swap`** (`arXiv:2508.15907v2`, Section 3.6): for any two interactions
`v₁, v₂` agreeing on `regionInterior R Λ'`, restricting the product of cluster expansions to
configurations whose supercluster containing `Y` lies inside `(Λ')°` (`E(Y, (Λ')°)`) is
invariant under swapping `v₁` and `v₂`. -/
theorem thm_LI_swap (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {v₁ v₂ : (x : Lattice D) → LocalAlg (latticeBall R x) q} (β : ℝ)
    (Λ Λ' Y : Finset (Lattice D)) (hYconn : IsRConnected R Y)
    {y₀ : Lattice D} (hy₀ : y₀ ∈ Y)
    (hv : ∀ x ∈ regionInterior R Λ', v₁ x = v₂ x) (B : LocalAlg Y q) :
    ∑ p ∈ ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
        (fun p ↦ rConnComponent R (p.1.1 ∪ p.2.1 ∪ Y) y₀ ⊆ regionInterior R Λ'),
        obsConfigWeight R h v₁ β Λ p.1.1 Y (Finset.mem_powerset.mp p.1.2) B *
          configWeight R h v₂ β Λ p.2.1 (Finset.mem_powerset.mp p.2.2) =
      ∑ p ∈ ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
          (fun p ↦ rConnComponent R (p.1.1 ∪ p.2.1 ∪ Y) y₀ ⊆ regionInterior R Λ'),
          obsConfigWeight R h v₂ β Λ p.1.1 Y (Finset.mem_powerset.mp p.1.2) B *
            configWeight R h v₁ β Λ p.2.1 (Finset.mem_powerset.mp p.2.2) :=
  thm_LI_swap_of_event R h β Λ Y hYconn hy₀ (fun S₁ ↦ S₁ ⊆ regionInterior R Λ')
    (fun _ hS₁ x hx _ ↦ hv x (hS₁ hx)) B

/-- Sharper boundary swapping theorem for local indistinguishability: the swapping cancellation
already holds on the larger event `E'(Y, Λ° \ (Λ')°)` that the supercluster containing `Y` is
disjoint from `Λ° \ (Λ')°`, ensuring every surviving cluster reaches within distance `R` of
`Λ \ Λ'`. -/
theorem thm_LI_swap_boundary (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {v₁ v₂ : (x : Lattice D) → LocalAlg (latticeBall R x) q} (β : ℝ)
    (Λ Λ' Y : Finset (Lattice D)) (hYconn : IsRConnected R Y)
    {y₀ : Lattice D} (hy₀ : y₀ ∈ Y)
    (hv : ∀ x ∈ regionInterior R Λ', v₁ x = v₂ x) (B : LocalAlg Y q) :
    ∑ p ∈ ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
        (fun p ↦ Disjoint (rConnComponent R (p.1.1 ∪ p.2.1 ∪ Y) y₀)
          (regionInterior R Λ \ regionInterior R Λ')),
        obsConfigWeight R h v₁ β Λ p.1.1 Y (Finset.mem_powerset.mp p.1.2) B *
          configWeight R h v₂ β Λ p.2.1 (Finset.mem_powerset.mp p.2.2) =
      ∑ p ∈ ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
          (fun p ↦ Disjoint (rConnComponent R (p.1.1 ∪ p.2.1 ∪ Y) y₀)
            (regionInterior R Λ \ regionInterior R Λ')),
          obsConfigWeight R h v₂ β Λ p.1.1 Y (Finset.mem_powerset.mp p.1.2) B *
            configWeight R h v₁ β Λ p.2.1 (Finset.mem_powerset.mp p.2.2) :=
  thm_LI_swap_of_event R h β Λ Y hYconn hy₀
    (fun S₁ ↦ Disjoint S₁ (regionInterior R Λ \ regionInterior R Λ'))
    (fun _ hdisj x hx hxΛ ↦ hv x <| by
      by_contra hnot
      exact Finset.disjoint_left.mp hdisj hx (Finset.mem_sdiff.mpr ⟨hxΛ, hnot⟩)) B

end LISwapping

/-! ### 3. Supercluster Grouping, Boundary Size Lower Bound, and Non-Positive LI Bound -/

section NonPosLI

variable {D q : ℕ}

private lemma localAlg_empty_eq_smul_one (B : LocalAlg (D := D) ∅ q) :
    ∃ c : ℂ, B = c • (1 : LocalAlg (D := D) ∅ q) := by
  let σ₀ : (∅ : Finset (Lattice D)) → Fin q := fun x ↦ absurd x.2 (Finset.notMem_empty _)
  refine ⟨B σ₀ σ₀, ?_⟩
  ext σ τ
  have hσ : σ = σ₀ := funext fun x ↦ absurd x.2 (Finset.notMem_empty _)
  have hτ : τ = σ₀ := funext fun x ↦ absurd x.2 (Finset.notMem_empty _)
  subst hσ; subst hτ; simp

private lemma norm_one_localAlg_empty : ‖(1 : LocalAlg (D := D) ∅ q)‖ = 1 := by
  have : Nonempty ((∅ : Finset (Lattice D)) → Fin q) :=
    ⟨fun x ↦ absurd x.2 (Finset.notMem_empty _)⟩
  exact norm_one

private lemma norm_obsConfigWeight_le [NeZero q] {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {β a : ℝ} {I Ω Λ : Finset (Lattice D)}
    (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hh : ∀ z, IsGappedOnSite (h z)) (hfb : IsRelFormBounded R h v a)
    (hI : I ⊆ regionInterior R Λ) (O : LocalAlg Ω q) :
    ‖obsConfigWeight R h v β Λ I Ω hI O‖ ≤
      ‖O‖ * (2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) ^ #I := by
  rw [obsConfigWeight_def]
  exact norm_trace_mul_T_op_div_Z0_le hβ ha0 ha1 hh hfb hI O

private lemma norm_configWeight_le [NeZero q] {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {β a : ℝ} {I Λ : Finset (Lattice D)}
    (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hh : ∀ z, IsGappedOnSite (h z)) (hfb : IsRelFormBounded R h v a)
    (hI : I ⊆ regionInterior R Λ) :
    ‖configWeight R h v β Λ I hI‖ ≤ (2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) ^ #I := by
  rw [configWeight_def]
  simpa only [norm_one_localAlg_empty, one_mul] using
    norm_obsConfigWeight_le hβ ha0 ha1 hh hfb hI (1 : LocalAlg ∅ q)

private lemma li_cluster_card_ge {R : ℕ} {Λ Λ' Y S₀ : Finset (Lattice D)}
    (hY : Y ⊆ Λ') {y₀ : Lattice D} (hy₀ : y₀ ∈ Y)
    (hYS₀ : Y ⊆ S₀) (hS₀conn : IsRConnected R S₀)
    (hhit : ¬ Disjoint S₀ (regionInterior R Λ \ regionInterior R Λ')) :
    (setDist (Y : Set (Lattice D)) ((Λ \ Λ' : Finset (Lattice D)) : Set (Lattice D)) +
      2 * max R 1 - 1) / (2 * max R 1) ≤ #S₀ := by
  obtain ⟨w, hwS₀, hwDiff⟩ := Finset.not_disjoint_iff.mp hhit
  obtain ⟨u, huDiff, hwu⟩ := exists_mem_sdiff_of_mem_interior_sdiff hwDiff
  have hyw : l1Dist y₀ w ≤ 2 * R * (#S₀ - 1) :=
    l1Dist_le_two_mul_R_mul_card_sub_one hS₀conn (hYS₀ hy₀) hwS₀
  by_cases hR : R = 0
  · subst hR
    have h1 : y₀ = w := l1Dist_eq_zero.mp (by omega)
    have h2 : w = u := l1Dist_eq_zero.mp (by omega)
    exact absurd (hY hy₀) (h1 ▸ h2 ▸ (Finset.mem_sdiff.mp huDiff).2)
  · have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR
    have hcard : 1 ≤ #S₀ := Finset.one_le_card.mpr ⟨y₀, hYS₀ hy₀⟩
    have hdist : setDist (Y : Set (Lattice D))
        ((Λ \ Λ' : Finset (Lattice D)) : Set (Lattice D)) ≤ 2 * R * #S₀ :=
      calc setDist (Y : Set (Lattice D)) ((Λ \ Λ' : Finset (Lattice D)) : Set (Lattice D))
          ≤ l1Dist y₀ u := setDist_le_l1Dist (Finset.mem_coe.mpr hy₀) (Finset.mem_coe.mpr huDiff)
        _ ≤ l1Dist y₀ w + l1Dist w u := l1Dist_triangle y₀ w u
        _ ≤ 2 * R * (#S₀ - 1) + R := Nat.add_le_add hyw hwu
        _ ≤ 2 * R * #S₀ := by
            have hstep : 2 * R * (#S₀ - 1) + 2 * R = 2 * R * #S₀ := by
              calc 2 * R * (#S₀ - 1) + 2 * R = 2 * R * (#S₀ - 1 + 1) := by ring
                _ = 2 * R * #S₀ := by rw [Nat.sub_add_cancel hcard]
            omega
    rw [max_eq_left hR1]
    have hmul : (#S₀).succ * (2 * R) = 2 * R * #S₀ + 2 * R := by
      rw [Nat.succ_eq_add_one]; ring
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))

private lemma sum_surviving_eq_sum_superclusters (R : ℕ) [DecidablePred (IsRConnected (D := D) R)]
    {Λ Λ' Y : Finset (Lattice D)} (hΛ' : Λ' ⊆ Λ) (hY : Y ⊆ Λ') (hYconn : IsRConnected R Y)
    {y₀ : Lattice D} (hy₀ : y₀ ∈ Y)
    (g : ∀ (I J : Finset (Lattice D)), I ⊆ regionInterior R Λ → J ⊆ regionInterior R Λ → ℂ) :
    ∑ p ∈ ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
        (fun p ↦ ¬ Disjoint (rConnComponent R (p.1.1 ∪ p.2.1 ∪ Y) y₀)
          (regionInterior R Λ \ regionInterior R Λ')),
        g p.1.1 p.2.1 (Finset.mem_powerset.mp p.1.2) (Finset.mem_powerset.mp p.2.2) =
      ∑ S₀ ∈ Λ.powerset.filter (fun S₀ ↦
          Y ⊆ S₀ ∧ IsRConnected R S₀ ∧ ¬ Disjoint S₀ (regionInterior R Λ \ regionInterior R Λ')),
        ∑ I₀ ∈ (regionInterior R Λ).powerset.attach,
          ∑ J₀ ∈ (regionInterior R Λ).powerset.attach,
            if I₀.1 ∪ J₀.1 ∪ Y = S₀ then
              ∑ q ∈ (superclusterSlice R Λ Y I₀.1 J₀.1).attach,
                g q.1.1 q.1.2 (mem_superclusterSlice_fst_subset q.2)
                  (mem_superclusterSlice_snd_subset q.2)
            else 0 := by
  let G : Finset (Lattice D) × Finset (Lattice D) → ℂ := fun p ↦
    if hp : p.1 ⊆ regionInterior R Λ ∧ p.2 ⊆ regionInterior R Λ then g p.1 p.2 hp.1 hp.2 else 0
  set F₀ := ((regionInterior R Λ).powerset ×ˢ (regionInterior R Λ).powerset).filter
    (fun p ↦ ¬ Disjoint (rConnComponent R (p.1 ∪ p.2 ∪ Y) y₀)
      (regionInterior R Λ \ regionInterior R Λ'))
  set ℱ_S := Λ.powerset.filter fun S₀ ↦
    Y ⊆ S₀ ∧ IsRConnected R S₀ ∧ ¬ Disjoint S₀ (regionInterior R Λ \ regionInterior R Λ')
  let pairs : Finset (Lattice D) → Finset (Finset (Lattice D) × Finset (Lattice D)) := fun S₀ ↦
    ((regionInterior R Λ).powerset ×ˢ (regionInterior R Λ).powerset).filter
      fun r ↦ r.1 ∪ r.2 ∪ Y = S₀
  have hcomp_of_slice : ∀ {S₀ : Finset (Lattice D)} {r q : Finset (Lattice D) × Finset (Lattice D)},
      r.1 ∪ r.2 ∪ Y = S₀ → q ∈ superclusterSlice R Λ Y r.1 r.2 →
      rConnComponent R (q.1 ∪ q.2 ∪ Y) y₀ = S₀ ∧ q.1 ∩ S₀ = r.1 ∧ q.2 ∩ S₀ = r.2 := by
    intro S₀ r q hcov hq
    rw [superclusterSlice_def, Finset.mem_filter, hcov] at hq
    obtain ⟨z, _, hz⟩ := mem_superclusters_iff.mp hq.2.1
    have hcomp : rConnComponent R (q.1 ∪ q.2 ∪ Y) y₀ = S₀ := by
      rw [← hz]; exact rConnComponent_eq_of_mem (hz.symm ▸ (hcov ▸ Finset.mem_union_right _ hy₀))
    exact ⟨hcomp, hq.2.2.1, hq.2.2.2⟩
  have hF₀_eq :
      F₀ = ℱ_S.biUnion fun S₀ ↦ (pairs S₀).biUnion fun r ↦ superclusterSlice R Λ Y r.1 r.2 := by
    ext ⟨I, J⟩
    simp only [F₀, ℱ_S, pairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hI, hJ⟩, hhit⟩
      set S₀ := rConnComponent R (I ∪ J ∪ Y) y₀
      have hYS₀ : Y ⊆ S₀ :=
        rConnComponent_subset_of_isRConnected Finset.subset_union_right hYconn hy₀
      have hS₀Λ : S₀ ⊆ Λ := (rConnComponent_subset R _ y₀).trans
        (Finset.union_subset (Finset.union_subset (hI.trans (regionInterior_subset R Λ))
          (hJ.trans (regionInterior_subset R Λ))) (hY.trans hΛ'))
      have hcov : (I ∩ S₀) ∪ (J ∩ S₀) ∪ Y = S₀ := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter]
        refine ⟨fun h ↦ by rcases h with (⟨_, hz⟩ | ⟨_, hz⟩) | hz; exacts [hz, hz, hYS₀ hz],
          fun hz ↦ ?_⟩
        rcases Finset.mem_union.mp (rConnComponent_subset R _ y₀ hz) with hIJ | hY'
        · rcases Finset.mem_union.mp hIJ with hI' | hJ'
          · exact Or.inl (Or.inl ⟨hI', hz⟩)
          · exact Or.inl (Or.inr ⟨hJ', hz⟩)
        · exact Or.inr hY'
      refine ⟨S₀, ⟨hS₀Λ, hYS₀, isRConnected_rConnComponent R _ y₀, hhit⟩,
        (I ∩ S₀, J ∩ S₀), ⟨⟨Finset.inter_subset_left.trans hI,
          Finset.inter_subset_left.trans hJ⟩, hcov⟩, ?_⟩
      rw [superclusterSlice_def, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powerset, Finset.mem_powerset, hcov]
      exact ⟨⟨hI, hJ⟩, mem_superclusters_iff.mpr ⟨y₀, Finset.mem_union_right _ hy₀, rfl⟩,
        rfl, rfl⟩
    · rintro ⟨S₀, ⟨_, _, _, hhit⟩, r, ⟨_, hcov⟩, hq⟩
      obtain ⟨hcomp, _, _⟩ := hcomp_of_slice hcov hq
      exact ⟨⟨mem_superclusterSlice_fst_subset hq, mem_superclusterSlice_snd_subset hq⟩,
        hcomp.symm ▸ hhit⟩
  have hdisjS : (ℱ_S : Set (Finset (Lattice D))).PairwiseDisjoint
      (fun S₀ ↦ (pairs S₀).biUnion fun r ↦ superclusterSlice R Λ Y r.1 r.2) := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨r₁, hr₁, hqs₁⟩ := Finset.mem_biUnion.mp hq₁
    obtain ⟨r₂, hr₂, hqs₂⟩ := Finset.mem_biUnion.mp hq₂
    exact hne ((hcomp_of_slice (Finset.mem_filter.mp hr₁).2 hqs₁).1.symm.trans
      (hcomp_of_slice (Finset.mem_filter.mp hr₂).2 hqs₂).1)
  have hdisjR : ∀ S₀ ∈ ℱ_S,
      (pairs S₀ : Set (Finset (Lattice D) × Finset (Lattice D))).PairwiseDisjoint
        (fun r ↦ superclusterSlice R Λ Y r.1 r.2) := by
    intro S₀ _ r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hqs₁ hqs₂
    obtain ⟨_, h1a, h1b⟩ := hcomp_of_slice (Finset.mem_filter.mp hr₁).2 hqs₁
    obtain ⟨_, h2a, h2b⟩ := hcomp_of_slice (Finset.mem_filter.mp hr₂).2 hqs₂
    exact hne (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b))
  have hlhs :
      ∑ p ∈ ((regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach).filter
          (fun p ↦ ¬ Disjoint (rConnComponent R (p.1.1 ∪ p.2.1 ∪ Y) y₀)
            (regionInterior R Λ \ regionInterior R Λ')),
          g p.1.1 p.2.1 (Finset.mem_powerset.mp p.1.2) (Finset.mem_powerset.mp p.2.2) =
        ∑ q ∈ F₀, G q := by
    refine Finset.sum_bij' (fun p _ ↦ (p.1.1, p.2.1))
      (fun q hq ↦ (⟨q.1, (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1⟩,
        ⟨q.2, (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2⟩))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩,
        (Finset.mem_filter.mp hp).2⟩)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
        Finset.mem_attach _ _⟩, (Finset.mem_filter.mp hq).2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun p _ ↦ ?_
    have h1 := Finset.mem_powerset.mp p.1.2
    have h2 := Finset.mem_powerset.mp p.2.2
    simp only [G, h1, h2, and_self, ↓reduceDIte]
  rw [hlhs, hF₀_eq, Finset.sum_biUnion hdisjS]
  refine Finset.sum_congr rfl fun S₀ hS₀ ↦ ?_
  rw [Finset.sum_biUnion (hdisjR S₀ hS₀)]
  have hslice_eq : ∀ r : Finset (Lattice D) × Finset (Lattice D),
      ∑ q ∈ superclusterSlice R Λ Y r.1 r.2, G q =
        ∑ q ∈ (superclusterSlice R Λ Y r.1 r.2).attach,
          g q.1.1 q.1.2 (mem_superclusterSlice_fst_subset q.2)
            (mem_superclusterSlice_snd_subset q.2) := fun r ↦ by
    rw [← Finset.sum_attach (superclusterSlice R Λ Y r.1 r.2)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have h1 := mem_superclusterSlice_fst_subset q.2
    have h2 := mem_superclusterSlice_snd_subset q.2
    simp only [G, h1, h2, and_self, ↓reduceDIte]
  simp_rw [hslice_eq, pairs, Finset.sum_filter, Finset.sum_product]
  rw [← Finset.sum_attach (regionInterior R Λ).powerset]
  refine Finset.sum_congr rfl fun I₀ _ ↦ ?_
  rw [← Finset.sum_attach (regionInterior R Λ).powerset]

/-- Local indistinguishability estimate for two non-positive, relatively `a`-form-bounded
interactions `v₁, v₂` agreeing on `regionInterior R Λ'` (`sec:proof-LI`). -/
theorem thm_LI_of_nonpos [NeZero q] (R : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hrC : 2 * (2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) *
      (1 + 2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) * rConnCountConst D R < 1)
    {Λ Λ' Y : Finset (Lattice D)} (hΛ' : Λ' ⊆ Λ) (hY : Y ⊆ Λ') (hYconn : IsRConnected R Y)
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v₁ v₂ : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    (hh : ∀ z, IsGappedOnSite (h z))
    (hv₁ : ∀ x, (-(v₁ x)).PosSemidef) (hv₂ : ∀ x, (-(v₂ x)).PosSemidef)
    (hfb₁ : IsRelFormBounded R h v₁ a) (hfb₂ : IsRelFormBounded R h v₂ a)
    (hv_eq : ∀ x ∈ regionInterior R Λ', v₁ x = v₂ x)
    (hH₁ : (H R h v₁ Λ).IsHermitian) (hH₂ : (H R h v₂ Λ).IsHermitian)
    {β : ℝ} (hβ : 0 ≤ β) (B : LocalAlg Y q) :
    let p : ℝ := 2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)
    let θ : ℝ := 2 * p * (1 + p) * rConnCountConst D R
    ‖gibbsExp R h v₁ Λ hH₁ β (TauCeti.QuantumSpin.inclusion (hY.trans hΛ') B) -
      gibbsExp R h v₂ Λ hH₂ β (TauCeti.QuantumSpin.inclusion (hY.trans hΛ') B)‖ ≤
      (2 / (1 - θ)) * ‖B‖ * ((1 + p) / (2 * p)) ^ #Y *
        Real.exp (-(setDist (Y : Set (Lattice D))
          ((Λ \ Λ' : Finset (Lattice D)) : Set (Lattice D)) : ℝ) /
            ((2 * (max R 1 : ℝ)) / (-Real.log θ))) := by
  classical
  dsimp only
  set p : ℝ := 2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)
  set θ : ℝ := 2 * p * (1 + p) * rConnCountConst D R
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hp_pos : 0 < p := mul_pos (mul_pos two_pos ha0) (pow_pos hqpos _)
  have hθ_pos : 0 < θ :=
    mul_pos (mul_pos (mul_pos two_pos hp_pos) (by linarith)) (rConnCountConst_pos D R)
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hrC
  have hh_herm : ∀ z, (h z).IsHermitian := fun z ↦ (hh z).isHermitian
  by_cases hYne : Y.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hYne
    have hYΛ : Y ⊆ Λ := hY.trans hΛ'
    let w : ∀ (I J : Finset (Lattice D)),
        I ⊆ regionInterior R Λ → J ⊆ regionInterior R Λ → ℂ := fun I J hI hJ ↦
      obsConfigWeight R h v₁ β Λ I Y hI B * configWeight R h v₂ β Λ J hJ -
        obsConfigWeight R h v₂ β Λ I Y hI B * configWeight R h v₁ β Λ J hJ
    set P := (regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach
    let E' : {I // I ∈ (regionInterior R Λ).powerset} ×
        {J // J ∈ (regionInterior R Λ).powerset} → Prop :=
      fun r ↦ Disjoint (rConnComponent R (r.1.1 ∪ r.2.1 ∪ Y) y₀)
        (regionInterior R Λ \ regionInterior R Λ')
    have hdiff_eq :
        gibbsExp R h v₁ Λ hH₁ β (TauCeti.QuantumSpin.inclusion hYΛ B) -
          gibbsExp R h v₂ Λ hH₂ β (TauCeti.QuantumSpin.inclusion hYΛ B) =
        (Z0 h Λ β / Z R h v₁ Λ β) * (Z0 h Λ β / Z R h v₂ Λ β) *
          ∑ r ∈ P.filter (fun r ↦ ¬ E' r),
            w r.1.1 r.2.1 (Finset.mem_powerset.mp r.1.2) (Finset.mem_powerset.mp r.2.2) := by
      have hfactor :
          gibbsExp R h v₁ Λ hH₁ β (TauCeti.QuantumSpin.inclusion hYΛ B) -
            gibbsExp R h v₂ Λ hH₂ β (TauCeti.QuantumSpin.inclusion hYΛ B) =
          (Z0 h Λ β / Z R h v₁ Λ β) * (Z0 h Λ β / Z R h v₂ Λ β) *
            (((TauCeti.QuantumSpin.inclusion hYΛ B *
                NormedSpace.exp (-(β • H R h v₁ Λ))).trace / Z0 h Λ β) *
              (Z R h v₂ Λ β / Z0 h Λ β) -
            ((TauCeti.QuantumSpin.inclusion hYΛ B *
                NormedSpace.exp (-(β • H R h v₂ Λ))).trace / Z0 h Λ β) *
              (Z R h v₁ Λ β / Z0 h Λ β)) := by
        rw [gibbsExp_eq_trace_mul_div, gibbsExp_eq_trace_mul_div]
        have hZ0 := Z0_ne_zero hh_herm Λ β
        have hZ₁ := Z_ne_zero hh_herm hfb₁.isHermitian Λ β
        have hZ₂ := Z_ne_zero hh_herm hfb₂.isHermitian Λ β
        field_simp [hZ0, hZ₁, hZ₂]
      rw [hfactor]; congr 1
      rw [← sum_obsConfigWeight_eq_trace_div_Z0 R h hh_herm v₁ β Λ Y hYΛ B,
        ← sum_configWeight_eq_Z_div_Z0 R h hh_herm v₂ β Λ,
        ← sum_obsConfigWeight_eq_trace_div_Z0 R h hh_herm v₂ β Λ Y hYΛ B,
        ← sum_configWeight_eq_Z_div_Z0 R h hh_herm v₁ β Λ,
        Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product',
        ← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not P E']
      have hcancel : ∑ r ∈ P.filter E',
          w r.1.1 r.2.1 (Finset.mem_powerset.mp r.1.2) (Finset.mem_powerset.mp r.2.2) = 0 := by
        dsimp only [w]; rw [Finset.sum_sub_distrib, sub_eq_zero]
        exact thm_LI_swap_boundary R h β Λ Λ' Y hYconn hy₀ hv_eq B
      rw [hcancel, zero_add]
    set ℱ_S := Λ.powerset.filter fun S₀ ↦
      Y ⊆ S₀ ∧ IsRConnected R S₀ ∧ ¬ Disjoint S₀ (regionInterior R Λ \ regionInterior R Λ')
    let R₁ : Finset (Lattice D) → ℂ := fun S₀ ↦ (Z0 h Λ β / Z R h v₁ Λ β) *
      (Z R h v₁ (Λ \ regionClosure R Λ S₀) β / Z0 h (Λ \ regionClosure R Λ S₀) β)
    let R₂ : Finset (Lattice D) → ℂ := fun S₀ ↦ (Z0 h Λ β / Z R h v₂ Λ β) *
      (Z R h v₂ (Λ \ regionClosure R Λ S₀) β / Z0 h (Λ \ regionClosure R Λ S₀) β)
    let inner : Finset (Lattice D) → ℂ := fun S₀ ↦
      ∑ I₀ ∈ (regionInterior R Λ).powerset.attach, ∑ J₀ ∈ (regionInterior R Λ).powerset.attach,
        if I₀.1 ∪ J₀.1 ∪ Y = S₀ then
          w I₀.1 J₀.1 (Finset.mem_powerset.mp I₀.2) (Finset.mem_powerset.mp J₀.2) else 0
    have hresum :
        gibbsExp R h v₁ Λ hH₁ β (TauCeti.QuantumSpin.inclusion hYΛ B) -
          gibbsExp R h v₂ Λ hH₂ β (TauCeti.QuantumSpin.inclusion hYΛ B) =
        ∑ S₀ ∈ ℱ_S, R₁ S₀ * R₂ S₀ * inner S₀ := by
      rw [hdiff_eq, sum_surviving_eq_sum_superclusters R hΛ' hY hYconn hy₀ w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₀ hS₀ ↦ ?_
      obtain ⟨_, _, hS₀conn, _⟩ := Finset.mem_filter.mp hS₀
      have hslice : ∀ (I₀ J₀ : {K // K ∈ (regionInterior R Λ).powerset}),
          (if I₀.1 ∪ J₀.1 ∪ Y = S₀ then
            ∑ r ∈ (superclusterSlice R Λ Y I₀.1 J₀.1).attach,
              w r.1.1 r.1.2 (mem_superclusterSlice_fst_subset r.2)
                (mem_superclusterSlice_snd_subset r.2) else 0) =
            ((Z R h v₁ (Λ \ regionClosure R Λ S₀) β / Z0 h (Λ \ regionClosure R Λ S₀) β) *
              (Z R h v₂ (Λ \ regionClosure R Λ S₀) β / Z0 h (Λ \ regionClosure R Λ S₀) β)) *
            (if I₀.1 ∪ J₀.1 ∪ Y = S₀ then
              w I₀.1 J₀.1 (Finset.mem_powerset.mp I₀.2) (Finset.mem_powerset.mp J₀.2) else 0) := by
        intro I₀ J₀; split_ifs with hcov
        · have hne : (I₀.1 ∪ J₀.1 ∪ Y).Nonempty := ⟨y₀, Finset.mem_union_right _ hy₀⟩
          have hconn : IsRConnected R (I₀.1 ∪ J₀.1 ∪ Y) := hcov.symm ▸ hS₀conn
          dsimp only [w]; rw [Finset.sum_sub_distrib]
          have h1 := lem_superclust_two R h hh_herm v₁ v₂ β Λ Y Y ∅ I₀.1 J₀.1 Subset.rfl
            (Finset.empty_subset _) (Finset.mem_powerset.mp I₀.2) (Finset.mem_powerset.mp J₀.2)
            hne hconn B (1 : LocalAlg ∅ q)
          have h2 := lem_superclust_two R h hh_herm v₂ v₁ β Λ Y Y ∅ I₀.1 J₀.1 Subset.rfl
            (Finset.empty_subset _) (Finset.mem_powerset.mp I₀.2) (Finset.mem_powerset.mp J₀.2)
            hne hconn B (1 : LocalAlg ∅ q)
          simp only [← configWeight_def, hcov] at h1 h2; rw [h1, h2]; ring
        · rw [mul_zero]
      dsimp only [R₁, R₂, inner]; simp_rw [hslice, ← Finset.mul_sum]; ring
    have hw_bound : ∀ {I₀ J₀ : Finset (Lattice D)}
        (hI₀ : I₀ ⊆ regionInterior R Λ) (hJ₀ : J₀ ⊆ regionInterior R Λ),
        ‖w I₀ J₀ hI₀ hJ₀‖ ≤ 2 * ‖B‖ * p ^ (#I₀ + #J₀) := by
      intro I₀ J₀ hI₀ hJ₀
      have hm : ∀ {va vb : (x : Lattice D) → LocalAlg (latticeBall R x) q},
          IsRelFormBounded R h va a → IsRelFormBounded R h vb a →
          ‖obsConfigWeight R h va β Λ I₀ Y hI₀ B * configWeight R h vb β Λ J₀ hJ₀‖ ≤
            ‖B‖ * p ^ (#I₀ + #J₀) := fun hfba hfbb ↦ by
        rw [norm_mul, pow_add, ← mul_assoc]
        exact mul_le_mul (norm_obsConfigWeight_le hβ ha0.le ha1 hh hfba hI₀ B)
          (norm_configWeight_le hβ ha0.le ha1 hh hfbb hJ₀) (norm_nonneg _) (by positivity)
      dsimp only [w]
      calc _ ≤ _ + _ := norm_sub_le _ _
        _ ≤ ‖B‖ * p ^ (#I₀ + #J₀) + ‖B‖ * p ^ (#I₀ + #J₀) :=
            add_le_add (hm hfb₁ hfb₂) (hm hfb₂ hfb₁)
        _ = 2 * ‖B‖ * p ^ (#I₀ + #J₀) := by ring
    have hS₀_bound : ∀ S₀ ∈ ℱ_S, ‖R₁ S₀ * R₂ S₀ * inner S₀‖ ≤
        2 * ‖B‖ * ((1 + p) / (2 * p)) ^ #Y * (2 * p * (1 + p)) ^ #S₀ := fun S₀ hS₀ ↦ by
      obtain ⟨_, hYS₀, _, _⟩ := Finset.mem_filter.mp hS₀
      have hinner : ‖inner S₀‖ ≤
          2 * ‖B‖ * ((1 + p) / (2 * p)) ^ #Y * (2 * p * (1 + p)) ^ #S₀ :=
        calc ‖inner S₀‖
            ≤ ∑ I₀ ∈ (regionInterior R Λ).powerset.attach,
                ∑ J₀ ∈ (regionInterior R Λ).powerset.attach,
                  2 * ‖B‖ * (if I₀.1 ∪ J₀.1 ∪ Y = S₀ then p ^ (#I₀.1 + #J₀.1) else 0) :=
              (norm_sum_le _ _).trans <| Finset.sum_le_sum fun I₀ _ ↦
                (norm_sum_le _ _).trans <| Finset.sum_le_sum fun J₀ _ ↦ by
                  split_ifs
                  · exact hw_bound (Finset.mem_powerset.mp I₀.2) (Finset.mem_powerset.mp J₀.2)
                  · simp
          _ = 2 * ‖B‖ * ∑ I₀ ∈ (regionInterior R Λ).powerset,
                ∑ J₀ ∈ (regionInterior R Λ).powerset,
                  if I₀ ∪ J₀ ∪ Y = S₀ then p ^ (#I₀ + #J₀) else 0 := by
              simp_rw [← Finset.mul_sum]; congr 1
              rw [Finset.sum_attach (regionInterior R Λ).powerset
                (f := fun I₀ ↦ ∑ J₀ ∈ (regionInterior R Λ).powerset.attach,
                  if I₀ ∪ J₀.1 ∪ Y = S₀ then p ^ (#I₀ + #J₀.1) else 0)]
              refine Finset.sum_congr rfl fun I₀ _ ↦ Finset.sum_attach (regionInterior R Λ).powerset
                (f := fun J₀ ↦ if I₀ ∪ J₀ ∪ Y = S₀ then p ^ (#I₀ + #J₀) else 0)
          _ ≤ 2 * ‖B‖ * ((1 + p) ^ (2 * #Y) * (2 * p * (1 + p)) ^ #(S₀ \ Y)) :=
              mul_le_mul_of_nonneg_left (inner_sum_interior_union_cover_le R Λ hYS₀ hp_pos.le)
                (by positivity)
          _ = 2 * ‖B‖ * ((1 + p) / (2 * p)) ^ #Y * (2 * p * (1 + p)) ^ #S₀ := by
              rw [inner_sum_union_cover_le_total hYS₀ hp_pos]; ring
      rw [norm_mul, norm_mul]
      calc _ ≤ 1 * 1 * (2 * ‖B‖ * ((1 + p) / (2 * p)) ^ #Y * (2 * p * (1 + p)) ^ #S₀) :=
            mul_le_mul (mul_le_mul (norm_ratiopartition_le hh_herm hv₁ Λ S₀ hβ)
              (norm_ratiopartition_le hh_herm hv₂ Λ S₀ hβ) (norm_nonneg _) zero_le_one)
              hinner (norm_nonneg _) (by positivity)
        _ = 2 * ‖B‖ * ((1 + p) / (2 * p)) ^ #Y * (2 * p * (1 + p)) ^ #S₀ := by ring
    set d : ℕ := setDist (Y : Set (Lattice D)) ((Λ \ Λ' : Finset (Lattice D)) : Set (Lattice D))
    set m : ℕ := 2 * max R 1
    set k₀ : ℕ := (d + m - 1) / m
    have hℱ_sub : ℱ_S ⊆ Λ.powerset.filter (fun S ↦ y₀ ∈ S ∧ IsRConnected R S ∧ k₀ ≤ #S) := by
      intro S₀ hS₀
      obtain ⟨hS₀Λ, hYS₀, hS₀conn, hhit⟩ := Finset.mem_filter.mp hS₀
      exact Finset.mem_filter.mpr
        ⟨hS₀Λ, hYS₀ hy₀, hS₀conn, li_cluster_card_ge hY hy₀ hYS₀ hS₀conn hhit⟩
    have hθ_pow : θ ^ k₀ ≤ Real.exp (-(d : ℝ) / ((2 * (max R 1 : ℝ)) / (-Real.log θ))) := by
      have hd_le : d ≤ m * k₀ := by
        have hrem : d + m - 1 = m * k₀ + (d + m - 1) % m := (Nat.div_add_mod (d + m - 1) m).symm
        have hlt : (d + m - 1) % m < m := Nat.mod_lt _ (by positivity)
        omega
      have hlog_neg : Real.log θ < 0 := Real.log_neg hθ_pos hrC
      have hdm : (d : ℝ) / (2 * (max R 1 : ℝ)) ≤ (k₀ : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (max R 1 : ℝ)),
          show (2 * (max R 1 : ℝ)) = (m : ℝ) by simp only [m]; push_cast; rfl, mul_comm]
        exact_mod_cast hd_le
      have hexp_eq : -(d : ℝ) / ((2 * (max R 1 : ℝ)) / (-Real.log θ)) =
          ((d : ℝ) / (2 * (max R 1 : ℝ))) * Real.log θ := by
        have hne : -Real.log θ ≠ 0 := ne_of_gt (neg_pos.mpr hlog_neg)
        have h2m : (2 * (max R 1 : ℝ)) ≠ 0 := by positivity
        field_simp [hne, h2m]
      calc θ ^ k₀ = Real.exp ((k₀ : ℝ) * Real.log θ) := by
            rw [Real.exp_nat_mul, Real.exp_log hθ_pos]
        _ ≤ Real.exp (((d : ℝ) / (2 * (max R 1 : ℝ))) * Real.log θ) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hdm hlog_neg.le)
        _ = Real.exp (-(d : ℝ) / ((2 * (max R 1 : ℝ)) / (-Real.log θ))) := by rw [hexp_eq]
    calc ‖gibbsExp R h v₁ Λ hH₁ β (TauCeti.QuantumSpin.inclusion hYΛ B) -
            gibbsExp R h v₂ Λ hH₂ β (TauCeti.QuantumSpin.inclusion hYΛ B)‖
        ≤ ∑ S₀ ∈ ℱ_S, 2 * ‖B‖ * ((1 + p) / (2 * p)) ^ #Y * (2 * p * (1 + p)) ^ #S₀ := by
            rw [hresum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hS₀_bound)
      _ = 2 * ‖B‖ * ((1 + p) / (2 * p)) ^ #Y * ∑ S₀ ∈ ℱ_S, (2 * p * (1 + p)) ^ #S₀ := by
            rw [← Finset.mul_sum]
      _ ≤ 2 * ‖B‖ * ((1 + p) / (2 * p)) ^ #Y *
            ∑ S₀ ∈ Λ.powerset.filter (fun S ↦ y₀ ∈ S ∧ IsRConnected R S ∧ k₀ ≤ #S),
              (2 * p * (1 + p)) ^ #S₀ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hℱ_sub fun _ _ _ ↦ by positivity)
              (by positivity)
      _ ≤ 2 * ‖B‖ * ((1 + p) / (2 * p)) ^ #Y * (θ ^ k₀ / (1 - θ)) :=
            mul_le_mul_of_nonneg_left
              (sum_rConn_clusters_pow_le R y₀ Λ k₀ (by positivity) hrC) (by positivity)
      _ ≤ 2 * ‖B‖ * ((1 + p) / (2 * p)) ^ #Y *
            (Real.exp (-(d : ℝ) / ((2 * (max R 1 : ℝ)) / (-Real.log θ))) / (1 - θ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hθ_pow h1mθ_pos.le)
              (by positivity)
      _ = (2 / (1 - θ)) * ‖B‖ * ((1 + p) / (2 * p)) ^ #Y *
            Real.exp (-(d : ℝ) / ((2 * (max R 1 : ℝ)) / (-Real.log θ))) := by ring
  · obtain rfl : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hYne
    obtain ⟨c, rfl⟩ := localAlg_empty_eq_smul_one B
    have hval : ∀ (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
        (hv : ∀ x, (v x).IsHermitian) (hH : (H R h v Λ).IsHermitian),
        gibbsExp R h v Λ hH β (TauCeti.QuantumSpin.inclusion (hY.trans hΛ') (c • 1)) = c := by
      intro v hv hH
      rw [map_smul, map_one, gibbsExp_eq_trace_mul_div, smul_mul_assoc, one_mul,
        Matrix.trace_smul, smul_eq_mul, ← Z_def, mul_div_cancel_right₀ c (Z_ne_zero hh_herm hv Λ β)]
    rw [hval v₁ hfb₁.isHermitian hH₁, hval v₂ hfb₂.isHermitian hH₂, sub_self, norm_zero]
    positivity

end NonPosLI

/-! ### 4. Explicit Constants and Main Theorem (`thm:LI`, `eq:thm-LI`) -/

section MainTheorem

/-- Explicit relative form-bound threshold `a = 1 / (32 q^{(2R+1)^D} C_{D,R})` for local
indistinguishability (`thm:LI`), matching the threshold for decay of correlations. -/
noncomputable def liA (D q R : ℕ) : ℝ :=
  1 / (32 * (q : ℝ) ^ ((2 * R + 1) ^ D) * rConnCountConst D R)

/-- Definitional expansion of `liA`. -/
theorem liA_def (D q R : ℕ) :
    liA D q R = 1 / (32 * (q : ℝ) ^ ((2 * R + 1) ^ D) * rConnCountConst D R) :=
  (rfl)

/-- Explicit prefactor `C₁` for local indistinguishability (`thm:LI`). -/
noncomputable def liC1 (D q R : ℕ) : ℝ :=
  let p := 4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)
  2 / (1 - 2 * p * (1 + p) * rConnCountConst D R)

/-- Definitional expansion of `liC1`. -/
theorem liC1_def (D q R : ℕ) :
    liC1 D q R =
      2 / (1 - 2 * (4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)) *
        (1 + 4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)) * rConnCountConst D R) :=
  (rfl)

/-- Explicit volume-exponent constant `C₂` for local indistinguishability (`thm:LI`). -/
noncomputable def liC2 (D q R : ℕ) : ℝ :=
  let p := 4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)
  Real.log ((1 + p) / (2 * p))

/-- Definitional expansion of `liC2`. -/
theorem liC2_def (D q R : ℕ) :
    liC2 D q R =
      Real.log ((1 + 4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)) /
        (2 * (4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)))) :=
  (rfl)

/-- Explicit correlation length `ξ_LI` for local indistinguishability (`thm:LI`). -/
noncomputable def liXi (D q R : ℕ) : ℝ :=
  let p := 4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)
  (2 * (max R 1 : ℝ)) / (-Real.log (2 * p * (1 + p) * rConnCountConst D R))

/-- Definitional expansion of `liXi`. -/
theorem liXi_def (D q R : ℕ) :
    liXi D q R =
      (2 * (max R 1 : ℝ)) /
        (-Real.log (2 * (4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)) *
          (1 + 4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)) * rConnCountConst D R)) :=
  (rfl)

private lemma li_p_eq (D q R : ℕ) [NeZero q] :
    4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D) = 1 / (8 * rConnCountConst D R) := by
  rw [liA_def]
  have hq : (q : ℝ) ^ ((2 * R + 1) ^ D) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hC : rConnCountConst D R ≠ 0 := (rConnCountConst_pos D R).ne'
  field_simp [hq, hC]; ring

private lemma li_theta_lt_one (D q R : ℕ) [NeZero q] :
    2 * (4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)) *
      (1 + 4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)) * rConnCountConst D R < 1 := by
  rw [li_p_eq D q R]
  have hC1 : 1 ≤ rConnCountConst D R := one_le_rConnCountConst D R
  have hCpos : 0 < rConnCountConst D R := rConnCountConst_pos D R
  have hle : 1 / (8 * rConnCountConst D R) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]; linarith
  have heq : 2 * (1 / (8 * rConnCountConst D R)) *
      (1 + 1 / (8 * rConnCountConst D R)) * rConnCountConst D R =
      (1 + 1 / (8 * rConnCountConst D R)) / 4 := by
    field_simp [hCpos.ne']; ring
  rw [heq]; linarith

/-- The relative form-bound threshold `liA D q R` lies in `(0, 1)`. -/
theorem liA_mem_Ioo (D q R : ℕ) [NeZero q] : liA D q R ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [Set.mem_Ioo, liA_def]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ ((2 * R + 1) ^ D) := by
    exact_mod_cast Nat.one_le_pow _ q (Nat.pos_of_ne_zero (NeZero.ne q))
  have hC1 : 1 ≤ rConnCountConst D R := one_le_rConnCountConst D R
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith)⟩

/-- Positivity of `liC1 D q R`. -/
theorem liC1_pos (D q R : ℕ) [NeZero q] : 0 < liC1 D q R := by
  rw [liC1_def]; exact div_pos two_pos (sub_pos.mpr (li_theta_lt_one D q R))

/-- Positivity of `liC2 D q R`. -/
theorem liC2_pos (D q R : ℕ) [NeZero q] : 0 < liC2 D q R := by
  rw [liC2_def, li_p_eq D q R]
  have hC1 : 1 ≤ rConnCountConst D R := one_le_rConnCountConst D R
  have hCpos : 0 < rConnCountConst D R := rConnCountConst_pos D R
  refine Real.log_pos <| (one_lt_div (by positivity)).mpr ?_
  have hle : 1 / (8 * rConnCountConst D R) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]; linarith
  linarith [show (0 : ℝ) < 1 / (8 * rConnCountConst D R) by positivity]

/-- Positivity of `liXi D q R`. -/
theorem liXi_pos (D q R : ℕ) [NeZero q] : 0 < liXi D q R := by
  rw [liXi_def]
  have hθ_pos :
      0 < 2 * (4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)) *
        (1 + 4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)) * rConnCountConst D R := by
    rw [li_p_eq D q R]; have := rConnCountConst_pos D R; positivity
  exact div_pos (by positivity) (neg_pos.mpr (Real.log_neg hθ_pos (li_theta_lt_one D q R)))

/-- **Theorem `thm:LI` (`eq:thm-LI`) with explicit constants**: local indistinguishability
uniformly in inverse temperature `β ≥ 0` and finite volumes `Λ' ⊆ Λ`, stated with the explicit
constants `liA`, `liC1`, `liC2`, `liXi`. -/
theorem thm_LI_explicit (D q R : ℕ) [NeZero q]
    (Λ Λ' : Finset (Lattice D)) (hΛ' : Λ' ⊆ Λ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (hh : ∀ x, IsGappedOnSite (h x))
    (hfb : IsRelFormBounded R h v (liA D q R))
    (β : ℝ) (hβ : 0 ≤ β)
    (Y : Finset (Lattice D)) (hY : Y ⊆ Λ') (hYconn : IsRConnected R Y)
    (B : LocalAlg Y q) :
    ‖gibbsExp R h v Λ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ) β
        (TauCeti.QuantumSpin.inclusion (hY.trans hΛ') B) -
      gibbsExp R h v Λ' (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ') β
        (TauCeti.QuantumSpin.inclusion hY B)‖ ≤
      liC1 D q R * ‖B‖ * Real.exp (liC2 D q R * (#Y : ℝ)) *
        Real.exp (-(setDist (Y : Set (Lattice D))
          ((Λ \ Λ' : Finset (Lattice D)) : Set (Lattice D)) : ℝ) / liXi D q R) := by
  set a : ℝ := liA D q R
  have ha0 : 0 < a := (liA_mem_Ioo D q R).1
  have h2a0 : 0 < 2 * a := by linarith
  have h2a1 : 2 * a < 1 := by
    rw [show a = liA D q R from rfl, liA_def]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ ((2 * R + 1) ^ D) := by
      exact_mod_cast Nat.one_le_pow _ q (Nat.pos_of_ne_zero (NeZero.ne q))
    have hC1 : 1 ≤ rConnCountConst D R := one_le_rConnCountConst D R
    rw [mul_one_div, div_lt_one (by positivity)]
    nlinarith
  have hp_eq : 2 * (2 * a) * (q : ℝ) ^ ((2 * R + 1) ^ D) =
      4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D) := by ring
  have hrC : 2 * (2 * (2 * a) * (q : ℝ) ^ ((2 * R + 1) ^ D)) *
      (1 + 2 * (2 * a) * (q : ℝ) ^ ((2 * R + 1) ^ D)) * rConnCountConst D R < 1 := by
    rw [hp_eq]; exact li_theta_lt_one D q R
  set hT := shiftedH R Λ h a
  set v₁ := shiftedV R h v a
  set v₂ := shiftedVTrunc R Λ' h v a
  have hhT : ∀ z, IsGappedOnSite (hT z) := isGappedOnSite_shiftedH hh ha0.le
  have hv₁ : ∀ x, (-(v₁ x)).PosSemidef := neg_shiftedV_posSemidef hh hfb
  have hv₂ : ∀ x, (-(v₂ x)).PosSemidef := neg_shiftedVTrunc_posSemidef hh hfb ha0.le
  have hfb₁ : IsRelFormBounded R hT v₁ (2 * a) := isRelFormBounded_shiftedV hh hfb ha0.le
  have hfb₂ : IsRelFormBounded R hT v₂ (2 * a) := isRelFormBounded_shiftedVTrunc hh hfb ha0.le
  have hv_eq : ∀ x ∈ regionInterior R Λ', v₁ x = v₂ x :=
    fun _ hx ↦ (shiftedVTrunc_eq_shiftedV_of_mem_interior R Λ' h v a hx).symm
  have hH₁ : (H R hT v₁ Λ).IsHermitian :=
    isHermitian_H (fun x ↦ (hhT x).isHermitian) hfb₁.isHermitian Λ
  have hH₂ : (H R hT v₂ Λ).IsHermitian :=
    isHermitian_H (fun x ↦ (hhT x).isHermitian) hfb₂.isHermitian Λ
  have hG₁ :
      gibbsExp R h v Λ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ) β
          (TauCeti.QuantumSpin.inclusion (hY.trans hΛ') B) =
        gibbsExp R hT v₁ Λ hH₁ β (TauCeti.QuantumSpin.inclusion (hY.trans hΛ') B) :=
    gibbsExp_congr_H R _ hH₁ (H_shifted_eq R Λ h v a).symm β _
  have hG₂ :
      gibbsExp R h v Λ' (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ') β
          (TauCeti.QuantumSpin.inclusion hY B) =
        gibbsExp R hT v₂ Λ hH₂ β (TauCeti.QuantumSpin.inclusion (hY.trans hΛ') B) :=
    (gibbsExp_truncated_eq R h hT v v₂ hΛ' hY (fun x ↦ (hh x).isHermitian) hH₂
      (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ')
      (H_shiftedTrunc_eq R hΛ' h v a) β B).symm
  rw [hG₁, hG₂]
  have hbound := thm_LI_of_nonpos R h2a0 h2a1 hrC hΛ' hY hYconn hhT hv₁ hv₂ hfb₁ hfb₂ hv_eq
    hH₁ hH₂ hβ B
  dsimp only at hbound
  have hp_pos : 0 < 4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D) := by
    rw [li_p_eq D q R]; have := rConnCountConst_pos D R; positivity
  have hexpY :
      ((1 + 4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)) /
          (2 * (4 * liA D q R * (q : ℝ) ^ ((2 * R + 1) ^ D)))) ^ #Y =
        Real.exp (liC2 D q R * (#Y : ℝ)) := by
    rw [mul_comm (liC2 D q R) (#Y : ℝ), Real.exp_nat_mul, liC2_def, Real.exp_log (by positivity)]
  simpa only [hp_eq, ← liC1_def, ← liXi_def, hexpY] using hbound

/-- **Theorem `thm:LI` (`eq:thm-LI`)** (`arXiv:2508.15907v2`, Section 2.2): local
indistinguishability of finite-volume Gibbs states uniformly in inverse temperature `β ≥ 0` and
regions `Λ' ⊆ Λ`. -/
theorem thm_LI (D q R : ℕ) [NeZero q] :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ ξ > (0 : ℝ),
      ∀ (Λ Λ' : Finset (Lattice D)) (hΛ' : Λ' ⊆ Λ)
        (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
        (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
        (hh : ∀ x, IsGappedOnSite (h x))
        (hfb : IsRelFormBounded R h v a)
        (β : ℝ), 0 ≤ β →
        ∀ (Y : Finset (Lattice D)) (hY : Y ⊆ Λ'), IsRConnected R Y →
        ∀ (B : LocalAlg Y q),
        ‖gibbsExp R h v Λ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ) β
            (TauCeti.QuantumSpin.inclusion (hY.trans hΛ') B) -
          gibbsExp R h v Λ' (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ') β
            (TauCeti.QuantumSpin.inclusion hY B)‖ ≤
          C₁ * ‖B‖ * Real.exp (C₂ * (#Y : ℝ)) *
            Real.exp (-(setDist (Y : Set (Lattice D))
              ((Λ \ Λ' : Finset (Lattice D)) : Set (Lattice D)) : ℝ) / ξ) :=
  ⟨liA D q R, liA_mem_Ioo D q R, liC1 D q R, liC1_pos D q R, liC2 D q R, liC2_pos D q R,
    liXi D q R, liXi_pos D q R, thm_LI_explicit D q R⟩

end MainTheorem

end Papers.arxiv_2508_15907

end
