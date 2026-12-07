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
public import Papers.arxiv_2508_15907.Defs
public import Papers.arxiv_2508_15907.PartitionAndCounting
import Papers.arxiv_2508_15907.AnalyticBound
import Papers.arxiv_2508_15907.ClusterExpansion
import Papers.arxiv_2508_15907.WlogShift

/-!
# Uniform-in-Temperature Decay of Correlations (`thm:DoC`)

Proof of uniform-in-temperature exponential decay of correlations for finite-range, weakly
interacting quantum spin systems (`thm:DoC`, `eq:thm-DoC`), matching Section 2.2 (`sec:mainres`)
and Section 3.5 (`sec:pfmain`) of `arXiv:2508.15907v2`.

## Main declarations

* Covariance helper: `gibbsCov`, `gibbsCov_def`, `gibbsCov_eq_zero_of_empty_left`,
  `gibbsCov_eq_zero_of_empty_right`.
* Non-positive interaction bound: `thm_DoC_of_nonpos`.
* Explicit constants: `docA`, `docA_def`, `docA_mem_Ioo`, `docC1`, `docC1_def`, `docC1_pos`,
  `docC2`, `docC2_def`, `docC2_pos`, `docXi`, `docXi_def`, `docXi_pos`.
* Main theorems: `thm_DoC_explicit` and `thm_DoC`.

## Source correspondence

Formalizes `arXiv:2508.15907v2`:
* Section 2.2 (`sec:mainres`, `thm:DoC`, `eq:thm-DoC`);
* Section 3.5 (`sec:pfmain`, proof of `thm:DoC`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15907

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-! ### 1. Gibbs Covariance and Weight Bounds -/

section GibbsCovariance

variable {D q : ℕ}

/-- Connected correlation function (covariance) of local observables `A ∈ LocalAlg X q` and
`B ∈ LocalAlg Y q` in the finite-volume Gibbs state on `Λ`. -/
noncomputable def gibbsCov [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (Λ : Finset (Lattice D)) (hH : (H R h v Λ).IsHermitian) (β : ℝ)
    {X Y : Finset (Lattice D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (A : LocalAlg X q) (B : LocalAlg Y q) : ℂ :=
  gibbsExp R h v Λ hH β (TauCeti.QuantumSpin.inclusion hX A * TauCeti.QuantumSpin.inclusion hY B) -
    gibbsExp R h v Λ hH β (TauCeti.QuantumSpin.inclusion hX A) *
      gibbsExp R h v Λ hH β (TauCeti.QuantumSpin.inclusion hY B)

/-- Definitional expansion of `gibbsCov`. -/
theorem gibbsCov_def [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (Λ : Finset (Lattice D)) (hH : (H R h v Λ).IsHermitian) (β : ℝ)
    {X Y : Finset (Lattice D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (A : LocalAlg X q) (B : LocalAlg Y q) :
    gibbsCov R h v Λ hH β hX hY A B =
      gibbsExp R h v Λ hH β
          (TauCeti.QuantumSpin.inclusion hX A * TauCeti.QuantumSpin.inclusion hY B) -
        gibbsExp R h v Λ hH β (TauCeti.QuantumSpin.inclusion hX A) *
          gibbsExp R h v Λ hH β (TauCeti.QuantumSpin.inclusion hY B) :=
  (rfl)

private lemma localAlg_empty_eq_smul_one (A : LocalAlg (D := D) ∅ q) :
    ∃ c : ℂ, A = c • (1 : LocalAlg (D := D) ∅ q) := by
  let σ₀ : (∅ : Finset (Lattice D)) → Fin q := fun x ↦ absurd x.2 (Finset.notMem_empty _)
  refine ⟨A σ₀ σ₀, ?_⟩
  ext σ τ
  have hσ : σ = σ₀ := funext fun x ↦ absurd x.2 (Finset.notMem_empty _)
  have hτ : τ = σ₀ := funext fun x ↦ absurd x.2 (Finset.notMem_empty _)
  subst hσ; subst hτ; simp

private lemma gibbsExp_one [NeZero q] (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (Λ : Finset (Lattice D))
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (v x).IsHermitian)
    (hH : (H R h v Λ).IsHermitian) (β : ℝ) : gibbsExp R h v Λ hH β (1 : LocalAlg Λ q) = 1 := by
  rw [gibbsExp_eq_trace_mul_div, one_mul, ← Z_def, div_self (Z_ne_zero hh hv Λ β)]

private lemma gibbsExp_smul [NeZero q] (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (Λ : Finset (Lattice D))
    (hH : (H R h v Λ).IsHermitian) (β : ℝ) (c : ℂ) (O : LocalAlg Λ q) :
    gibbsExp R h v Λ hH β (c • O) = c * gibbsExp R h v Λ hH β O := by
  rw [gibbsExp_eq_trace_mul_div, gibbsExp_eq_trace_mul_div, smul_mul_assoc, Matrix.trace_smul,
    smul_eq_mul, mul_div_assoc]

/-- The Gibbs covariance vanishes when the first observable has empty support. -/
theorem gibbsCov_eq_zero_of_empty_left [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (Λ : Finset (Lattice D))
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (v x).IsHermitian)
    (hH : (H R h v Λ).IsHermitian) (β : ℝ) {Y : Finset (Lattice D)}
    (hX : (∅ : Finset (Lattice D)) ⊆ Λ) (hY : Y ⊆ Λ) (A : LocalAlg ∅ q) (B : LocalAlg Y q) :
    gibbsCov R h v Λ hH β hX hY A B = 0 := by
  obtain ⟨c, rfl⟩ := localAlg_empty_eq_smul_one A
  rw [gibbsCov_def, map_smul, map_one, smul_mul_assoc, one_mul, gibbsExp_smul, gibbsExp_smul,
    gibbsExp_one R h v Λ hh hv hH β, mul_one, sub_self]

/-- The Gibbs covariance vanishes when the second observable has empty support. -/
theorem gibbsCov_eq_zero_of_empty_right [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (Λ : Finset (Lattice D))
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (v x).IsHermitian)
    (hH : (H R h v Λ).IsHermitian) (β : ℝ) {X : Finset (Lattice D)}
    (hX : X ⊆ Λ) (hY : (∅ : Finset (Lattice D)) ⊆ Λ) (A : LocalAlg X q) (B : LocalAlg ∅ q) :
    gibbsCov R h v Λ hH β hX hY A B = 0 := by
  obtain ⟨c, rfl⟩ := localAlg_empty_eq_smul_one B
  rw [gibbsCov_def, map_smul, map_one, mul_smul_comm, mul_one, gibbsExp_smul, gibbsExp_smul,
    gibbsExp_one R h v Λ hh hv hH β, mul_one, mul_comm, sub_self]

private lemma gibbsCov_shifted_eq [NeZero q] (R : ℕ) (Λ : Finset (Lattice D))
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (a β : ℝ)
    (hH : (H R h v Λ).IsHermitian)
    (hH' : (H R (shiftedH R Λ h a) (shiftedV R h v a) Λ).IsHermitian)
    {X Y : Finset (Lattice D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (A : LocalAlg X q) (B : LocalAlg Y q) :
    gibbsCov R (shiftedH R Λ h a) (shiftedV R h v a) Λ hH' β hX hY A B =
      gibbsCov R h v Λ hH β hX hY A B := by
  have hexp : ∀ O : LocalAlg Λ q,
      gibbsExp R (shiftedH R Λ h a) (shiftedV R h v a) Λ hH' β O = gibbsExp R h v Λ hH β O :=
    fun O ↦ by rw [gibbsExp_eq_trace_mul_div, gibbsExp_eq_trace_mul_div, H_shifted_eq, Z_shifted_eq]
  rw [gibbsCov_def, gibbsCov_def, hexp, hexp, hexp]

private noncomputable def covTerm (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ X Y : Finset (Lattice D)) (A : LocalAlg X q) (B : LocalAlg Y q)
    (ij : Finset (Lattice D) × Finset (Lattice D)) : ℂ :=
  if hq : ij.1 ⊆ regionInterior R Λ ∧ ij.2 ⊆ regionInterior R Λ then
    configWeight R h v β Λ ij.1 hq.1 *
      obsConfigWeight R h v β Λ ij.2 (X ∪ Y) hq.2
        (TauCeti.QuantumSpin.inclusion Finset.subset_union_left A *
          TauCeti.QuantumSpin.inclusion Finset.subset_union_right B) -
    obsConfigWeight R h v β Λ ij.1 X hq.1 A * obsConfigWeight R h v β Λ ij.2 Y hq.2 B
  else 0

private lemma covTerm_of_subset (R : ℕ) (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q) (β : ℝ)
    (Λ X Y : Finset (Lattice D)) (A : LocalAlg X q) (B : LocalAlg Y q)
    {I J : Finset (Lattice D)} (hI : I ⊆ regionInterior R Λ) (hJ : J ⊆ regionInterior R Λ) :
    covTerm R h v β Λ X Y A B (I, J) =
      configWeight R h v β Λ I hI *
        obsConfigWeight R h v β Λ J (X ∪ Y) hJ
          (TauCeti.QuantumSpin.inclusion Finset.subset_union_left A *
            TauCeti.QuantumSpin.inclusion Finset.subset_union_right B) -
      obsConfigWeight R h v β Λ I X hI A * obsConfigWeight R h v β Λ J Y hJ B := by
  dsimp only [covTerm]
  split_ifs with hq
  · rfl
  · exact absurd ⟨hI, hJ⟩ hq

private lemma norm_covTerm_le [NeZero q] {R : ℕ} {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q} {β a : ℝ}
    {Λ X Y : Finset (Lattice D)} (hβ : 0 ≤ β) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hh : ∀ z, IsGappedOnSite (h z)) (hfb : IsRelFormBounded R h v a)
    (A : LocalAlg X q) (B : LocalAlg Y q) (ij : Finset (Lattice D) × Finset (Lattice D)) :
    ‖covTerm R h v β Λ X Y A B ij‖ ≤
      (2 * ‖A‖ * ‖B‖) * (2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) ^ (#ij.1 + #ij.2) := by
  set p : ℝ := 2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)
  have hp0 : 0 ≤ p := by positivity
  by_cases hij : ij.1 ⊆ regionInterior R Λ ∧ ij.2 ⊆ regionInterior R Λ
  · rcases ij with ⟨I, J⟩
    obtain ⟨hI, hJ⟩ := hij
    rw [covTerm_of_subset R h v β Λ X Y A B hI hJ]
    set AB : LocalAlg (X ∪ Y) q :=
      TauCeti.QuantumSpin.inclusion Finset.subset_union_left A *
        TauCeti.QuantumSpin.inclusion Finset.subset_union_right B
    have hnorm1 : ‖(1 : LocalAlg (D := D) ∅ q)‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    have hnormAB : ‖AB‖ ≤ ‖A‖ * ‖B‖ := by
      calc ‖AB‖ ≤ ‖TauCeti.QuantumSpin.inclusion Finset.subset_union_left A‖ *
            ‖TauCeti.QuantumSpin.inclusion Finset.subset_union_right B‖ := Matrix.l2_opNorm_mul _ _
        _ = ‖A‖ * ‖B‖ := by rw [norm_inclusion, norm_inclusion]
    have h1 : ‖configWeight R h v β Λ I hI‖ ≤ p ^ #I := by
      rw [configWeight_def, obsConfigWeight_def]
      exact (norm_trace_mul_T_op_div_Z0_le hβ ha0 ha1 hh hfb hI (1 : LocalAlg ∅ q)).trans
        ((mul_le_mul_of_nonneg_right hnorm1 (pow_nonneg hp0 _)).trans_eq (one_mul _))
    have h2 : ‖obsConfigWeight R h v β Λ J (X ∪ Y) hJ AB‖ ≤ ‖A‖ * ‖B‖ * p ^ #J := by
      rw [obsConfigWeight_def]
      exact (norm_trace_mul_T_op_div_Z0_le hβ ha0 ha1 hh hfb hJ AB).trans
        (mul_le_mul_of_nonneg_right hnormAB (pow_nonneg hp0 _))
    have h3 : ‖obsConfigWeight R h v β Λ I X hI A‖ ≤ ‖A‖ * p ^ #I := by
      rw [obsConfigWeight_def]; exact norm_trace_mul_T_op_div_Z0_le hβ ha0 ha1 hh hfb hI A
    have h4 : ‖obsConfigWeight R h v β Λ J Y hJ B‖ ≤ ‖B‖ * p ^ #J := by
      rw [obsConfigWeight_def]; exact norm_trace_mul_T_op_div_Z0_le hβ ha0 ha1 hh hfb hJ B
    have hm1 : ‖configWeight R h v β Λ I hI * obsConfigWeight R h v β Λ J (X ∪ Y) hJ AB‖ ≤
        ‖A‖ * ‖B‖ * p ^ (#I + #J) := by
      rw [norm_mul, pow_add]
      exact (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hp0 _)).trans_eq (by ring)
    have hm2 : ‖obsConfigWeight R h v β Λ I X hI A * obsConfigWeight R h v β Λ J Y hJ B‖ ≤
        ‖A‖ * ‖B‖ * p ^ (#I + #J) := by
      rw [norm_mul, pow_add]
      exact (mul_le_mul h3 h4 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (norm_sub_le _ _).trans ((add_le_add hm1 hm2).trans_eq (by ring))
  · dsimp only [covTerm]
    split_ifs
    rw [norm_zero]; positivity

end GibbsCovariance

/-! ### 2. Supercluster Decomposition of the Gibbs Covariance -/

section SuperclusterExpansion

variable {D q : ℕ}

private lemma gibbsCov_eq_sum_slices [NeZero q] (R : ℕ)
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (v x).IsHermitian)
    (Λ : Finset (Lattice D)) (hH : (H R h v Λ).IsHermitian) (β : ℝ)
    {X Y : Finset (Lattice D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (hXne : X.Nonempty) (hXconn : IsRConnected R X) (hYconn : IsRConnected R Y)
    (A : LocalAlg X q) (B : LocalAlg Y q) :
    let 𝒮 : Finset (Finset (Lattice D)) :=
      by classical exact Λ.powerset.filter fun S₀ ↦ IsRConnected R S₀ ∧ X ⊆ S₀ ∧ Y ⊆ S₀
    let ℐ : Finset (Lattice D) → Finset (Finset (Lattice D) × Finset (Lattice D)) :=
      fun S₀ ↦ ((regionInterior R Λ).powerset ×ˢ (regionInterior R Λ).powerset).filter
        fun ij ↦ ij.1 ∪ ij.2 ∪ (X ∪ Y) = S₀
    gibbsCov R h v Λ hH β hX hY A B =
      ∑ S₀ ∈ 𝒮,
        ((Z0 h Λ β / Z R h v Λ β) *
            (Z R h v (Λ \ regionClosure R Λ S₀) β / Z0 h (Λ \ regionClosure R Λ S₀) β)) ^ 2 *
          ∑ ij ∈ ℐ S₀, covTerm R h v β Λ X Y A B ij := by
  classical
  intro 𝒮 ℐ
  obtain ⟨x₀, hx₀⟩ := hXne
  set AB : LocalAlg (X ∪ Y) q :=
    TauCeti.QuantumSpin.inclusion Finset.subset_union_left A *
      TauCeti.QuantumSpin.inclusion Finset.subset_union_right B
  have hXY : X ∪ Y ⊆ Λ := Finset.union_subset hX hY
  have hAB_inc : TauCeti.QuantumSpin.inclusion hXY AB =
      TauCeti.QuantumSpin.inclusion hX A * TauCeti.QuantumSpin.inclusion hY B := by
    simp only [AB, map_mul, TauCeti.QuantumSpin.inclusion_inclusion]
  have hZ : Z R h v Λ β ≠ 0 := Z_ne_zero hh hv Λ β
  have hZ0 : Z0 h Λ β ≠ 0 := Z0_ne_zero hh Λ β
  have hcov_ratio : gibbsCov R h v Λ hH β hX hY A B = (Z0 h Λ β / Z R h v Λ β) ^ 2 *
      ((Z R h v Λ β / Z0 h Λ β) *
          ((TauCeti.QuantumSpin.inclusion hXY AB *
              NormedSpace.exp (-(β • H R h v Λ))).trace / Z0 h Λ β) -
        ((TauCeti.QuantumSpin.inclusion hX A *
            NormedSpace.exp (-(β • H R h v Λ))).trace / Z0 h Λ β) *
          ((TauCeti.QuantumSpin.inclusion hY B *
              NormedSpace.exp (-(β • H R h v Λ))).trace / Z0 h Λ β)) := by
    rw [gibbsCov_def, gibbsExp_eq_trace_mul_div, gibbsExp_eq_trace_mul_div,
      gibbsExp_eq_trace_mul_div, hAB_inc]
    field_simp [hZ, hZ0]
  set P := (regionInterior R Λ).powerset.attach ×ˢ (regionInterior R Λ).powerset.attach
  set f₁ : {I // I ∈ (regionInterior R Λ).powerset} ×
      {J // J ∈ (regionInterior R Λ).powerset} → ℂ := fun p ↦
    configWeight R h v β Λ p.1.1 (Finset.mem_powerset.mp p.1.2) *
      obsConfigWeight R h v β Λ p.2.1 (X ∪ Y) (Finset.mem_powerset.mp p.2.2) AB
  set f₂ : {I // I ∈ (regionInterior R Λ).powerset} ×
      {J // J ∈ (regionInterior R Λ).powerset} → ℂ := fun p ↦
    obsConfigWeight R h v β Λ p.1.1 X (Finset.mem_powerset.mp p.1.2) A *
      obsConfigWeight R h v β Λ p.2.1 Y (Finset.mem_powerset.mp p.2.2) B
  have hprod1 : (Z R h v Λ β / Z0 h Λ β) *
      ((TauCeti.QuantumSpin.inclusion hXY AB *
          NormedSpace.exp (-(β • H R h v Λ))).trace / Z0 h Λ β) = ∑ p ∈ P, f₁ p := by
    rw [← sum_configWeight_eq_Z_div_Z0 R h hh v β Λ,
      ← sum_obsConfigWeight_eq_trace_div_Z0 R h hh v β Λ (X ∪ Y) hXY AB,
      Finset.sum_mul_sum, ← Finset.sum_product']
  have hprod2 : ((TauCeti.QuantumSpin.inclusion hX A *
        NormedSpace.exp (-(β • H R h v Λ))).trace / Z0 h Λ β) *
      ((TauCeti.QuantumSpin.inclusion hY B *
          NormedSpace.exp (-(β • H R h v Λ))).trace / Z0 h Λ β) = ∑ p ∈ P, f₂ p := by
    rw [← sum_obsConfigWeight_eq_trace_div_Z0 R h hh v β Λ X hX A,
      ← sum_obsConfigWeight_eq_trace_div_Z0 R h hh v β Λ Y hY B,
      Finset.sum_mul_sum, ← Finset.sum_product']
  set pred : {I // I ∈ (regionInterior R Λ).powerset} ×
      {J // J ∈ (regionInterior R Λ).powerset} → Prop :=
    fun p ↦ InSameSupercluster R (p.1.1 ∪ p.2.1 ∪ X ∪ Y) X Y
  have hcancel : (∑ p ∈ P, f₁ p) - (∑ p ∈ P, f₂ p) = ∑ p ∈ P.filter pred, (f₁ p - f₂ p) := by
    rw [← Finset.sum_filter_add_sum_filter_not P pred f₁,
      ← Finset.sum_filter_add_sum_filter_not P pred f₂,
      thm_supercluster_swap_cancel R h v β Λ X Y hXconn hYconn A B,
      add_sub_add_right_eq_sub, Finset.sum_sub_distrib]
  set Q : Finset (Finset (Lattice D) × Finset (Lattice D)) :=
    ((regionInterior R Λ).powerset ×ˢ (regionInterior R Λ).powerset).filter
      fun q ↦ InSameSupercluster R (q.1 ∪ q.2 ∪ (X ∪ Y)) X Y
  have hP_eq_Q : ∑ p ∈ P.filter pred, (f₁ p - f₂ p) = ∑ q ∈ Q, covTerm R h v β Λ X Y A B q := by
    refine Finset.sum_bij' (fun p _ ↦ (p.1.1, p.2.1))
      (fun q hq ↦ (⟨q.1, (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1⟩,
        ⟨q.2, (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2⟩)) ?_ ?_
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun p _ ↦
        (covTerm_of_subset R h v β Λ X Y A B
          (Finset.mem_powerset.mp p.1.2) (Finset.mem_powerset.mp p.2.2)).symm
    · intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩, ?_⟩
      simpa only [pred, Finset.union_assoc] using (Finset.mem_filter.mp hp).2
    · intro q hq
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, ?_⟩
      simpa only [pred, Finset.union_assoc] using (Finset.mem_filter.mp hq).2
  have hmapsS : ∀ q ∈ Q, rConnComponent R (q.1 ∪ q.2 ∪ (X ∪ Y)) x₀ ∈ 𝒮 := by
    intro q hq
    obtain ⟨hqprod, hsame⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqprod
    obtain ⟨C, hCmem, hXC, hYC⟩ := (inSameSupercluster_def _ _ _ _).mp hsame
    obtain ⟨z, _, rfl⟩ := mem_superclusters_iff.mp hCmem
    have hCeq : rConnComponent R (q.1 ∪ q.2 ∪ (X ∪ Y)) x₀ =
        rConnComponent R (q.1 ∪ q.2 ∪ (X ∪ Y)) z := rConnComponent_eq_of_mem (hXC hx₀)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((rConnComponent_subset R _ x₀).trans
      (Finset.union_subset (Finset.union_subset
        ((Finset.mem_powerset.mp hq1).trans (regionInterior_subset R Λ))
        ((Finset.mem_powerset.mp hq2).trans (regionInterior_subset R Λ))) hXY)),
      isRConnected_rConnComponent R _ x₀, hCeq.symm ▸ hXC, hCeq.symm ▸ hYC⟩
  have hQ_group : ∑ q ∈ Q, covTerm R h v β Λ X Y A B q =
      ∑ S₀ ∈ 𝒮, ∑ ij ∈ ℐ S₀,
        ∑ q ∈ superclusterSlice R Λ (X ∪ Y) ij.1 ij.2, covTerm R h v β Λ X Y A B q := by
    rw [← Finset.sum_fiberwise_of_maps_to hmapsS]
    refine Finset.sum_congr rfl fun S₀ hS₀ ↦ ?_
    obtain ⟨_, _, hXS₀, hYS₀⟩ := Finset.mem_filter.mp hS₀
    have hmapsIJ : ∀ q ∈ Q.filter (fun q ↦ rConnComponent R (q.1 ∪ q.2 ∪ (X ∪ Y)) x₀ = S₀),
        (q.1 ∩ S₀, q.2 ∩ S₀) ∈ ℐ S₀ := by
      intro q hq
      obtain ⟨hqQ, hcomp⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hqQ).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp hq1)),
         Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (Finset.mem_powerset.mp hq2))⟩,
        ?_⟩
      have hS₀sub : S₀ ⊆ q.1 ∪ q.2 ∪ (X ∪ Y) := hcomp ▸ rConnComponent_subset R _ x₀
      ext z; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hz ↦ by
          rcases hz with (⟨_, hzS⟩ | ⟨_, hzS⟩) | (hzX | hzY)
          exacts [hzS, hzS, hXS₀ hzX, hYS₀ hzY],
        fun hzS ↦ by
          rcases Finset.mem_union.mp (hS₀sub hzS) with h12 | hXYz
          · rcases Finset.mem_union.mp h12 with hz1 | hz2
            · exact Or.inl (Or.inl ⟨hz1, hzS⟩)
            · exact Or.inl (Or.inr ⟨hz2, hzS⟩)
          · exact Or.inr (Finset.mem_union.mp hXYz)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmapsIJ]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rcases ij with ⟨I₀, J₀⟩
    have hcov : I₀ ∪ J₀ ∪ (X ∪ Y) = S₀ := (Finset.mem_filter.mp hij).2
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q; rw [superclusterSlice_def, hcov]; simp only [Finset.mem_filter, Q, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hqprod, _⟩, hcomp⟩, hIint, hJint⟩
      exact ⟨hqprod, mem_superclusters_iff.mpr
        ⟨x₀, Finset.mem_union_right _ (Finset.mem_union_left _ hx₀), hcomp⟩, hIint, hJint⟩
    · rintro ⟨hqprod, hS₀mem, hIint, hJint⟩
      obtain ⟨z, _, hzEq⟩ := mem_superclusters_iff.mp hS₀mem
      have hcomp : rConnComponent R (q.1 ∪ q.2 ∪ (X ∪ Y)) x₀ = S₀ := by
        rw [← hzEq]; exact rConnComponent_eq_of_mem (hzEq.symm ▸ hXS₀ hx₀)
      exact ⟨⟨⟨hqprod, (inSameSupercluster_def _ _ _ _).mpr ⟨S₀, hS₀mem, hXS₀, hYS₀⟩⟩, hcomp⟩,
        hIint, hJint⟩
  rw [hcov_ratio, hprod1, hprod2, hcancel, hP_eq_Q, hQ_group, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S₀ hS₀ ↦ ?_
  obtain ⟨_, hS₀conn, hXS₀, _⟩ := Finset.mem_filter.mp hS₀
  have hS₀ne : S₀.Nonempty := ⟨x₀, hXS₀ hx₀⟩
  have hslice_eq : ∀ ij ∈ ℐ S₀,
      ∑ q ∈ superclusterSlice R Λ (X ∪ Y) ij.1 ij.2, covTerm R h v β Λ X Y A B q =
        (Z R h v (Λ \ regionClosure R Λ S₀) β / Z0 h (Λ \ regionClosure R Λ S₀) β) ^ 2 *
          covTerm R h v β Λ X Y A B ij := by
    rintro ⟨I₀, J₀⟩ hij
    obtain ⟨hprod, hcov⟩ := Finset.mem_filter.mp hij
    have hI₀ : I₀ ⊆ regionInterior R Λ := Finset.mem_powerset.mp (Finset.mem_product.mp hprod).1
    have hJ₀ : J₀ ⊆ regionInterior R Λ := Finset.mem_powerset.mp (Finset.mem_product.mp hprod).2
    rw [← Finset.sum_attach (superclusterSlice R Λ (X ∪ Y) I₀ J₀)]
    have hbody : ∀ p : {p // p ∈ superclusterSlice R Λ (X ∪ Y) I₀ J₀},
        covTerm R h v β Λ X Y A B p.1 =
          configWeight R h v β Λ p.1.1 (mem_superclusterSlice_fst_subset p.2) *
            obsConfigWeight R h v β Λ p.1.2 (X ∪ Y) (mem_superclusterSlice_snd_subset p.2) AB -
          obsConfigWeight R h v β Λ p.1.1 X (mem_superclusterSlice_fst_subset p.2) A *
            obsConfigWeight R h v β Λ p.1.2 Y (mem_superclusterSlice_snd_subset p.2) B := fun p ↦
      covTerm_of_subset R h v β Λ X Y A B
        (mem_superclusterSlice_fst_subset p.2) (mem_superclusterSlice_snd_subset p.2)
    rw [Finset.sum_congr rfl fun p _ ↦ hbody p, Finset.sum_sub_distrib,
      lem_superclust_first R h hh v β Λ X Y I₀ J₀ hI₀ hJ₀
        (hcov.symm ▸ hS₀ne) (hcov.symm ▸ hS₀conn) A B,
      lem_superclust_second R h hh v β Λ X Y I₀ J₀ hI₀ hJ₀
        (hcov.symm ▸ hS₀ne) (hcov.symm ▸ hS₀conn) A B,
      covTerm_of_subset R h v β Λ X Y A B hI₀ hJ₀, hcov]
    ring
  rw [Finset.sum_congr rfl hslice_eq, ← Finset.mul_sum, ← mul_assoc, ← mul_pow]

end SuperclusterExpansion

/-! ### 3. Decay of Correlations for Non-Positive Interactions (`sec:pfmain`) -/

section NonPosDecay

variable {D q : ℕ}

private lemma ceil_div_le_of_le_mul {d m n : ℕ} (hm : 0 < m) (hd : d ≤ m * n) :
    (d + m - 1) / m ≤ n := by
  have hlt : d + m - 1 < (n + 1) * m := by
    have : (n + 1) * m = m * n + m := by ring
    omega
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr hlt)

private lemma pow_ceil_div_le_exp {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (d : ℕ) {m : ℕ} (hm : 0 < m) :
    θ ^ ((d + m - 1) / m) ≤ Real.exp (-(d : ℝ) / ((m : ℝ) / (-Real.log θ))) := by
  set k₀ := (d + m - 1) / m
  have hlog_neg : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hle_mul : d ≤ m * k₀ := by
    dsimp only [k₀]
    have hdm := Nat.div_add_mod (d + m - 1) m
    have hmod := Nat.mod_lt (d + m - 1) hm
    omega
  have hdk : (d : ℝ) / (m : ℝ) ≤ (k₀ : ℝ) :=
    (div_le_iff₀ hm_pos).mpr (by exact_mod_cast hle_mul.trans_eq (mul_comm _ _))
  have hexp_eq : θ ^ k₀ = Real.exp ((k₀ : ℝ) * Real.log θ) := by
    rw [Real.exp_nat_mul, Real.exp_log hθ0]
  have hrhs_eq : -(d : ℝ) / ((m : ℝ) / (-Real.log θ)) = ((d : ℝ) / (m : ℝ)) * Real.log θ := by
    field_simp [hm_pos.ne', hlog_neg.ne]
  rw [hexp_eq, hrhs_eq]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hdk hlog_neg.le)

/-- Uniform-in-temperature decay of correlations for non-positive interactions `v_x ≤ 0`
(`sec:pfmain`, `eq:almostdone`). -/
theorem thm_DoC_of_nonpos {D q R : ℕ} [NeZero q] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hrC : 2 * (2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) *
        (1 + 2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)) * rConnCountConst D R < 1)
    (Λ : Finset (Lattice D))
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (hh : ∀ z, IsGappedOnSite (h z))
    (hv : ∀ x, (-(v x)).PosSemidef)
    (hfb : IsRelFormBounded R h v a)
    (hH : (H R h v Λ).IsHermitian)
    {β : ℝ} (hβ : 0 ≤ β)
    {X Y : Finset (Lattice D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (hXconn : IsRConnected R X) (hYconn : IsRConnected R Y)
    (A : LocalAlg X q) (B : LocalAlg Y q) :
    let p : ℝ := 2 * a * (q : ℝ) ^ ((2 * R + 1) ^ D)
    let θ : ℝ := 2 * p * (1 + p) * rConnCountConst D R
    ‖gibbsCov R h v Λ hH β hX hY A B‖ ≤
      (2 / (1 - θ)) * ‖A‖ * ‖B‖ *
        Real.exp (Real.log ((1 + p) / (2 * p)) * ((#X + #Y : ℕ) : ℝ)) *
        Real.exp (-(setDist (X : Set (Lattice D)) (Y : Set (Lattice D)) : ℝ) /
          ((2 * (max R 1 : ℝ)) / (-Real.log θ))) := by
  classical
  intro p θ
  have hh_h : ∀ z, (h z).IsHermitian := fun z ↦ (hh z).isHermitian
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hp_pos : 0 < p := by positivity
  have hC_ge1 : 1 ≤ rConnCountConst D R := one_le_rConnCountConst D R
  have hθ_pos : 0 < θ := mul_pos (mul_pos (by positivity) (by positivity)) (rConnCountConst_pos D R)
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hrC
  have h2p_lt1 : 2 * p < 1 := by
    have h1 : 1 ≤ (1 + p) * rConnCountConst D R := by nlinarith
    have hle : 2 * p ≤ θ :=
      ((mul_one (2 * p)).symm.trans_le (mul_le_mul_of_nonneg_left h1 (by positivity))).trans_eq
        (by dsimp only [θ]; ring)
    exact lt_of_le_of_lt hle hrC
  have hratio_gt1 : 1 < (1 + p) / (2 * p) := (one_lt_div (by positivity)).mpr (by linarith)
  by_cases hXne : X.Nonempty
  · by_cases hYne : Y.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hXne
      set 𝒮 : Finset (Finset (Lattice D)) :=
        Λ.powerset.filter fun S₀ ↦ IsRConnected R S₀ ∧ X ⊆ S₀ ∧ Y ⊆ S₀
      set ℐ : Finset (Lattice D) → Finset (Finset (Lattice D) × Finset (Lattice D)) :=
        fun S₀ ↦ ((regionInterior R Λ).powerset ×ˢ (regionInterior R Λ).powerset).filter
          fun ij ↦ ij.1 ∪ ij.2 ∪ (X ∪ Y) = S₀
      have hexpand := gibbsCov_eq_sum_slices R h v hh_h hfb.isHermitian Λ hH β hX hY
        ⟨x₀, hx₀⟩ hXconn hYconn A B
      have hterm_le : ∀ S₀ ∈ 𝒮,
          ‖((Z0 h Λ β / Z R h v Λ β) *
                (Z R h v (Λ \ regionClosure R Λ S₀) β /
                  Z0 h (Λ \ regionClosure R Λ S₀) β)) ^ 2 *
              ∑ ij ∈ ℐ S₀, covTerm R h v β Λ X Y A B ij‖ ≤
            2 * ‖A‖ * ‖B‖ * Real.exp (Real.log ((1 + p) / (2 * p)) * ((#X + #Y : ℕ) : ℝ)) *
              (2 * p * (1 + p)) ^ #S₀ := by
        intro S₀ hS₀
        obtain ⟨_, _, hXS₀, hYS₀⟩ := Finset.mem_filter.mp hS₀
        have hpart : ‖((Z0 h Λ β / Z R h v Λ β) * (Z R h v (Λ \ regionClosure R Λ S₀) β /
            Z0 h (Λ \ regionClosure R Λ S₀) β)) ^ 2‖ ≤ 1 := by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_ratiopartition_le hh_h hv Λ S₀ hβ)
        have hinner_sum : ∑ ij ∈ ℐ S₀, p ^ (#ij.1 + #ij.2) ≤
            Real.exp (Real.log ((1 + p) / (2 * p)) * ((#X + #Y : ℕ) : ℝ)) *
              (2 * p * (1 + p)) ^ #S₀ := by
          have hrew : ∑ ij ∈ ℐ S₀, p ^ (#ij.1 + #ij.2) =
              ∑ I₀ ∈ (regionInterior R Λ).powerset, ∑ J₀ ∈ (regionInterior R Λ).powerset,
                if I₀ ∪ J₀ ∪ (X ∪ Y) = S₀ then p ^ (#I₀ + #J₀) else 0 := by
            rw [Finset.sum_filter]
            exact Finset.sum_product' (s := (regionInterior R Λ).powerset)
              (t := (regionInterior R Λ).powerset)
              (f := fun I₀ J₀ ↦ if I₀ ∪ J₀ ∪ (X ∪ Y) = S₀ then p ^ (#I₀ + #J₀) else 0)
          have hexp_pow : ((1 + p) / (2 * p)) ^ (#X + #Y) =
              Real.exp (Real.log ((1 + p) / (2 * p)) * ((#X + #Y : ℕ) : ℝ)) := by
            rw [mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (by linarith)]
          rw [hrew]
          calc _ ≤ (1 + p) ^ (2 * #(X ∪ Y)) * (2 * p * (1 + p)) ^ #(S₀ \ (X ∪ Y)) :=
                inner_sum_interior_union_cover_le R Λ (Finset.union_subset hXS₀ hYS₀) hp_pos.le
            _ = ((1 + p) / (2 * p)) ^ #(X ∪ Y) * (2 * p * (1 + p)) ^ #S₀ :=
                inner_sum_union_cover_le_total (Finset.union_subset hXS₀ hYS₀) hp_pos
            _ ≤ ((1 + p) / (2 * p)) ^ (#X + #Y) * (2 * p * (1 + p)) ^ #S₀ :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ hratio_gt1.le (Finset.card_union_le X Y)) (by positivity)
            _ = _ := by rw [hexp_pow]
        rw [norm_mul]
        calc _ ≤ 1 * ‖∑ ij ∈ ℐ S₀, covTerm R h v β Λ X Y A B ij‖ :=
              mul_le_mul_of_nonneg_right hpart (norm_nonneg _)
          _ = ‖∑ ij ∈ ℐ S₀, covTerm R h v β Λ X Y A B ij‖ := one_mul _
          _ ≤ ∑ ij ∈ ℐ S₀, ‖covTerm R h v β Λ X Y A B ij‖ := norm_sum_le _ _
          _ ≤ ∑ ij ∈ ℐ S₀, (2 * ‖A‖ * ‖B‖) * p ^ (#ij.1 + #ij.2) :=
              Finset.sum_le_sum fun ij _ ↦ norm_covTerm_le hβ ha0.le ha1 hh hfb A B ij
          _ = (2 * ‖A‖ * ‖B‖) * ∑ ij ∈ ℐ S₀, p ^ (#ij.1 + #ij.2) := (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * ‖A‖ * ‖B‖) *
                (Real.exp (Real.log ((1 + p) / (2 * p)) * ((#X + #Y : ℕ) : ℝ)) *
                  (2 * p * (1 + p)) ^ #S₀) :=
              mul_le_mul_of_nonneg_left hinner_sum (by positivity)
          _ = _ := by ring
      set m : ℕ := 2 * max R 1
      have hm_pos : 0 < m := by omega
      set d : ℕ := setDist (X : Set (Lattice D)) (Y : Set (Lattice D))
      set k₀ : ℕ := (d + m - 1) / m
      have h𝒮_sub : 𝒮 ⊆ Λ.powerset.filter (fun S₀ ↦ x₀ ∈ S₀ ∧ IsRConnected R S₀ ∧ k₀ ≤ #S₀) := by
        intro S₀ hS₀
        obtain ⟨hS₀Λ, hS₀conn, hXS₀, hYS₀⟩ := Finset.mem_filter.mp hS₀
        refine Finset.mem_filter.mpr ⟨hS₀Λ, hXS₀ hx₀, hS₀conn, ceil_div_le_of_le_mul hm_pos ?_⟩
        calc d ≤ 2 * R * (#S₀ - 1) :=
              setDist_le_two_mul_R_mul_card_sub_one hS₀conn ⟨x₀, hx₀⟩ hYne hXS₀ hYS₀
          _ ≤ 2 * max R 1 * (#S₀ - 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (le_max_left R 1))
          _ ≤ m * #S₀ := Nat.mul_le_mul_left m (Nat.sub_le #S₀ 1)
      have hcluster : ∑ S₀ ∈ 𝒮, (2 * p * (1 + p)) ^ #S₀ ≤
          Real.exp (-(d : ℝ) / ((2 * (max R 1 : ℝ)) / (-Real.log θ))) / (1 - θ) := by
        have hcast_m : (m : ℝ) = 2 * (max R 1 : ℝ) := by dsimp only [m]; push_cast; rfl
        calc ∑ S₀ ∈ 𝒮, (2 * p * (1 + p)) ^ #S₀
            ≤ ∑ S₀ ∈ Λ.powerset.filter (fun S₀ ↦ x₀ ∈ S₀ ∧ IsRConnected R S₀ ∧ k₀ ≤ #S₀),
                (2 * p * (1 + p)) ^ #S₀ :=
              Finset.sum_le_sum_of_subset_of_nonneg h𝒮_sub fun _ _ _ ↦ by positivity
          _ ≤ θ ^ k₀ / (1 - θ) := sum_rConn_clusters_pow_le R x₀ Λ k₀ (by positivity) hrC
          _ ≤ Real.exp (-(d : ℝ) / ((2 * (max R 1 : ℝ)) / (-Real.log θ))) / (1 - θ) := by
              rw [← hcast_m]
              exact div_le_div_of_nonneg_right (pow_ceil_div_le_exp hθ_pos hrC d hm_pos) h1mθ_pos.le
      calc ‖gibbsCov R h v Λ hH β hX hY A B‖
          = ‖∑ S₀ ∈ 𝒮, _‖ := by rw [hexpand]
        _ ≤ ∑ S₀ ∈ 𝒮, _ := norm_sum_le _ _
        _ ≤ ∑ S₀ ∈ 𝒮, 2 * ‖A‖ * ‖B‖ *
              Real.exp (Real.log ((1 + p) / (2 * p)) * ((#X + #Y : ℕ) : ℝ)) *
              (2 * p * (1 + p)) ^ #S₀ := Finset.sum_le_sum hterm_le
        _ = 2 * ‖A‖ * ‖B‖ * Real.exp (Real.log ((1 + p) / (2 * p)) * ((#X + #Y : ℕ) : ℝ)) *
              ∑ S₀ ∈ 𝒮, (2 * p * (1 + p)) ^ #S₀ := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ‖A‖ * ‖B‖ * Real.exp (Real.log ((1 + p) / (2 * p)) * ((#X + #Y : ℕ) : ℝ)) *
              (Real.exp (-(d : ℝ) / ((2 * (max R 1 : ℝ)) / (-Real.log θ))) / (1 - θ)) :=
            mul_le_mul_of_nonneg_left hcluster (by positivity)
        _ = (2 / (1 - θ)) * ‖A‖ * ‖B‖ *
              Real.exp (Real.log ((1 + p) / (2 * p)) * ((#X + #Y : ℕ) : ℝ)) *
              Real.exp (-(d : ℝ) / ((2 * (max R 1 : ℝ)) / (-Real.log θ))) := by ring
    · obtain rfl : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hYne
      rw [gibbsCov_eq_zero_of_empty_right R h v Λ hh_h hfb.isHermitian hH β hX hY A B, norm_zero]
      positivity
  · obtain rfl : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXne
    rw [gibbsCov_eq_zero_of_empty_left R h v Λ hh_h hfb.isHermitian hH β hX hY A B, norm_zero]
    positivity

end NonPosDecay

/-! ### 4. Explicit Constants and Main Theorem (`thm:DoC`, `eq:thm-DoC`) -/

section MainTheorem

/-- Explicit relative form-bound threshold `a ∈ (0, 1)` for uniform-in-temperature decay of
correlations (`thm:DoC`), matching `a = 1 / (32 q^{(2R+1)^D} C_{D,R})`. -/
noncomputable def docA (D q R : ℕ) : ℝ :=
  1 / (32 * (q : ℝ) ^ ((2 * R + 1) ^ D) * rConnCountConst D R)

/-- Definitional expansion of `docA`. -/
theorem docA_def (D q R : ℕ) :
    docA D q R = 1 / (32 * (q : ℝ) ^ ((2 * R + 1) ^ D) * rConnCountConst D R) :=
  (rfl)

/-- The threshold `docA D q R` lies in the open interval `(0, 1)`. -/
theorem docA_mem_Ioo (D q R : ℕ) [NeZero q] : docA D q R ∈ Set.Ioo (0 : ℝ) 1 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqpow : (1 : ℝ) ≤ (q : ℝ) ^ ((2 * R + 1) ^ D) := one_le_pow₀ hq1
  have hC1 : 1 ≤ rConnCountConst D R := one_le_rConnCountConst D R
  have hden : 32 ≤ 32 * (q : ℝ) ^ ((2 * R + 1) ^ D) * rConnCountConst D R := by nlinarith
  rw [docA_def]
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Explicit prefactor constant `C₁ > 0` in `thm:DoC` (`eq:thm-DoC`). -/
noncomputable def docC1 (D R : ℕ) : ℝ :=
  2 / (1 - (1 + 1 / (8 * rConnCountConst D R)) / 4)

/-- Definitional expansion of `docC1`. -/
theorem docC1_def (D R : ℕ) :
    docC1 D R = 2 / (1 - (1 + 1 / (8 * rConnCountConst D R)) / 4) :=
  (rfl)

/-- Positivity of `docC1`. -/
theorem docC1_pos (D R : ℕ) : 0 < docC1 D R := by
  have hC1 : 1 ≤ rConnCountConst D R := one_le_rConnCountConst D R
  have hinv : 1 / (8 * rConnCountConst D R) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [docC1_def]; exact div_pos (by norm_num) (by linarith)

/-- Explicit support-size exponent `C₂ > 0` in `thm:DoC` (`eq:thm-DoC`). -/
noncomputable def docC2 (D R : ℕ) : ℝ :=
  Real.log (4 * rConnCountConst D R + 1 / 2)

/-- Definitional expansion of `docC2`. -/
theorem docC2_def (D R : ℕ) :
    docC2 D R = Real.log (4 * rConnCountConst D R + 1 / 2) :=
  (rfl)

/-- Positivity of `docC2`. -/
theorem docC2_pos (D R : ℕ) : 0 < docC2 D R := by
  have hC1 : 1 ≤ rConnCountConst D R := one_le_rConnCountConst D R
  rw [docC2_def]; exact Real.log_pos (by linarith)

/-- Explicit correlation length `ξ > 0` in `thm:DoC` (`eq:thm-DoC`). -/
noncomputable def docXi (D R : ℕ) : ℝ :=
  (2 * (max R 1 : ℝ)) / (-Real.log ((1 + 1 / (8 * rConnCountConst D R)) / 4))

/-- Definitional expansion of `docXi`. -/
theorem docXi_def (D R : ℕ) :
    docXi D R = (2 * (max R 1 : ℝ)) / (-Real.log ((1 + 1 / (8 * rConnCountConst D R)) / 4)) :=
  (rfl)

/-- Positivity of `docXi`. -/
theorem docXi_pos (D R : ℕ) : 0 < docXi D R := by
  have hC1 : 1 ≤ rConnCountConst D R := one_le_rConnCountConst D R
  have hinv_pos : 0 < 1 / (8 * rConnCountConst D R) := by positivity
  have hinv_le : 1 / (8 * rConnCountConst D R) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlog : 0 < -Real.log ((1 + 1 / (8 * rConnCountConst D R)) / 4) :=
    neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hmax : (0 : ℝ) < 2 * (max R 1 : ℝ) := by
    have : (1 : ℝ) ≤ (max R 1 : ℝ) := by exact_mod_cast le_max_right R 1
    linarith
  rw [docXi_def]; exact div_pos hmax hlog

/-- Explicit-constant form of **Theorem `thm:DoC`** (`arXiv:2508.15907v2`, `eq:thm-DoC`):
uniform-in-temperature exponential decay of correlations with explicit constants `docA`, `docC1`,
`docC2`, and `docXi`. -/
theorem thm_DoC_explicit (D q R : ℕ) [NeZero q]
    (Λ : Finset (Lattice D))
    (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    (hh : ∀ x, IsGappedOnSite (h x))
    (hfb : IsRelFormBounded R h v (docA D q R))
    (β : ℝ) (hβ : 0 ≤ β)
    (X Y : Finset (Lattice D)) (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (hXconn : IsRConnected R X) (hYconn : IsRConnected R Y)
    (A : LocalAlg X q) (B : LocalAlg Y q) :
    ‖gibbsExp R h v Λ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ) β
        (TauCeti.QuantumSpin.inclusion hX A * TauCeti.QuantumSpin.inclusion hY B) -
      gibbsExp R h v Λ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ) β
        (TauCeti.QuantumSpin.inclusion hX A) *
      gibbsExp R h v Λ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ) β
        (TauCeti.QuantumSpin.inclusion hY B)‖ ≤
      docC1 D R * ‖A‖ * ‖B‖ * Real.exp (docC2 D R * ((#X + #Y : ℕ) : ℝ)) *
        Real.exp (-(setDist (X : Set (Lattice D)) (Y : Set (Lattice D)) : ℝ) / docXi D R) := by
  have ha0 : 0 < docA D q R := (docA_mem_Ioo D q R).1
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hQ_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ ((2 * R + 1) ^ D) := one_le_pow₀ hq1
  have hQ_ne : (q : ℝ) ^ ((2 * R + 1) ^ D) ≠ 0 := by linarith
  have hC_ge1 : 1 ≤ rConnCountConst D R := one_le_rConnCountConst D R
  have hC_ne : rConnCountConst D R ≠ 0 := by linarith
  have h2a_pos : 0 < 2 * docA D q R := by positivity
  have h2a_lt1 : 2 * docA D q R < 1 := by
    rw [docA_def]
    have hden : 32 ≤ 32 * (q : ℝ) ^ ((2 * R + 1) ^ D) * rConnCountConst D R := by nlinarith
    have : 2 * (1 / (32 * (q : ℝ) ^ ((2 * R + 1) ^ D) * rConnCountConst D R)) =
        2 / (32 * (q : ℝ) ^ ((2 * R + 1) ^ D) * rConnCountConst D R) := by ring
    rw [this, div_lt_one (by linarith)]; linarith
  have hp_eq :
      2 * (2 * docA D q R) * (q : ℝ) ^ ((2 * R + 1) ^ D) = 1 / (8 * rConnCountConst D R) := by
    rw [docA_def]; field_simp [hQ_ne, hC_ne]; ring
  have hθ_eq :
      2 * (2 * (2 * docA D q R) * (q : ℝ) ^ ((2 * R + 1) ^ D)) *
          (1 + 2 * (2 * docA D q R) * (q : ℝ) ^ ((2 * R + 1) ^ D)) * rConnCountConst D R =
        (1 + 1 / (8 * rConnCountConst D R)) / 4 := by
    rw [hp_eq]; field_simp [hC_ne]; ring
  have hhrC :
      2 * (2 * (2 * docA D q R) * (q : ℝ) ^ ((2 * R + 1) ^ D)) *
          (1 + 2 * (2 * docA D q R) * (q : ℝ) ^ ((2 * R + 1) ^ D)) * rConnCountConst D R < 1 := by
    rw [hθ_eq]
    have hinv : 1 / (8 * rConnCountConst D R) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hratio_eq :
      (1 + 2 * (2 * docA D q R) * (q : ℝ) ^ ((2 * R + 1) ^ D)) /
          (2 * (2 * (2 * docA D q R) * (q : ℝ) ^ ((2 * R + 1) ^ D))) =
        4 * rConnCountConst D R + 1 / 2 := by
    rw [hp_eq]; field_simp [hC_ne]; ring
  have hh' := isGappedOnSite_shiftedH (R := R) (Λ := Λ) hh ha0.le
  have hv' := neg_shiftedV_posSemidef (R := R) hh hfb
  have hfb' := isRelFormBounded_shiftedV (R := R) (Λ := Λ) hh hfb ha0.le
  have hH := isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ
  have hH' := isHermitian_H (fun z ↦ (hh' z).isHermitian) hfb'.isHermitian Λ
  have hbound := thm_DoC_of_nonpos h2a_pos h2a_lt1 hhrC Λ
    (shiftedH R Λ h (docA D q R)) (shiftedV R h v (docA D q R)) hh' hv' hfb' hH' hβ hX hY
    hXconn hYconn A B
  dsimp only at hbound
  rw [gibbsCov_shifted_eq R Λ h v (docA D q R) β hH hH' hX hY A B, gibbsCov_def,
    hθ_eq, hratio_eq, ← docC1_def, ← docC2_def, ← docXi_def] at hbound
  exact hbound

/-- **Theorem `thm:DoC`** (`arXiv:2508.15907v2`, `eq:thm-DoC`): uniform-in-temperature exponential
decay of correlations for finite-range, weakly interacting quantum spin Hamiltonians on `ℤ^D`. -/
theorem thm_DoC (D q R : ℕ) [NeZero q] :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ ξ > (0 : ℝ),
      ∀ (Λ : Finset (Lattice D))
        (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
        (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
        (hh : ∀ x, IsGappedOnSite (h x))
        (hfb : IsRelFormBounded R h v a)
        (β : ℝ), 0 ≤ β →
        ∀ (X Y : Finset (Lattice D)) (hX : X ⊆ Λ) (hY : Y ⊆ Λ),
          IsRConnected R X → IsRConnected R Y →
          ∀ (A : LocalAlg X q) (B : LocalAlg Y q),
            ‖gibbsExp R h v Λ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ) β
                (TauCeti.QuantumSpin.inclusion hX A * TauCeti.QuantumSpin.inclusion hY B) -
              gibbsExp R h v Λ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ) β
                (TauCeti.QuantumSpin.inclusion hX A) *
              gibbsExp R h v Λ (isHermitian_H (fun x ↦ (hh x).isHermitian) hfb.isHermitian Λ) β
                (TauCeti.QuantumSpin.inclusion hY B)‖ ≤
              C₁ * ‖A‖ * ‖B‖ * Real.exp (C₂ * ((#X + #Y : ℕ) : ℝ)) *
                Real.exp (-(setDist (X : Set (Lattice D)) (Y : Set (Lattice D)) : ℝ) / ξ) :=
  ⟨docA D q R, docA_mem_Ioo D q R, docC1 D R, docC1_pos D R,
    docC2 D R, docC2_pos D R, docXi D R, docXi_pos D R, thm_DoC_explicit D q R⟩

end MainTheorem

end Papers.arxiv_2508_15907

end
