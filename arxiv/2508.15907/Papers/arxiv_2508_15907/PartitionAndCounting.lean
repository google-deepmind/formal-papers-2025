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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2508_15907.ClusterOperators

import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.Combinatorics.SimpleGraph.ConnectedSubsets
import Mathlib.Algebra.Field.GeomSum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Partition Function Ratio Bounds, Connected Cluster Counting, and Combinatorial Sums

Partition function ratio bounds via Loewner monotonicity of the trace exponential
(`lem:ratiopartition` and its LPPL perturbation variant), exponential upper bounds on the number
of rooted $R$-connected subsets of $\mathbb{Z}^D$ (`lem:counting`), and the combinatorial
inner sum and geometric cluster series used in the proofs of decay of correlations, local
indistinguishability, and LPPL in `arXiv:2508.15907v2`.

## Main declarations

* Partition function ratios: `V_eq_inclusion_add_sdiff`, `posSemidef_inclusion_V_sub_V`,
  `Z_sdiff_mul_Z0_tilde_le_Z_tilde`, `Z_sdiff_mul_Z0_le_Z`, `lem_ratiopartition`,
  `norm_ratiopartition_le`, `lem_ratiopartition_perturbed`, `norm_ratiopartition_perturbed_le`.
* Connected cluster counting: `rConnCountConst`, `rConnCountConst_pos`, `one_le_rConnCountConst`,
  `subset_latticeBall_of_isRConnected`, `finite_rConn_subsets`, `ncard_rConn_subsets_le`,
  `card_rConn_subsets_le`, `lem_counting`.
* Combinatorial sums and geometric cluster series: `sum_pow_card_powerset`, `sum_union_eq_self`,
  `sum_union_cover_eq`, `inner_sum_union_cover_le`, `inner_sum_interior_union_cover_le`,
  `inner_sum_union_cover_le_total`, `sum_rConn_clusters_pow_le`.

## Source correspondence

Formalizes `arXiv:2508.15907v2`:
* Section 3.4 (`sec:partfun`, `lem:ratiopartition`) and Section 4.1 (`sec:proof-LPPL` partition
  function ratio bound);
* Section 3.5 (`sec:pfmain`, `lem:counting`, inner combinatorial sum, geometric cluster series),
  also used in Section 3.6 (`sec:proof-LI`) and Section 4.1 (`sec:proof-LPPL`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15907

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-! ### 1. Partition Function Ratio Bounds (`lem:ratiopartition` and LPPL Variant) -/

section PartitionRatio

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

private lemma isHermitian_of_neg_posSemidef {ι : Type*} {M : Matrix ι ι ℂ}
    (hM : (-M).PosSemidef) : M.IsHermitian := by
  simpa using hM.isHermitian.neg

private lemma norm_ratio_le_one_of_re {a b c d : ℂ}
    (ha : 0 < a.re ∧ a.im = 0) (hb : 0 < b.re ∧ b.im = 0)
    (hc : 0 < c.re ∧ c.im = 0) (hd : 0 < d.re ∧ d.im = 0)
    (hle : (a.re / b.re) * (c.re / d.re) ≤ 1) : ‖(a / b) * (c / d)‖ ≤ 1 := by
  have ha' : (a.re : ℂ) = a := Complex.ext rfl ha.2.symm
  have hb' : (b.re : ℂ) = b := Complex.ext rfl hb.2.symm
  have hc' : (c.re : ℂ) = c := Complex.ext rfl hc.2.symm
  have hd' : (d.re : ℂ) = d := Complex.ext rfl hd.2.symm
  have hcoe : (a / b) * (c / d) = (((a.re / b.re) * (c.re / d.re) : ℝ) : ℂ) := by
    rw [← ha', ← hb', ← hc', ← hd']; push_cast; rfl
  have hnn : 0 ≤ (a.re / b.re) * (c.re / d.re) :=
    mul_nonneg (div_nonneg ha.1.le hb.1.le) (div_nonneg hc.1.le hd.1.le)
  rwa [hcoe, Complex.norm_real, Real.norm_of_nonneg hnn]

private lemma Z0_tilde_eq_mul_sdiff (h : Lattice D → Matrix (Fin q) (Fin q) ℂ)
    {X Γ Λ : Finset (Lattice D)} (W : LocalAlg X q) (hΓ : Γ ⊆ Λ) (hXΓ : X ⊆ Γ) (β : ℝ) :
    Z0_tilde h W Λ (hXΓ.trans hΓ) β = Z0_tilde h W Γ hXΓ β * Z0 h (Λ \ Γ) β := by
  have hcast : ∀ (Ω : Finset (Lattice D)) (_ : Γ ∪ (Λ \ Γ) = Ω) (hX : X ⊆ Ω),
      Z0_tilde h W Ω hX β =
        Z0_tilde h W (Γ ∪ (Λ \ Γ)) (hXΓ.trans Finset.subset_union_left) β := by
    rintro _ rfl _; rfl
  rw [hcast Λ (Finset.union_sdiff_of_subset hΓ) (hXΓ.trans hΓ),
    Z0_tilde_union_of_disjoint h W hXΓ Finset.disjoint_sdiff β]

/-- Splitting `V R v Λ` into the included interaction on a subregion `Λ' ⊆ Λ` plus the remaining
interior interaction terms on `Λ° \ (Λ')°`. -/
theorem V_eq_inclusion_add_sdiff (R : ℕ)
    (v : (x : Lattice D) → LocalAlg (latticeBall R x) q)
    {Λ' Λ : Finset (Lattice D)} (hΛ' : Λ' ⊆ Λ) :
    V R v Λ =
      TauCeti.QuantumSpin.inclusion hΛ' (V R v Λ') +
        ∑ x ∈ (regionInterior R Λ \ regionInterior R Λ').attach,
          TauCeti.QuantumSpin.inclusion (mem_regionInterior.mp (Finset.mem_sdiff.mp x.2).1).2
            (v x.1) := by
  rw [V_def, V_def, map_sum]
  simp only [TauCeti.QuantumSpin.inclusion_inclusion]
  rw [← Finset.sum_filter_add_sum_filter_not (regionInterior R Λ).attach
    (fun x ↦ x.1 ∈ regionInterior R Λ')]
  congr 1
  · refine Finset.sum_bij' (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
      (fun x _ ↦ ⟨x.1, regionInterior_mono R hΛ' x.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, x.2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · refine Finset.sum_bij'
      (fun x hx ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩⟩)
      (fun x _ ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_sdiff.mp x.2).2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- For non-positive interactions `v x ≤ 0`, restricting `V` to a subregion `Λ' ⊆ Λ` increases
the interaction operator in the Loewner order: `ι(V_{Λ'}) - V_Λ ≥ 0`. -/
theorem posSemidef_inclusion_V_sub_V {R : ℕ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    (hv : ∀ x, (-(v x)).PosSemidef) {Λ' Λ : Finset (Lattice D)} (hΛ' : Λ' ⊆ Λ) :
    (TauCeti.QuantumSpin.inclusion hΛ' (V R v Λ') - V R v Λ).PosSemidef := by
  have hdiff :
      TauCeti.QuantumSpin.inclusion hΛ' (V R v Λ') - V R v Λ =
        ∑ x ∈ (regionInterior R Λ \ regionInterior R Λ').attach,
          TauCeti.QuantumSpin.inclusion (mem_regionInterior.mp (Finset.mem_sdiff.mp x.2).1).2
            (-(v x.1)) := by
    rw [V_eq_inclusion_add_sdiff R v hΛ', sub_add_eq_sub_sub, sub_self, zero_sub,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [map_neg]
  rw [hdiff]
  exact Matrix.posSemidef_sum _ fun x _ ↦ posSemidef_quantumSpinInclusion _ (hv x.1)

/-- Partition function monotonicity for a perturbed system with perturbation `W` supported inside
`Γ ⊆ Λ`: `Re(Z_{Λ \ Γ}) * Re(Z̃^0_Γ) ≤ Re(Z̃_Λ)`. -/
theorem Z_sdiff_mul_Z0_tilde_le_Z_tilde [NeZero q] {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {X Γ Λ : Finset (Lattice D)} {W : LocalAlg X q}
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (-(v x)).PosSemidef) (hW : W.IsHermitian)
    (hΓ : Γ ⊆ Λ) (hXΓ : X ⊆ Γ) {β : ℝ} (hβ : 0 ≤ β) :
    (Z R h v (Λ \ Γ) β).re * (Z0_tilde h W Γ hXΓ β).re ≤
      (Z_tilde R h v W Λ (hXΓ.trans hΓ) β).re := by
  have hv_herm : ∀ x, (v x).IsHermitian := fun x ↦ isHermitian_of_neg_posSemidef (hv x)
  set K₁ : LocalAlg Λ q :=
    H0 h Λ + TauCeti.QuantumSpin.inclusion (hXΓ.trans hΓ) W +
      TauCeti.QuantumSpin.inclusion Finset.sdiff_subset (V R v (Λ \ Γ))
  set K₂ : LocalAlg Λ q := H R h v Λ + TauCeti.QuantumSpin.inclusion (hXΓ.trans hΓ) W
  have hK₁_split :
      K₁ = TauCeti.QuantumSpin.inclusion Finset.sdiff_subset (H R h v (Λ \ Γ)) +
        TauCeti.QuantumSpin.inclusion hΓ (H0 h Γ + TauCeti.QuantumSpin.inclusion hXΓ W) := by
    simp only [K₁]
    rw [H0_eq_inclusion_add_sdiff h hΓ, H_def, map_add, map_add,
      TauCeti.QuantumSpin.inclusion_inclusion]
    abel
  have hK₁_herm : (-(β • K₁)).IsHermitian :=
    ((((isHermitian_H0 hh Λ).add (hW.isSelfAdjoint.map _).isHermitian).add
      ((isHermitian_V hv_herm (Λ \ Γ)).isSelfAdjoint.map _).isHermitian).smul
      (IsSelfAdjoint.all β)).neg
  have hle : -(β • K₁) ≤ -(β • K₂) := by
    rw [Matrix.le_iff]
    have hsub : -(β • K₂) - -(β • K₁) =
        (β : ℂ) • (TauCeti.QuantumSpin.inclusion Finset.sdiff_subset (V R v (Λ \ Γ)) -
          V R v Λ) := by
      have hKdiff : K₁ - K₂ =
          TauCeti.QuantumSpin.inclusion Finset.sdiff_subset (V R v (Λ \ Γ)) - V R v Λ := by
        simp only [K₁, K₂]; rw [H_def]; abel
      rw [Complex.coe_smul, ← hKdiff, smul_sub]; abel
    rw [hsub]
    exact (posSemidef_inclusion_V_sub_V hv Finset.sdiff_subset).smul
      (Complex.le_def.mpr ⟨by simpa using hβ, by simp⟩)
  have hmono := Matrix.re_trace_exp_le_of_le (𝕜 := ℂ) hK₁_herm hle
  have htrK₁ : (NormedSpace.exp (-(β • K₁))).trace =
      Z R h v (Λ \ Γ) β * Z0_tilde h W Γ hXΓ β := by
    rw [hK₁_split, smul_add, neg_add, ← inclusion_real_smul, ← inclusion_real_smul, ← map_neg,
      ← map_neg, matrix_exp_add_of_commute
        (TauCeti.QuantumSpin.commute_inclusion_inclusion Finset.sdiff_subset hΓ
          Finset.sdiff_disjoint _ _),
      TauCeti.QuantumSpin.exp_inclusion, TauCeti.QuantumSpin.exp_inclusion,
      trace_inclusion_mul_inclusion_of_disjoint Finset.sdiff_subset hΓ Finset.sdiff_disjoint
        (Finset.sdiff_union_of_subset hΓ),
      Z_def, Z0_tilde_def]
  have hreK₁ : (NormedSpace.exp (-(β • K₁))).trace.re =
      (Z R h v (Λ \ Γ) β).re * (Z0_tilde h W Γ hXΓ β).re := by
    rw [htrK₁, Complex.mul_re, (Z0_tilde_pos hh hW hXΓ β).2, mul_zero, sub_zero]
  rw [RCLike.re_to_complex, hreK₁] at hmono
  rwa [Z_tilde_def]

/-- Partition function monotonicity (`eq:lemma_Zratios_proof`):
`Re(Z_{Λ \ \overline{S}}) * Re(Z^0_{\overline{S}}) ≤ Re(Z_Λ)`. -/
theorem Z_sdiff_mul_Z0_le_Z [NeZero q] {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (-(v x)).PosSemidef)
    (Λ S : Finset (Lattice D)) {β : ℝ} (hβ : 0 ≤ β) :
    (Z R h v (Λ \ regionClosure R Λ S) β).re * (Z0 h (regionClosure R Λ S) β).re ≤
      (Z R h v Λ β).re := by
  have h0 := Z_sdiff_mul_Z0_tilde_le_Z_tilde (W := (0 : LocalAlg ∅ q)) hh hv
    Matrix.isHermitian_zero (regionClosure_subset_left R Λ S) (Finset.empty_subset _) hβ
  have hZ0 : Z0_tilde h (0 : LocalAlg ∅ q) (regionClosure R Λ S) (Finset.empty_subset _) β =
      Z0 h (regionClosure R Λ S) β := by rw [Z0_tilde_def, Z0_def, map_zero, add_zero]
  have hZ : Z_tilde R h v (0 : LocalAlg ∅ q) Λ
      ((Finset.empty_subset _).trans (regionClosure_subset_left R Λ S)) β = Z R h v Λ β := by
    rw [Z_tilde_def, Z_def, map_zero, add_zero]
  rwa [hZ0, hZ] at h0

private lemma mul_div_mul_div_cancel {a b c d : ℝ} (hc : c ≠ 0) :
    (c * a / b) * (d / c) = (d * a) / b := by
  field_simp [hc]

/-- **Lemma `lem:ratiopartition`** (`arXiv:2508.15907v2`, Section 3.4): for non-positive
interactions `v_x ≤ 0` and inverse temperature `β ≥ 0`, the ratio of partition functions equals
`Z_{Λ \ \overline{S}} Z^0_{\overline{S}} / Z_Λ` and is bounded above by `1`. -/
theorem lem_ratiopartition [NeZero q] {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (-(v x)).PosSemidef)
    (Λ S : Finset (Lattice D)) {β : ℝ} (hβ : 0 ≤ β) :
    ((Z0 h Λ β).re / (Z R h v Λ β).re) *
        ((Z R h v (Λ \ regionClosure R Λ S) β).re / (Z0 h (Λ \ regionClosure R Λ S) β).re) =
      ((Z R h v (Λ \ regionClosure R Λ S) β).re * (Z0 h (regionClosure R Λ S) β).re) /
        (Z R h v Λ β).re ∧
    ((Z0 h Λ β).re / (Z R h v Λ β).re) *
        ((Z R h v (Λ \ regionClosure R Λ S) β).re / (Z0 h (Λ \ regionClosure R Λ S) β).re) ≤ 1 := by
  have hfac : Z0 h Λ β = Z0 h (Λ \ regionClosure R Λ S) β * Z0 h (regionClosure R Λ S) β := by
    rw [← Z0_union_of_disjoint h Finset.sdiff_disjoint β,
      Finset.sdiff_union_of_subset (regionClosure_subset_left R Λ S)]
  have hfac_re : (Z0 h Λ β).re =
      (Z0 h (Λ \ regionClosure R Λ S) β).re * (Z0 h (regionClosure R Λ S) β).re := by
    rw [hfac, Complex.mul_re, (Z0_pos hh (regionClosure R Λ S) β).2, mul_zero, sub_zero]
  have hne := (Z0_pos hh (Λ \ regionClosure R Λ S) β).1.ne'
  rw [hfac_re, mul_div_mul_div_cancel hne]
  exact ⟨rfl, (div_le_one (Z_pos hh (fun x ↦ isHermitian_of_neg_posSemidef (hv x)) Λ β).1).mpr
    (Z_sdiff_mul_Z0_le_Z hh hv Λ S hβ)⟩

/-- Complex norm form of `lem:ratiopartition`. -/
theorem norm_ratiopartition_le [NeZero q] {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (-(v x)).PosSemidef)
    (Λ S : Finset (Lattice D)) {β : ℝ} (hβ : 0 ≤ β) :
    ‖(Z0 h Λ β / Z R h v Λ β) *
        (Z R h v (Λ \ regionClosure R Λ S) β / Z0 h (Λ \ regionClosure R Λ S) β)‖ ≤ 1 :=
  have hv_h := fun x ↦ isHermitian_of_neg_posSemidef (hv x)
  norm_ratio_le_one_of_re (Z0_pos hh Λ β) (Z_pos hh hv_h Λ β)
    (Z_pos hh hv_h (Λ \ regionClosure R Λ S) β) (Z0_pos hh (Λ \ regionClosure R Λ S) β)
    (lem_ratiopartition hh hv Λ S hβ).2

/-- LPPL variant of `lem:ratiopartition` (`arXiv:2508.15907v2`, Section 4.1): when the
perturbation `W` is supported inside `X ⊆ \overline{S}`, the perturbed partition function ratio
is bounded above by `1`. -/
theorem lem_ratiopartition_perturbed [NeZero q] {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {X Λ S : Finset (Lattice D)} {W : LocalAlg X q}
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (-(v x)).PosSemidef) (hW : W.IsHermitian)
    (hXS : X ⊆ regionClosure R Λ S) {β : ℝ} (hβ : 0 ≤ β) :
    ((Z0_tilde h W Λ (hXS.trans (regionClosure_subset_left R Λ S)) β).re /
        (Z_tilde R h v W Λ (hXS.trans (regionClosure_subset_left R Λ S)) β).re) *
      ((Z R h v (Λ \ regionClosure R Λ S) β).re / (Z0 h (Λ \ regionClosure R Λ S) β).re) ≤ 1 := by
  have hfac_re :
      (Z0_tilde h W Λ (hXS.trans (regionClosure_subset_left R Λ S)) β).re =
        (Z0 h (Λ \ regionClosure R Λ S) β).re * (Z0_tilde h W (regionClosure R Λ S) hXS β).re := by
    rw [Z0_tilde_eq_mul_sdiff h W (regionClosure_subset_left R Λ S) hXS β,
      Complex.mul_re, (Z0_tilde_pos hh hW hXS β).2, zero_mul, sub_zero, mul_comm]
  rw [hfac_re, mul_div_mul_div_cancel (Z0_pos hh (Λ \ regionClosure R Λ S) β).1.ne',
    div_le_one (Z_tilde_pos hh (fun x ↦ isHermitian_of_neg_posSemidef (hv x)) hW
      (hXS.trans (regionClosure_subset_left R Λ S)) β).1]
  exact Z_sdiff_mul_Z0_tilde_le_Z_tilde hh hv hW (regionClosure_subset_left R Λ S) hXS hβ

/-- Complex norm form of the LPPL perturbed partition function ratio bound. -/
theorem norm_ratiopartition_perturbed_le [NeZero q] {R : ℕ}
    {h : Lattice D → Matrix (Fin q) (Fin q) ℂ}
    {v : (x : Lattice D) → LocalAlg (latticeBall R x) q}
    {X Λ S : Finset (Lattice D)} {W : LocalAlg X q}
    (hh : ∀ x, (h x).IsHermitian) (hv : ∀ x, (-(v x)).PosSemidef) (hW : W.IsHermitian)
    (hXS : X ⊆ regionClosure R Λ S) {β : ℝ} (hβ : 0 ≤ β) :
    ‖(Z0_tilde h W Λ (hXS.trans (regionClosure_subset_left R Λ S)) β /
        Z_tilde R h v W Λ (hXS.trans (regionClosure_subset_left R Λ S)) β) *
      (Z R h v (Λ \ regionClosure R Λ S) β / Z0 h (Λ \ regionClosure R Λ S) β)‖ ≤ 1 :=
  have hv_h := fun x ↦ isHermitian_of_neg_posSemidef (hv x)
  have hXΛ := hXS.trans (regionClosure_subset_left R Λ S)
  norm_ratio_le_one_of_re (Z0_tilde_pos hh hW hXΛ β) (Z_tilde_pos hh hv_h hW hXΛ β)
    (Z_pos hh hv_h (Λ \ regionClosure R Λ S) β) (Z0_pos hh (Λ \ regionClosure R Λ S) β)
    (lem_ratiopartition_perturbed hh hv hW hXS hβ)

end PartitionRatio

/-! ### 2. Counting `R`-Connected Subsets (`lem:counting`) -/

section ConnectedCounting

variable {D : ℕ}

/-- Explicit exponential counting constant `e * (4 R + 1)^D` for rooted `R`-connected subsets of
`ℤ^D`. -/
noncomputable def rConnCountConst (D R : ℕ) : ℝ :=
  Real.exp 1 * ((4 * R + 1) ^ D : ℝ)

/-- Definitional expansion of `rConnCountConst`. -/
theorem rConnCountConst_def (D R : ℕ) :
    rConnCountConst D R = Real.exp 1 * ((4 * R + 1) ^ D : ℝ) :=
  (rfl)

/-- Positivity of `rConnCountConst`. -/
theorem rConnCountConst_pos (D R : ℕ) : 0 < rConnCountConst D R := by
  rw [rConnCountConst_def]; exact mul_pos (Real.exp_pos 1) (pow_pos (by positivity) D)

/-- Lower bound `1 ≤ rConnCountConst D R`. -/
theorem one_le_rConnCountConst (D R : ℕ) : 1 ≤ rConnCountConst D R := by
  rw [rConnCountConst_def]
  have hexp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hpow : (1 : ℝ) ≤ ((4 * R + 1) ^ D : ℝ) := by
    exact_mod_cast Nat.one_le_pow D (4 * R + 1) (by omega)
  nlinarith

/-- Any `R`-connected finite subset of `ℤ^D` of size `k` containing `v₁` lies inside the closed
`ℓ¹`-ball `B_{2 R k}(v₁)`. -/
theorem subset_latticeBall_of_isRConnected {R k : ℕ} {v₁ : Lattice D} {S : Finset (Lattice D)}
    (hS : IsRConnected R S) (hv₁ : v₁ ∈ S) (hcard : #S = k) :
    S ⊆ latticeBall (2 * R * k) v₁ := fun y hy ↦ mem_latticeBall.mpr <|
  calc l1Dist v₁ y
      ≤ 2 * R * (#S - 1) := l1Dist_le_two_mul_R_mul_card_sub_one hS hv₁ hy
    _ = 2 * R * (k - 1) := by rw [hcard]
    _ ≤ 2 * R * k := Nat.mul_le_mul_left _ (Nat.sub_le k 1)

private lemma rConn_subsets_subset_image_ball (R : ℕ) (v₁ : Lattice D) (k : ℕ) :
    let B := latticeBall (2 * R * k) v₁
    let u₀ : B := ⟨v₁, self_mem_latticeBall (2 * R * k) v₁⟩
    let G := (rConnGraph R).induce (B : Set (Lattice D))
    let φ : Finset B → Finset (Lattice D) := fun W ↦ W.map ⟨Subtype.val, Subtype.val_injective⟩
    {S : Finset (Lattice D) | v₁ ∈ S ∧ #S = k ∧ IsRConnected R S} ⊆
      φ '' {W : Finset B | u₀ ∈ W ∧ #W = k ∧ (G.induce (W : Set B)).Connected} := by
  intro B u₀ G φ S ⟨hv₁S, hcard, hconn⟩
  have hSB : S ⊆ B := subset_latticeBall_of_isRConnected hconn hv₁S hcard
  let W : Finset B := B.attach.filter fun x ↦ x.1 ∈ S
  have hmemW : ∀ x : B, x ∈ W ↔ x.1 ∈ S := fun x ↦ by simp [W]
  have hφW : φ W = S := by
    ext y; simp only [φ, Finset.mem_map, Function.Embedding.coeFn_mk, hmemW]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨⟨y, hSB hy⟩, hy, rfl⟩⟩
  have hWcard : #W = k := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, ← hcard]
    exact congrArg Finset.card hφW
  have hu₀W : u₀ ∈ W := (hmemW u₀).mpr hv₁S
  have hGconn : (G.induce (W : Set B)).Connected := by
    have hSconn := (isRConnected_iff_simpleGraph_connected ⟨v₁, hv₁S⟩).mp hconn
    have : Nonempty (W : Set B) := ⟨⟨u₀, Finset.mem_coe.mpr hu₀W⟩⟩
    let ψ : ((rConnGraph R).induce (S : Set (Lattice D))) →g G.induce (W : Set B) :=
      { toFun := fun y ↦ ⟨⟨y.1, hSB y.2⟩, Finset.mem_coe.mpr ((hmemW _).mpr y.2)⟩
        map_rel' := id }
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p⟩ := hSconn.preconnected
      ⟨a.1.1, (hmemW a.1).mp (Finset.mem_coe.mp a.2)⟩
      ⟨b.1.1, (hmemW b.1).mp (Finset.mem_coe.mp b.2)⟩
    exact ⟨p.map ψ⟩
  exact ⟨W, ⟨hu₀W, hWcard, hGconn⟩, hφW⟩

/-- The set of all `R`-connected finite subsets of `ℤ^D` of size `k` containing `v₁` is finite. -/
theorem finite_rConn_subsets (R : ℕ) (v₁ : Lattice D) (k : ℕ) :
    {S : Finset (Lattice D) | v₁ ∈ S ∧ #S = k ∧ IsRConnected R S}.Finite :=
  ((Set.toFinite _).image _).subset (rConn_subsets_subset_image_ball R v₁ k)

/-- Explicit exponential upper bound on the number of `R`-connected subsets of `ℤ^D` of size `k`
containing a fixed lattice site `v₁`. -/
theorem ncard_rConn_subsets_le (R : ℕ) (v₁ : Lattice D) (k : ℕ) :
    ({S : Finset (Lattice D) | v₁ ∈ S ∧ #S = k ∧ IsRConnected R S}.ncard : ℝ) ≤
      (rConnCountConst D R) ^ k := by
  let B := latticeBall (2 * R * k) v₁
  let u₀ : B := ⟨v₁, self_mem_latticeBall (2 * R * k) v₁⟩
  let G := (rConnGraph R).induce (B : Set (Lattice D))
  let φ : Finset B → Finset (Lattice D) := fun W ↦ W.map ⟨Subtype.val, Subtype.val_injective⟩
  have hφ_inj : Function.Injective φ := fun W₁ W₂ h ↦ by
    ext x; simpa [φ] using Finset.ext_iff.mp h x.1
  have hncard_le :
      {S : Finset (Lattice D) | v₁ ∈ S ∧ #S = k ∧ IsRConnected R S}.ncard ≤
        {W : Finset B | u₀ ∈ W ∧ #W = k ∧ (G.induce (W : Set B)).Connected}.ncard :=
    (Set.ncard_le_ncard (rConn_subsets_subset_image_ball R v₁ k)
      ((Set.toFinite _).image φ)).trans_eq (Set.ncard_image_of_injective _ hφ_inj)
  have hdeg : ∀ u : B, (G.neighborSet u).ncard ≤ (4 * R + 1) ^ D := fun u ↦ by
    have himg : Subtype.val '' G.neighborSet u ⊆ (latticeBall (2 * R) u.1 : Set (Lattice D)) := by
      rintro y ⟨w, hw, rfl⟩; exact Finset.mem_coe.mpr (mem_latticeBall.mpr (rConnGraph_adj.mp hw).2)
    calc (G.neighborSet u).ncard = (Subtype.val '' G.neighborSet u).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ #(latticeBall (2 * R) u.1) := by
          rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard himg (Finset.finite_toSet _)
      _ ≤ (4 * R + 1) ^ D := by
          simpa [show 2 * (2 * R) + 1 = 4 * R + 1 by ring] using card_latticeBall_le (2 * R) u.1
  have hbound := SimpleGraph.ncard_setOf_finset_connected_induce_le_exp_mul_pow u₀ hdeg
    (Nat.one_le_pow D (4 * R + 1) (by omega)) k
  exact ((Nat.cast_le.mpr hncard_le).trans hbound).trans_eq
    (by rw [rConnCountConst_def]; push_cast; rfl)

/-- Finite-volume `Finset.filter` form of `lem:counting`: at most `(rConnCountConst D R) ^ k`
subsets `S ⊆ Λ` satisfy `v₁ ∈ S`, `#S = k`, and `IsRConnected R S`. -/
theorem card_rConn_subsets_le (R : ℕ) [DecidablePred (IsRConnected (D := D) R)]
    (Λ : Finset (Lattice D)) (v₁ : Lattice D) (k : ℕ) :
    (#(Λ.powerset.filter fun S ↦ v₁ ∈ S ∧ #S = k ∧ IsRConnected R S) : ℝ) ≤
      (rConnCountConst D R) ^ k := by
  have hle :
      #(Λ.powerset.filter fun S ↦ v₁ ∈ S ∧ #S = k ∧ IsRConnected R S) ≤
        {S : Finset (Lattice D) | v₁ ∈ S ∧ #S = k ∧ IsRConnected R S}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun S hS ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2)
      (finite_rConn_subsets R v₁ k)
  exact (Nat.cast_le.mpr hle).trans (ncard_rConn_subsets_le R v₁ k)

/-- **Lemma `lem:counting`** (`arXiv:2508.15907v2`, Section 3.5): there exists `C > 0` depending
only on `D` and `R` such that for every `v₁ ∈ ℤ^D` and `k ∈ ℕ`, at most `C ^ k` finite
`R`-connected subsets of `ℤ^D` of size `k` contain `v₁`. -/
theorem lem_counting (D R : ℕ) :
    ∃ C > 0, ∀ (v₁ : Lattice D) (k : ℕ),
      ({S : Finset (Lattice D) | v₁ ∈ S ∧ #S = k ∧ IsRConnected R S}.ncard : ℝ) ≤ C ^ k :=
  ⟨rConnCountConst D R, rConnCountConst_pos D R, ncard_rConn_subsets_le R⟩

end ConnectedCounting

/-! ### 3. Combinatorial Inner Sum and Geometric Cluster Series -/

section CombinatorialSums

/-- Binomial identity `∑_{E ⊆ F} p^{|E|} = (1 + p)^{|F|}` (`sec:pfmain`). -/
theorem sum_pow_card_powerset {α : Type*} (F : Finset α) (p : ℝ) :
    ∑ E ∈ F.powerset, p ^ #E = (1 + p) ^ #F := by
  classical
  simpa [add_comm] using (Finset.prod_add (fun _ : α ↦ p) (fun _ : α ↦ (1 : ℝ)) F).symm

/-- Exact evaluation of `∑_{I, J ⊆ M, I ∪ J = M} p^{|I| + |J|} = (p (2 + p))^{|M|}`. -/
theorem sum_union_eq_self {α : Type*} [DecidableEq α] (M : Finset α) (p : ℝ) :
    ∑ I ∈ M.powerset, ∑ J ∈ M.powerset, (if I ∪ J = M then p ^ (#I + #J) else 0) =
      (p * (2 + p)) ^ #M := by
  have hinner : ∀ I ∈ M.powerset,
      (∑ J ∈ M.powerset, if I ∪ J = M then p ^ (#I + #J) else 0) = p ^ #M * (1 + p) ^ #I := by
    intro I hIM
    have hIsub : I ⊆ M := Finset.mem_powerset.mp hIM
    rw [← Finset.sum_filter, ← sum_pow_card_powerset I p, Finset.mul_sum]
    refine Finset.sum_bij' (fun J _ ↦ J ∩ I) (fun J' _ ↦ J' ∪ (M \ I))
      (fun _ _ ↦ Finset.mem_powerset.mpr Finset.inter_subset_right) ?_ ?_ ?_ ?_
    · intro J' hJ'
      have hJ'I : J' ⊆ I := Finset.mem_powerset.mp hJ'
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (hJ'I.trans hIsub) Finset.sdiff_subset), ?_⟩
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun h ↦ by rcases h with hx | hx | ⟨hx, _⟩; exacts [hIsub hx, hIsub (hJ'I hx), hx],
        fun hx ↦ by by_cases hxI : x ∈ I <;> [exact Or.inl hxI; exact Or.inr (Or.inr ⟨hx, hxI⟩)]⟩
    · intro J hJ
      obtain ⟨hJM, hIJ⟩ := Finset.mem_filter.mp hJ
      have hJsub : J ⊆ M := Finset.mem_powerset.mp hJM
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim And.left fun ⟨hxM, hxI⟩ ↦
          (Finset.mem_union.mp (hIJ ▸ hxM)).resolve_left hxI,
        fun hxJ ↦ by
          by_cases hxI : x ∈ I <;>
            [exact Or.inl ⟨hxJ, hxI⟩; exact Or.inr ⟨hJsub hxJ, hxI⟩]⟩
    · intro J' hJ'
      have hJ'I : J' ⊆ I := Finset.mem_powerset.mp hJ'
      ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun ⟨hx, hxI⟩ ↦ hx.elim id fun h ↦ absurd hxI h.2, fun hx ↦ ⟨Or.inl hx, hJ'I hx⟩⟩
    · intro J hJ
      have hcard : #I + #J = #M + #(J ∩ I) := by
        rw [← (Finset.mem_filter.mp hJ).2, Finset.inter_comm J I, Finset.card_union_add_card_inter]
      rw [hcard, pow_add]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_pow_card_powerset M (1 + p), ← mul_pow]
  congr 1; ring

private lemma sum_powerset_split_disjoint {α : Type*} [DecidableEq α] {M U S₀ : Finset α}
    (hd : Disjoint M U) (hMU : M ∪ U = S₀) (f : Finset α → ℝ) :
    ∑ I₀ ∈ S₀.powerset, f I₀ = ∑ I_M ∈ M.powerset, ∑ I_U ∈ U.powerset, f (I_M ∪ I_U) := by
  have hleft : ∀ I₀ ∈ S₀.powerset, I₀ ∩ M ∪ I₀ ∩ U = I₀ := fun I₀ hI₀ ↦ by
    rw [← Finset.inter_union_distrib_left, hMU,
      Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hI₀)]
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun I₀ _ ↦ (I₀ ∩ M, I₀ ∩ U)) (fun p _ ↦ p.1 ∪ p.2)
    (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
    (fun p hp ↦ Finset.mem_powerset.mpr (hMU ▸ Finset.union_subset_union
      (Finset.mem_powerset.mp (Finset.mem_product.mp hp).1)
      (Finset.mem_powerset.mp (Finset.mem_product.mp hp).2)))
    (fun I₀ hI₀ ↦ hleft I₀ hI₀)
    (fun ⟨I_M, I_U⟩ hp ↦ by
      have h1 := Finset.mem_powerset.mp (Finset.mem_product.mp hp).1
      have h2 := Finset.mem_powerset.mp (Finset.mem_product.mp hp).2
      ext x <;> simp [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left h2),
        Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left h1),
        Finset.inter_eq_left.mpr h1, Finset.inter_eq_left.mpr h2])
    (fun I₀ hI₀ ↦ by dsimp only; rw [hleft I₀ hI₀])

/-- Exact evaluation of the unconstrained inner cover sum over `I₀, J₀ ⊆ S₀` with
`I₀ ∪ J₀ ∪ U = S₀` (`U ⊆ S₀`). -/
theorem sum_union_cover_eq {α : Type*} [DecidableEq α] {S₀ U : Finset α}
    (hU : U ⊆ S₀) (p : ℝ) :
    ∑ I₀ ∈ S₀.powerset, ∑ J₀ ∈ S₀.powerset,
        (if I₀ ∪ J₀ ∪ U = S₀ then p ^ (#I₀ + #J₀) else 0) =
      (1 + p) ^ (2 * #U) * (p * (2 + p)) ^ #(S₀ \ U) := by
  set M := S₀ \ U
  have hd : Disjoint M U := Finset.sdiff_disjoint
  have hMU : M ∪ U = S₀ := Finset.sdiff_union_of_subset hU
  have hcond : ∀ {I_M J_M I_U J_U : Finset α}, I_M ⊆ M → J_M ⊆ M → I_U ⊆ U → J_U ⊆ U →
      ((I_M ∪ I_U) ∪ (J_M ∪ J_U) ∪ U = S₀ ↔ I_M ∪ J_M = M) := by
    intro I_M J_M I_U J_U hIM hJM hIU hJU
    have hlhs : (I_M ∪ I_U) ∪ (J_M ∪ J_U) ∪ U = (I_M ∪ J_M) ∪ U := by
      ext x; simp only [Finset.mem_union]; exact ⟨fun h ↦ by tauto, fun h ↦ by tauto⟩
    rw [hlhs]
    refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq, hMU]⟩
    have h1 := congrArg (fun t ↦ t ∩ M) heq
    rwa [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd.symm,
      Finset.union_empty, Finset.inter_eq_left.mpr (Finset.union_subset hIM hJM),
      Finset.inter_eq_right.mpr Finset.sdiff_subset] at h1
  rw [sum_powerset_split_disjoint hd hMU, ← sum_union_eq_self M p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I_M hIM ↦ ?_
  have hIM' := Finset.mem_powerset.mp hIM
  have hI_U : ∀ I_U ∈ U.powerset,
      (∑ J₀ ∈ S₀.powerset,
          if (I_M ∪ I_U) ∪ J₀ ∪ U = S₀ then p ^ (#(I_M ∪ I_U) + #J₀) else 0) =
        p ^ #I_U * (1 + p) ^ #U *
          (∑ J_M ∈ M.powerset, if I_M ∪ J_M = M then p ^ (#I_M + #J_M) else 0) := by
    intro I_U hIU
    have hIU' := Finset.mem_powerset.mp hIU
    rw [sum_powerset_split_disjoint hd hMU, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J_M hJM ↦ ?_
    have hJM' := Finset.mem_powerset.mp hJM
    have hbody : ∀ J_U ∈ U.powerset,
        (if (I_M ∪ I_U) ∪ (J_M ∪ J_U) ∪ U = S₀ then p ^ (#(I_M ∪ I_U) + #(J_M ∪ J_U)) else 0) =
          (p ^ #I_U * (if I_M ∪ J_M = M then p ^ (#I_M + #J_M) else 0)) * p ^ #J_U := by
      intro J_U hJU
      have hJU' := Finset.mem_powerset.mp hJU
      rw [if_congr (hcond hIM' hJM' hIU' hJU') rfl rfl]
      by_cases hIJ : I_M ∪ J_M = M
      · simp only [hIJ, ↓reduceIte]
        rw [Finset.card_union_of_disjoint (hd.mono hIM' hIU'),
          Finset.card_union_of_disjoint (hd.mono hJM' hJU'),
          show (#I_M + #I_U) + (#J_M + #J_U) = #I_U + (#I_M + #J_M) + #J_U by omega,
          pow_add, pow_add]
      · simp [hIJ]
    rw [Finset.sum_congr rfl hbody, ← Finset.mul_sum, sum_pow_card_powerset U p]; ring
  rw [Finset.sum_congr rfl hI_U, ← Finset.sum_mul, ← Finset.sum_mul,
    sum_pow_card_powerset U p, two_mul, pow_add]

/-- Combinatorial inner sum bound (`sec:pfmain`, `sec:proof-LI`, `sec:proof-LPPL`): summing
`p^{|I₀| + |J₀|}` over interior subsets `I₀, J₀ ⊆ Λ°` covering `S₀` together with `U ⊆ S₀`. -/
theorem inner_sum_union_cover_le {D : ℕ} (R : ℕ) (Λ : Finset (Lattice D))
    {S₀ U : Finset (Lattice D)} (hU : U ⊆ S₀) {p : ℝ} (hp : 0 ≤ p) :
    ∑ I₀ ∈ S₀.powerset, ∑ J₀ ∈ S₀.powerset,
        (if I₀ ⊆ regionInterior R Λ ∧ J₀ ⊆ regionInterior R Λ ∧ I₀ ∪ J₀ ∪ U = S₀ then
          p ^ (#I₀ + #J₀) else 0) ≤
      (1 + p) ^ (2 * #U) * (2 * p * (1 + p)) ^ #(S₀ \ U) :=
  calc _ ≤ ∑ I₀ ∈ S₀.powerset, ∑ J₀ ∈ S₀.powerset,
          if I₀ ∪ J₀ ∪ U = S₀ then p ^ (#I₀ + #J₀) else 0 :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
          split_ifs with h1 h2
          exacts [le_rfl, absurd h1.2.2 h2, pow_nonneg hp _, le_rfl]
    _ = (1 + p) ^ (2 * #U) * (p * (2 + p)) ^ #(S₀ \ U) := sum_union_cover_eq hU p
    _ ≤ (1 + p) ^ (2 * #U) * (2 * p * (1 + p)) ^ #(S₀ \ U) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by nlinarith) #(S₀ \ U)) (by positivity)

/-- Interior-powerset form of `inner_sum_union_cover_le`, matching the paper's summation index
`I₀, J₀ ⊆ Λ°` with `I₀ ∪ J₀ ∪ U = S₀`. -/
theorem inner_sum_interior_union_cover_le {D : ℕ} (R : ℕ) (Λ : Finset (Lattice D))
    {S₀ U : Finset (Lattice D)} (hU : U ⊆ S₀) {p : ℝ} (hp : 0 ≤ p) :
    ∑ I₀ ∈ (regionInterior R Λ).powerset, ∑ J₀ ∈ (regionInterior R Λ).powerset,
        (if I₀ ∪ J₀ ∪ U = S₀ then p ^ (#I₀ + #J₀) else 0) ≤
      (1 + p) ^ (2 * #U) * (2 * p * (1 + p)) ^ #(S₀ \ U) := by
  have hFG :
      ((regionInterior R Λ).powerset ×ˢ (regionInterior R Λ).powerset).filter
          (fun q ↦ q.1 ∪ q.2 ∪ U = S₀) =
        (S₀.powerset ×ˢ S₀.powerset).filter
          (fun q ↦ q.1 ⊆ regionInterior R Λ ∧ q.2 ⊆ regionInterior R Λ ∧ q.1 ∪ q.2 ∪ U = S₀) := by
    ext ⟨I₀, J₀⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨fun ⟨⟨hI, hJ⟩, hcov⟩ ↦
        ⟨⟨(Finset.subset_union_left.trans Finset.subset_union_left).trans_eq hcov,
          (Finset.subset_union_right.trans Finset.subset_union_left).trans_eq hcov⟩, hI, hJ, hcov⟩,
      fun ⟨_, hI, hJ, hcov⟩ ↦ ⟨⟨hI, hJ⟩, hcov⟩⟩
  rw [← Finset.sum_product', ← Finset.sum_filter, hFG, Finset.sum_filter]
  exact (Finset.sum_product' (s := S₀.powerset) (t := S₀.powerset)
      (f := fun I₀ J₀ ↦ if I₀ ⊆ regionInterior R Λ ∧ J₀ ⊆ regionInterior R Λ ∧ I₀ ∪ J₀ ∪ U = S₀
        then p ^ (#I₀ + #J₀) else 0)).trans_le (inner_sum_union_cover_le R Λ hU hp)

/-- Algebraic rewriting of the inner sum bound in terms of `#S₀` (`eq:almostdone`). -/
theorem inner_sum_union_cover_le_total {α : Type*} [DecidableEq α]
    {S₀ U : Finset α} (hU : U ⊆ S₀) {p : ℝ} (hp : 0 < p) :
    (1 + p) ^ (2 * #U) * (2 * p * (1 + p)) ^ #(S₀ \ U) =
      ((1 + p) / (2 * p)) ^ #U * (2 * p * (1 + p)) ^ #S₀ := by
  have h2p : (2 * p : ℝ) ≠ 0 := by positivity
  rw [← Finset.card_sdiff_add_card_eq_card hU, pow_add, ← mul_assoc,
    mul_right_comm _ _ ((2 * p * (1 + p)) ^ #U), ← mul_pow]
  congr 1; rw [two_mul, pow_add, ← mul_pow]; congr 1; field_simp [h2p]

/-- Geometric series bound over all `R`-connected clusters `S ⊆ Λ` containing `v₁` of size at
least `k₀` (`sec:pfmain`, `sec:proof-LI`, `sec:proof-LPPL`). -/
theorem sum_rConn_clusters_pow_le {D : ℕ} (R : ℕ) [DecidablePred (IsRConnected (D := D) R)]
    (v₁ : Lattice D) (Λ : Finset (Lattice D)) (k₀ : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hrC : r * rConnCountConst D R < 1) :
    ∑ S ∈ Λ.powerset.filter (fun S ↦ v₁ ∈ S ∧ IsRConnected R S ∧ k₀ ≤ #S), r ^ #S ≤
      (r * rConnCountConst D R) ^ k₀ / (1 - r * rConnCountConst D R) := by
  set ℱ := Λ.powerset.filter fun S ↦ v₁ ∈ S ∧ IsRConnected R S ∧ k₀ ≤ #S
  set N := max k₀ (#Λ + 1)
  have hmaps : ∀ S ∈ ℱ, #S ∈ Finset.Ico k₀ N := fun S hS ↦ by
    obtain ⟨hSΛ, _, _, hk₀⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_Ico.mpr ⟨hk₀, lt_of_le_of_lt (Finset.card_le_card (Finset.mem_powerset.mp hSΛ))
      (lt_of_lt_of_le (Nat.lt_succ_self #Λ) (le_max_right _ _))⟩
  have hfiber : ∀ k ∈ Finset.Ico k₀ N,
      (∑ S ∈ ℱ.filter (fun S ↦ #S = k), r ^ #S) ≤ (r * rConnCountConst D R) ^ k := fun k _ ↦ by
    have hsub : ℱ.filter (fun S ↦ #S = k) ⊆
        Λ.powerset.filter (fun S ↦ v₁ ∈ S ∧ #S = k ∧ IsRConnected R S) := fun S hS ↦ by
      obtain ⟨hSℱ, hSk⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSΛ, hv₁, hconn, _⟩ := Finset.mem_filter.mp hSℱ
      exact Finset.mem_filter.mpr ⟨hSΛ, hv₁, hSk, hconn⟩
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2], Finset.sum_const,
      nsmul_eq_mul, mul_pow, mul_comm (r ^ k)]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (card_rConn_subsets_le R Λ v₁ k)) (pow_nonneg hr0 k)
  set q : ℝ := r * rConnCountConst D R
  have hq0 : 0 ≤ q := mul_nonneg hr0 (rConnCountConst_pos D R).le
  have hgeom : ∑ k ∈ Finset.Ico k₀ N, q ^ k ≤ q ^ k₀ / (1 - q) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [pow_add, ← Finset.mul_sum]
    rw [geom_sum_eq (ne_of_lt hrC), show (q ^ (N - k₀) - 1) / (q - 1) =
        (1 - q ^ (N - k₀)) / (1 - q) by rw [← neg_div_neg_eq]; congr 1 <;> ring]
    have hle1 : 1 - q ^ (N - k₀) ≤ 1 := by linarith [pow_nonneg hq0 (N - k₀)]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle1 (sub_pos.mpr hrC).le)
      (pow_nonneg hq0 k₀)).trans_eq (by ring)
  exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm.le.trans
    ((Finset.sum_le_sum hfiber).trans hgeom)

end CombinatorialSums

end Papers.arxiv_2508_15907

end
