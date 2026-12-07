module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Algorithms for
   Nonlinear Estimation with Convex Models", arXiv:2512.20826 (v1),
   https://arxiv.org/abs/2512.20826.
   Original paper copyright (c) 2025 Simon Foucart (retained under CC BY 4.0), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the legalcode). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2512_20826.Polytopal

import Papers.arxiv_2512_20826.SupLinear

/-!
# Full Approximation LP, Plug-In Suboptimality, and Polytope Witnesses (`arxiv-2512.20826`)

Section 3.2 Remark of `arXiv:2512.20826v1`: Sukharev's componentwise affine recovery theorem and
linear program for full approximation `Γ = id` in `ℓ_∞^N` over polytopal models `K^{poly}`, the
sup-affine representation of the plug-in estimator `γ ∘ Δ^{opti}`, strict suboptimality
`e(δ^{plug}) > e_♭` on an explicit polytope in `ℓ_∞^2`, and an unconditional non-degenerate
joint-hypothesis witness for the polytope linear programs.

## Main declarations

* `Papers.«arxiv-2512.20826».linfAffineRecovery`,
  `Papers.«arxiv-2512.20826».optimal_linfAffineRecovery_of_convex`,
  `Papers.«arxiv-2512.20826».IsPolytopeFullApproxLPFeasible`,
  `Papers.«arxiv-2512.20826».exists_st_isPolytopeFullApproxLPFeasible_iff_coord`,
  `Papers.«arxiv-2512.20826».exists_st_isPolytopeFullApproxLPFeasible_iff`,
  `Papers.«arxiv-2512.20826».exists_optimal_polytopeFullApproxLP`: full approximation `Γ = id`
  componentwise affine recovery and linear program in `ℓ_∞^N`.
* `Papers.«arxiv-2512.20826».plugIn_linfAffineRecovery_eq_supAffineFun`,
  `Papers.«arxiv-2512.20826».exists_polytopeModel_plugIn_gt_optimal`: sup-affine form of
  `δ^{plug} = γ ∘ Δ^{opti}` and strict plug-in suboptimality in `ℓ_∞^2`.
* `Papers.«arxiv-2512.20826».polytopeLP_nonvacuity_witness`: explicit unconditional non-degenerate
  joint-hypothesis witness in `ℓ_∞^2` instantiating `exists_optimal_polytopeOptLP`,
  `optimal_supAffine_of_isLeast_polytopeOptLP`, `worstCaseError_polytopeModel_supAffineFun_eq_sInf`,
  and `exists_optimal_polytopeFullApproxLP`.

## Source correspondence

Read against `OR_NonlinearQ_v3.tex` (`arXiv:2512.20826v1`):

* Section 3.2 Remark (lines 1227--1263): `Papers.«arxiv-2512.20826».linfAffineRecovery`,
  `Papers.«arxiv-2512.20826».optimal_linfAffineRecovery_of_convex`,
  `Papers.«arxiv-2512.20826».IsPolytopeFullApproxLPFeasible`,
  `Papers.«arxiv-2512.20826».exists_st_isPolytopeFullApproxLPFeasible_iff_coord`,
  `Papers.«arxiv-2512.20826».exists_st_isPolytopeFullApproxLPFeasible_iff`,
  `Papers.«arxiv-2512.20826».exists_optimal_polytopeFullApproxLP`,
  `Papers.«arxiv-2512.20826».plugIn_linfAffineRecovery_eq_supAffineFun`,
  `Papers.«arxiv-2512.20826».exists_polytopeModel_plugIn_gt_optimal`.

## Formalization Notes

None.
-/

public section

open Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2512_20826

/-! ### 1. Full approximation `Γ = id` in `ℓ_∞^N`, Sukharev LP, and plug-in suboptimality -/

section FullApproxAndPlugIn

private lemma piLp_top_norm_le_iff {N : ℕ} {x : PiLp ∞ (fun _ : Fin N ↦ ℝ)} {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ j : Fin N, ‖x j‖ ≤ r := by
  refine ⟨fun h j ↦ (PiLp.norm_apply_le x j).trans h, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty (Fin N) with hEmpty | hNe
  · rwa [Subsingleton.elim x 0, norm_zero]
  · rw [PiLp.norm_eq_ciSup]; exact ciSup_le h

/-- Affine recovery map `Δ(y) = c₀ + ∑ k : Fin m, y k • c k` from `ℝ^m` into `ℓ_∞^N`. -/
noncomputable def linfAffineRecovery {N m : ℕ} (c₀ : PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (c : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ)) (y : Fin m → ℝ) : PiLp ∞ (fun _ : Fin N ↦ ℝ) :=
  c₀ + ∑ k : Fin m, y k • c k

/-- Definitional expansion of `Papers.«arxiv-2512.20826».linfAffineRecovery`. -/
theorem linfAffineRecovery_def {N m : ℕ} (c₀ : PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (c : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ)) (y : Fin m → ℝ) :
    linfAffineRecovery c₀ c y = c₀ + ∑ k : Fin m, y k • c k := by rfl

@[simp, grind =]
theorem linfAffineRecovery_apply {N m : ℕ} (c₀ : PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (c : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ)) (y : Fin m → ℝ) (j : Fin N) :
    linfAffineRecovery c₀ c y j = c₀ j + ∑ k : Fin m, y k * c k j := by
  simp [linfAffineRecovery_def]

/-- Sukharev's componentwise affine recovery theorem in `ℓ_∞^N`: for any convex model set `K`
containing `0` and linear observation map `Λ` with bounded-above full-approximation intrinsic
error, there exists an affine recovery map `linfAffineRecovery c₀ c` achieving
`worstCaseError K Λ id (linfAffineRecovery c₀ c) = intrinsicError K Λ id`. -/
theorem optimal_linfAffineRecovery_of_convex {N m : ℕ}
    {K : Set (PiLp ∞ (fun _ : Fin N ↦ ℝ))} (hK : Convex ℝ K)
    (hK0 : (0 : PiLp ∞ (fun _ : Fin N ↦ ℝ)) ∈ K)
    {Λ : PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] (Fin m → ℝ)}
    (hbdd_eb : BddAbove ((fun p : PiLp ∞ (fun _ : Fin N ↦ ℝ) × PiLp ∞ (fun _ : Fin N ↦ ℝ) ↦
      dist (id p.1) (id p.2) / 2) '' sameObsPairs K Λ)) :
    ∃ (c₀ : PiLp ∞ (fun _ : Fin N ↦ ℝ)) (c : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ)),
      BddAbove ((fun f ↦ dist (id f) (linfAffineRecovery c₀ c (Λ f))) '' K) ∧
      worstCaseError K Λ id (linfAffineRecovery c₀ c) = intrinsicError K Λ id := by
  let π : Fin N → StrongDual ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)) :=
    fun j ↦ linfPairing (WithLp.toLp 1 (Pi.single j (1 : ℝ)))
  have hπ_le : ∀ j : Fin N, ∀ p ∈ sameObsPairs K Λ,
      dist (π j p.1) (π j p.2) / 2 ≤ intrinsicError K Λ id := fun j p hp ↦ by
    have hcoord : dist (π j p.1) (π j p.2) ≤ dist (id p.1) (id p.2) := by
      simpa [π, dist_eq_norm] using PiLp.norm_apply_le (p.1 - p.2) j
    rw [intrinsicError_def]
    exact (by linarith : dist (π j p.1) (π j p.2) / 2 ≤ dist (id p.1) (id p.2) / 2).trans
      (le_csSup hbdd_eb ⟨p, hp, rfl⟩)
  have hπ_bdd : ∀ j : Fin N,
      BddAbove ((fun p ↦ dist (π j p.1) (π j p.2) / 2) '' sameObsPairs K Λ) :=
    fun j ↦ ⟨intrinsicError K Λ id, fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ hπ_le j p hp⟩
  choose d₀ d hd_bdd hd_wc using fun j : Fin N ↦ optimal_affine_of_linear hK hK0 (hπ_bdd j)
  let c₀ : PiLp ∞ (fun _ : Fin N ↦ ℝ) := WithLp.toLp ∞ d₀
  let c : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ) := fun k ↦ WithLp.toLp ∞ fun j ↦ d j k
  have hpt : ∀ f ∈ K, dist (id f) (linfAffineRecovery c₀ c (Λ f)) ≤ intrinsicError K Λ id := by
    intro f hf
    rw [dist_eq_norm, piLp_top_norm_le_iff (intrinsicError_nonneg K Λ id)]
    intro j
    have hj_dist : dist (π j f) (d₀ j + ∑ k : Fin m, d j k * Λ f k) ≤
        worstCaseError K Λ (π j) (fun y ↦ d₀ j + ∑ k : Fin m, d j k * y k) :=
      dist_le_worstCaseError_of_mem (Λ := Λ) (Δ := fun y ↦ d₀ j + ∑ k : Fin m, d j k * y k)
        (hd_bdd j) hf
    have hj_eb : intrinsicError K Λ (π j) ≤ intrinsicError K Λ id := by
      rw [intrinsicError_def]
      refine csSup_le ⟨0, ⟨(0, 0), mem_sameObsPairs_iff.mpr ⟨hK0, hK0, rfl⟩, by simp⟩⟩ ?_
      rintro _ ⟨p, hp, rfl⟩; exact hπ_le j p hp
    have heq_coord : ‖(id f - linfAffineRecovery c₀ c (Λ f)) j‖ =
        dist (π j f) (d₀ j + ∑ k : Fin m, d j k * Λ f k) := by
      simp only [id_eq, PiLp.sub_apply, linfAffineRecovery_apply, π, linfPairing_single_one,
        Real.dist_eq, Real.norm_eq_abs, c₀, c]
      congr 3
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm (Λ f k) (d j k)
    exact (heq_coord.le.trans hj_dist).trans ((hd_wc j).trans hj_eb)
  obtain ⟨hbdd_wc, hwc_le⟩ := (bddAbove_and_worstCaseError_le_iff ⟨0, hK0⟩).mpr hpt
  exact ⟨c₀, c, hbdd_wc, le_antisymm hwc_le (intrinsicError_le_worstCaseError _ hbdd_wc)⟩

section PolytopeFullLP
variable {N m : ℕ} {L : Type*} [Fintype L]

/-- Feasibility predicate for the linear program constructing an optimal affine recovery map
`linfAffineRecovery c₀ c` for full approximation `Γ = id` on `polytopeModel a`. -/
def IsPolytopeFullApproxLPFeasible (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) (e : ℝ) (c₀ : PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (c : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ)) (s t : Fin N → L → ℝ) : Prop :=
  (∀ j ℓ, 0 ≤ s j ℓ) ∧ (∀ j ℓ, 0 ≤ t j ℓ) ∧
  (∀ j, ∑ ℓ : L, s j ℓ ≤ e + c₀ j) ∧ (∀ j, ∑ ℓ : L, t j ℓ ≤ e - c₀ j) ∧
  (∀ j, ∑ ℓ : L, s j ℓ • a ℓ = WithLp.toLp 1 (Pi.single j (1 : ℝ)) - ∑ k : Fin m, c k j • u k) ∧
  (∀ j, ∑ ℓ : L, t j ℓ • a ℓ = -WithLp.toLp 1 (Pi.single j (1 : ℝ)) + ∑ k : Fin m, c k j • u k)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».IsPolytopeFullApproxLPFeasible`. -/
theorem isPolytopeFullApproxLPFeasible_def (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) (e : ℝ) (c₀ : PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (c : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ)) (s t : Fin N → L → ℝ) :
    IsPolytopeFullApproxLPFeasible a u e c₀ c s t =
      ((∀ j ℓ, 0 ≤ s j ℓ) ∧ (∀ j ℓ, 0 ≤ t j ℓ) ∧
       (∀ j, ∑ ℓ : L, s j ℓ ≤ e + c₀ j) ∧ (∀ j, ∑ ℓ : L, t j ℓ ≤ e - c₀ j) ∧
       (∀ j, ∑ ℓ : L, s j ℓ • a ℓ =
         WithLp.toLp 1 (Pi.single j (1 : ℝ)) - ∑ k : Fin m, c k j • u k) ∧
       (∀ j, ∑ ℓ : L, t j ℓ • a ℓ =
         -WithLp.toLp 1 (Pi.single j (1 : ℝ)) + ∑ k : Fin m, c k j • u k)) := by rfl

@[simp, grind =]
theorem isPolytopeFullApproxLPFeasible_iff {a : L → PiLp 1 (fun _ : Fin N ↦ ℝ)}
    {u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)} {e : ℝ} {c₀ : PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    {c : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ)} {s t : Fin N → L → ℝ} :
    IsPolytopeFullApproxLPFeasible a u e c₀ c s t ↔
      (∀ j ℓ, 0 ≤ s j ℓ) ∧ (∀ j ℓ, 0 ≤ t j ℓ) ∧
      (∀ j, ∑ ℓ : L, s j ℓ ≤ e + c₀ j) ∧ (∀ j, ∑ ℓ : L, t j ℓ ≤ e - c₀ j) ∧
      (∀ j, ∑ ℓ : L, s j ℓ • a ℓ =
        WithLp.toLp 1 (Pi.single j (1 : ℝ)) - ∑ k : Fin m, c k j • u k) ∧
      (∀ j, ∑ ℓ : L, t j ℓ • a ℓ =
        -WithLp.toLp 1 (Pi.single j (1 : ℝ)) + ∑ k : Fin m, c k j • u k) := Iff.rfl

/-- Coordinatewise equivalence between existence of dual multipliers `(s, t)` in
`IsPolytopeFullApproxLPFeasible` and uniform coordinate error bounds `|f j - Δ(Λ f) j| ≤ e` over
`polytopeModel a` (valid for every `N : ℕ`). -/
theorem exists_st_isPolytopeFullApproxLPFeasible_iff_coord (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) (e : ℝ) (c₀ : PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (c : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    (∃ s t : Fin N → L → ℝ, IsPolytopeFullApproxLPFeasible a u e c₀ c s t) ↔
      ∀ j : Fin N, ∀ f ∈ polytopeModel a,
        |f j - linfAffineRecovery c₀ c (polytopeObs u f) j| ≤ e := by
  have hcomm : ∀ (j : Fin N) (f : PiLp ∞ (fun _ : Fin N ↦ ℝ)),
      ∑ k : Fin m, c k j * linfPairing (u k) f = ∑ k : Fin m, linfPairing (u k) f * c k j :=
    fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hs_iff : ∀ j : Fin N,
      (∃ s_j : L → ℝ, (∀ ℓ, 0 ≤ s_j ℓ) ∧
        ∑ ℓ : L, s_j ℓ • a ℓ = WithLp.toLp 1 (Pi.single j (1 : ℝ)) - ∑ k : Fin m, c k j • u k ∧
        ∑ ℓ : L, s_j ℓ ≤ e + c₀ j) ↔
      ∀ f ∈ polytopeModel a, f j - linfAffineRecovery c₀ c (polytopeObs u f) j ≤ e := fun j ↦ by
    rw [← esupportFun_polytopeModel_le_iff, esupportFun_le_coe_iff]
    refine forall₂_congr fun f _ ↦ ?_
    have hp : linfPairing (WithLp.toLp 1 (Pi.single j (1 : ℝ)) - ∑ k : Fin m, c k j • u k) f =
        f j - ∑ k : Fin m, c k j * linfPairing (u k) f := by simp [linfPairing_sum]
    rw [hp, linfAffineRecovery_apply]; simp only [polytopeObs_apply, ← hcomm j f]
    constructor <;> intro h <;> linarith
  have ht_iff : ∀ j : Fin N,
      (∃ t_j : L → ℝ, (∀ ℓ, 0 ≤ t_j ℓ) ∧
        ∑ ℓ : L, t_j ℓ • a ℓ = -WithLp.toLp 1 (Pi.single j (1 : ℝ)) + ∑ k : Fin m, c k j • u k ∧
        ∑ ℓ : L, t_j ℓ ≤ e - c₀ j) ↔
      ∀ f ∈ polytopeModel a, linfAffineRecovery c₀ c (polytopeObs u f) j - f j ≤ e := fun j ↦ by
    rw [← esupportFun_polytopeModel_le_iff, esupportFun_le_coe_iff]
    refine forall₂_congr fun f _ ↦ ?_
    have hp : linfPairing (-WithLp.toLp 1 (Pi.single j (1 : ℝ)) + ∑ k : Fin m, c k j • u k) f =
        -f j + ∑ k : Fin m, c k j * linfPairing (u k) f := by simp [linfPairing_sum]
    rw [hp, linfAffineRecovery_apply]; simp only [polytopeObs_apply, ← hcomm j f]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨s, t, hs_nn, ht_nn, hs_le, ht_le, hs_eq, ht_eq⟩ j f hf
    exact abs_sub_le_iff.mpr
      ⟨(hs_iff j).mp ⟨s j, hs_nn j, hs_eq j, hs_le j⟩ f hf,
       (ht_iff j).mp ⟨t j, ht_nn j, ht_eq j, ht_le j⟩ f hf⟩
  · intro hall
    choose s hs_nn hs_eq hs_le using
      fun j ↦ (hs_iff j).mpr fun f hf ↦ (abs_sub_le_iff.mp (hall j f hf)).1
    choose t ht_nn ht_eq ht_le using
      fun j ↦ (ht_iff j).mpr fun f hf ↦ (abs_sub_le_iff.mp (hall j f hf)).2
    exact ⟨s, t, hs_nn, ht_nn, hs_le, ht_le, hs_eq, ht_eq⟩

end PolytopeFullLP

section PolytopeFullLPOpt
variable {N m : ℕ} [Nonempty (Fin N)] {L : Type*} [Fintype L]

/-- Norm-form equivalence between existence of dual multipliers `(s, t)` in
`IsPolytopeFullApproxLPFeasible` and the `ℓ_∞^N` uniform recovery bound
`∀ f ∈ polytopeModel a, ‖f - linfAffineRecovery c₀ c (polytopeObs u f)‖ ≤ e` in positive dimension
`[Nonempty (Fin N)]`. -/
theorem exists_st_isPolytopeFullApproxLPFeasible_iff (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) (e : ℝ) (c₀ : PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (c : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    (∃ s t : Fin N → L → ℝ, IsPolytopeFullApproxLPFeasible a u e c₀ c s t) ↔
      ∀ f ∈ polytopeModel a, ‖f - linfAffineRecovery c₀ c (polytopeObs u f)‖ ≤ e := by
  rw [exists_st_isPolytopeFullApproxLPFeasible_iff_coord]
  obtain ⟨j₀⟩ := ‹Nonempty (Fin N)›
  constructor
  · intro h f hf
    rw [piLp_top_norm_le_iff ((abs_nonneg _).trans (h j₀ 0 (zero_mem_polytopeModel a)))]
    exact fun j ↦ by simpa [Real.norm_eq_abs] using h j f hf
  · intro h j f hf
    simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (f - linfAffineRecovery c₀ c (polytopeObs u f)) j).trans (h f hf)

/-- Existence of an optimal solution `(c₀, c, s, t)` to the full-approximation linear program
`IsPolytopeFullApproxLPFeasible` in positive dimension `[Nonempty (Fin N)]`, attaining
`worstCaseError = intrinsicError` for `Γ = id` on `polytopeModel a`. -/
theorem exists_optimal_polytopeFullApproxLP (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (hbdd_eb : BddAbove ((fun p : PiLp ∞ (fun _ : Fin N ↦ ℝ) × PiLp ∞ (fun _ : Fin N ↦ ℝ) ↦
      dist (id p.1) (id p.2) / 2) '' sameObsPairs (polytopeModel a) (polytopeObs u))) :
    (∃ (c₀ : PiLp ∞ (fun _ : Fin N ↦ ℝ)) (c : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ))
        (s t : Fin N → L → ℝ),
      IsPolytopeFullApproxLPFeasible a u
        (intrinsicError (polytopeModel a) (polytopeObs u) id) c₀ c s t ∧
      BddAbove ((fun f ↦ dist (id f) (linfAffineRecovery c₀ c (polytopeObs u f))) ''
        polytopeModel a) ∧
      worstCaseError (polytopeModel a) (polytopeObs u) id (linfAffineRecovery c₀ c) =
        intrinsicError (polytopeModel a) (polytopeObs u) id) ∧
    IsLeast {e : ℝ | ∃ c₀ c s t, IsPolytopeFullApproxLPFeasible a u e c₀ c s t}
      (intrinsicError (polytopeModel a) (polytopeObs u) id) ∧
    sInf {e : ℝ | ∃ c₀ c s t, IsPolytopeFullApproxLPFeasible a u e c₀ c s t} =
      intrinsicError (polytopeModel a) (polytopeObs u) id := by
  obtain ⟨c₀, c, hbdd_wc, hwc_eq⟩ :=
    optimal_linfAffineRecovery_of_convex (convex_polytopeModel a) (zero_mem_polytopeModel a) hbdd_eb
  have hpt : ∀ f ∈ polytopeModel a,
      ‖f - linfAffineRecovery c₀ c (polytopeObs u f)‖ ≤
        intrinsicError (polytopeModel a) (polytopeObs u) id := fun f hf ↦ by
    rw [← dist_eq_norm, ← hwc_eq]; exact dist_le_worstCaseError_of_mem hbdd_wc hf
  obtain ⟨s, t, hfeas⟩ := (exists_st_isPolytopeFullApproxLPFeasible_iff a u _ c₀ c).mpr hpt
  have hisLeast : IsLeast {e : ℝ | ∃ c₀ c s t, IsPolytopeFullApproxLPFeasible a u e c₀ c s t}
      (intrinsicError (polytopeModel a) (polytopeObs u) id) := by
    refine ⟨⟨c₀, c, s, t, hfeas⟩, ?_⟩
    rintro e ⟨c₀', c', s', t', hf'⟩
    have hnorm := (exists_st_isPolytopeFullApproxLPFeasible_iff a u e c₀' c').mp ⟨s', t', hf'⟩
    have hdist : ∀ f ∈ polytopeModel a,
        dist (id f) (linfAffineRecovery c₀' c' (polytopeObs u f)) ≤ e :=
      fun f hf ↦ by simpa [dist_eq_norm] using hnorm f hf
    obtain ⟨hbdd', hwc'⟩ :=
      (bddAbove_and_worstCaseError_le_iff (polytopeModel_nonempty a)).mpr hdist
    exact (intrinsicError_le_worstCaseError _ hbdd').trans hwc'
  exact ⟨⟨c₀, c, s, t, hfeas, hbdd_wc, hwc_eq⟩, hisLeast, hisLeast.csInf_eq⟩

end PolytopeFullLPOpt

/-- Composing a sup-linear functional `f ↦ ⨆ i : I, γᵢ i f` with an affine recovery map
`linfAffineRecovery c₀ c` yields the sup-affine plug-in functional
`supAffineFun (fun i ↦ γᵢ i c₀) (fun i k ↦ γᵢ i (c k))`. -/
theorem plugIn_linfAffineRecovery_eq_supAffineFun {N m : ℕ} {I : Type*}
    (γᵢ : I → PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] ℝ)
    (c₀ : PiLp ∞ (fun _ : Fin N ↦ ℝ)) (c : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ)) (y : Fin m → ℝ) :
    (⨆ i : I, γᵢ i (linfAffineRecovery c₀ c y)) =
      supAffineFun (fun i ↦ γᵢ i c₀) (fun i k ↦ γᵢ i (c k)) y := by
  rw [supAffineFun_def]
  refine iSup_congr fun i ↦ ?_
  rw [linfAffineRecovery_def, map_add, map_sum]
  exact congrArg (γᵢ i c₀ + ·)
    (Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm])

private noncomputable def triangleConstraints : Fin 3 → PiLp 1 (fun _ : Fin 2 ↦ ℝ)
  | 0 => WithLp.toLp 1 (fun j ↦ if j = 0 then (-1 : ℝ) else 0)
  | 1 => WithLp.toLp 1 (fun j ↦ if j = 1 then (-1 : ℝ) else 0)
  | 2 => WithLp.toLp 1 (fun _ ↦ (1 : ℝ))

private lemma triangleConstraints_zero :
    triangleConstraints 0 = WithLp.toLp 1 (fun j : Fin 2 ↦ if j = 0 then (-1 : ℝ) else 0) := rfl

private lemma triangleConstraints_one :
    triangleConstraints 1 = WithLp.toLp 1 (fun j : Fin 2 ↦ if j = 1 then (-1 : ℝ) else 0) := rfl

private lemma triangleConstraints_two :
    triangleConstraints 2 = WithLp.toLp 1 (fun _ : Fin 2 ↦ (1 : ℝ)) := rfl

private lemma mem_trianglePolytope_iff (f : PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :
    f ∈ polytopeModel triangleConstraints ↔ -f 0 ≤ 1 ∧ -f 1 ≤ 1 ∧ f 0 + f 1 ≤ 1 := by
  rw [mem_polytopeModel_iff]
  constructor
  · intro hf
    have h0 := hf 0; have h1 := hf 1; have h2 := hf 2
    rw [triangleConstraints_zero] at h0
    rw [triangleConstraints_one] at h1
    rw [triangleConstraints_two] at h2
    simp only [linfPairing_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero] at h0
    simp only [linfPairing_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one] at h1
    simp only [linfPairing_apply, Fin.sum_univ_two, Fin.isValue] at h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₀, h₁, h₂⟩ ℓ
    fin_cases ℓ
    · change linfPairing (triangleConstraints 0) f ≤ 1; rw [triangleConstraints_zero]
      simp only [linfPairing_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        one_ne_zero]; linarith
    · change linfPairing (triangleConstraints 1) f ≤ 1; rw [triangleConstraints_one]
      simp only [linfPairing_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        zero_ne_one]; linarith
    · change linfPairing (triangleConstraints 2) f ≤ 1; rw [triangleConstraints_two]
      simp only [linfPairing_apply, Fin.sum_univ_two, Fin.isValue]; linarith

/-- Explicit polytopal model in `ℓ_∞^2` (`K^{poly} = {f | -f 0 ≤ 1 ∧ -f 1 ≤ 1 ∧ f 0 + f 1 ≤ 1}`)
and sup-linear functional `γ(f) = max (-f 0) (-f 1)` (with `m = 0` observations) on which the
unique optimal recovery map `Δ^{opti}` for `Γ = id` achieves
`worstCaseError = intrinsicError = 3 / 2`, whereas its plug-in estimator `δ^{plug} = γ ∘ Δ^{opti}`
has `worstCaseError = 3 / 2 > 3 / 4 = intrinsicError` for `γ`. -/
theorem exists_polytopeModel_plugIn_gt_optimal :
    ∃ (a : Fin 3 → PiLp 1 (fun _ : Fin 2 ↦ ℝ)) (u : Fin 0 → PiLp 1 (fun _ : Fin 2 ↦ ℝ))
      (w : Fin 2 → PiLp 1 (fun _ : Fin 2 ↦ ℝ)) (c₀ : PiLp ∞ (fun _ : Fin 2 ↦ ℝ))
      (c : Fin 0 → PiLp ∞ (fun _ : Fin 2 ↦ ℝ)),
      let γ : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) → ℝ := fun f ↦ ⨆ i : Fin 2, linfPairing (w i) f
      let Δopti : (Fin 0 → ℝ) → PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := linfAffineRecovery c₀ c
      BddAbove ((fun f ↦ dist (id f) (Δopti (polytopeObs u f))) '' polytopeModel a) ∧
      worstCaseError (polytopeModel a) (polytopeObs u) id Δopti = 3 / 2 ∧
      intrinsicError (polytopeModel a) (polytopeObs u) id = 3 / 2 ∧
      (∀ Δ : (Fin 0 → ℝ) → PiLp ∞ (fun _ : Fin 2 ↦ ℝ),
        BddAbove ((fun f ↦ dist (id f) (Δ (polytopeObs u f))) '' polytopeModel a) →
        worstCaseError (polytopeModel a) (polytopeObs u) id Δ ≤
          intrinsicError (polytopeModel a) (polytopeObs u) id → Δ = Δopti) ∧
      BddAbove ((fun f ↦ dist (γ f) ((γ ∘ Δopti) (polytopeObs u f))) '' polytopeModel a) ∧
      intrinsicError (polytopeModel a) (polytopeObs u) γ = 3 / 4 ∧
      worstCaseError (polytopeModel a) (polytopeObs u) γ (γ ∘ Δopti) = 3 / 2 ∧
      intrinsicError (polytopeModel a) (polytopeObs u) γ <
        worstCaseError (polytopeModel a) (polytopeObs u) γ (γ ∘ Δopti) := by
  let a := triangleConstraints
  let u : Fin 0 → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := Fin.elim0
  let w : Fin 2 → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := fun
    | 0 => WithLp.toLp 1 (fun j ↦ if j = 0 then (-1 : ℝ) else 0)
    | 1 => WithLp.toLp 1 (fun j ↦ if j = 1 then (-1 : ℝ) else 0)
  let c₀ : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ (fun _ ↦ (1 / 2 : ℝ))
  let c : Fin 0 → PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := Fin.elim0
  let γ : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) → ℝ := fun f ↦ ⨆ i : Fin 2, linfPairing (w i) f
  let Δopti : (Fin 0 → ℝ) → PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := linfAffineRecovery c₀ c
  let v₀ : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ (fun _ ↦ (-1 : ℝ))
  let v₁ : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ (fun j ↦ if j = 0 then (2 : ℝ) else -1)
  let v₂ : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ (fun j ↦ if j = 0 then (-1 : ℝ) else 2)
  have hv₀ : v₀ ∈ polytopeModel a := by rw [mem_trianglePolytope_iff]; simp [v₀]; norm_num
  have hv₁ : v₁ ∈ polytopeModel a := by rw [mem_trianglePolytope_iff]; simp [v₁]; norm_num
  have hv₂ : v₂ ∈ polytopeModel a := by rw [mem_trianglePolytope_iff]; simp [v₂]; norm_num
  have hc₀_mem : c₀ ∈ polytopeModel a := by rw [mem_trianglePolytope_iff]; simp [c₀]; norm_num
  have hΔ_eq : ∀ y : Fin 0 → ℝ, Δopti y = c₀ := fun y ↦ by ext j; simp [Δopti, c₀]
  have hpt_id : ∀ f ∈ polytopeModel a, dist (id f) (Δopti (polytopeObs u f)) ≤ 3 / 2 := by
    intro f hf
    obtain ⟨h₀, h₁, h₂⟩ := (mem_trianglePolytope_iff f).mp hf
    rw [id_eq, hΔ_eq, dist_eq_norm, piLp_top_norm_le_iff (by norm_num : (0 : ℝ) ≤ 3 / 2),
      Fin.forall_fin_two]
    simp only [PiLp.sub_apply, c₀, Real.norm_eq_abs, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨hbdd_id, hwc_id_le⟩ :=
    (bddAbove_and_worstCaseError_le_iff (polytopeModel_nonempty a)).mpr hpt_id
  have heb_id_ge : (3 / 2 : ℝ) ≤ intrinsicError (polytopeModel a) (polytopeObs u) id := by
    have hle := dist_div_two_le_intrinsicError
      (bddAbove_intrinsicError_of_bddAbove_worstCaseError Δopti hbdd_id) hv₁ hv₀
      (Subsingleton.elim _ _)
    have hdist_v1_v0 : dist (id v₁) (id v₀) = 3 := by
      rw [id_eq, id_eq, dist_eq_norm]
      refine le_antisymm ?_ ?_
      · rw [piLp_top_norm_le_iff (by norm_num : (0 : ℝ) ≤ 3), Fin.forall_fin_two]
        simp [v₁, v₀]; norm_num
      · simpa [v₁, v₀] using
          (by norm_num : (3 : ℝ) ≤ |(2 : ℝ) - (-1)|).trans (PiLp.norm_apply_le (v₁ - v₀) 0)
    linarith
  have heb_id_eq : intrinsicError (polytopeModel a) (polytopeObs u) id = 3 / 2 :=
    le_antisymm ((intrinsicError_le_worstCaseError Δopti hbdd_id).trans hwc_id_le) heb_id_ge
  have hwc_id_eq : worstCaseError (polytopeModel a) (polytopeObs u) id Δopti = 3 / 2 :=
    le_antisymm hwc_id_le (heb_id_eq ▸ intrinsicError_le_worstCaseError Δopti hbdd_id)
  have huniq : ∀ Δ : (Fin 0 → ℝ) → PiLp ∞ (fun _ : Fin 2 ↦ ℝ),
      BddAbove ((fun f ↦ dist (id f) (Δ (polytopeObs u f))) '' polytopeModel a) →
      worstCaseError (polytopeModel a) (polytopeObs u) id Δ ≤
        intrinsicError (polytopeModel a) (polytopeObs u) id → Δ = Δopti := by
    intro Δ hbddΔ hleΔ
    have hbd : ∀ f ∈ polytopeModel a, ∀ y j, |f j - Δ y j| ≤ 3 / 2 := fun f hf y j ↦ by
      simpa [dist_eq_norm, Real.norm_eq_abs, Subsingleton.elim (polytopeObs u f) y] using
        (PiLp.norm_apply_le (f - Δ (polytopeObs u f)) j).trans
          ((dist_le_worstCaseError_of_mem hbddΔ hf).trans (hleΔ.trans heb_id_eq.le))
    ext y j
    fin_cases j
    · have h0 := abs_le.mp (hbd v₀ hv₀ y 0); have h1 := abs_le.mp (hbd v₁ hv₁ y 0)
      simp only [v₀, v₁, Fin.isValue, ↓reduceIte] at h0 h1
      rw [hΔ_eq]; change Δ y 0 = 1 / 2; linarith
    · have h0 := abs_le.mp (hbd v₀ hv₀ y 1); have h2 := abs_le.mp (hbd v₂ hv₂ y 1)
      simp only [v₀, v₂, Fin.isValue, one_ne_zero, ↓reduceIte] at h0 h2
      rw [hΔ_eq]; change Δ y 1 = 1 / 2; linarith
  have hγ_eq : ∀ f : PiLp ∞ (fun _ : Fin 2 ↦ ℝ), γ f = max (-f 0) (-f 1) := fun f ↦ by
    have h0 : linfPairing (w 0) f = -f 0 := by simp [w]
    have h1 : linfPairing (w 1) f = -f 1 := by simp [w]
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · fin_cases i
      · rw [h0]; exact le_max_left _ _
      · rw [h1]; exact le_max_right _ _
    · have hbdd_w : BddAbove (Set.range fun i : Fin 2 ↦ linfPairing (w i) f) :=
        Set.Finite.bddAbove (Set.finite_range _)
      exact max_le (h0 ▸ le_ciSup hbdd_w 0) (h1 ▸ le_ciSup hbdd_w 1)
  have hγ_bounds : ∀ f ∈ polytopeModel a, -1 / 2 ≤ γ f ∧ γ f ≤ 1 := fun f hf ↦ by
    obtain ⟨h₀, h₁, h₂⟩ := (mem_trianglePolytope_iff f).mp hf
    rw [hγ_eq]
    refine ⟨?_, max_le h₀ h₁⟩
    rcases le_total (-f 0) (-f 1) with hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; linarith
  have hγ_v0 : γ v₀ = 1 := by simp [hγ_eq, v₀]
  have hγ_c0 : γ c₀ = -1 / 2 := by simp [hγ_eq, c₀]; norm_num
  have hpt_plug : ∀ f ∈ polytopeModel a,
      dist (γ f) ((γ ∘ Δopti) (polytopeObs u f)) ≤ 3 / 2 := fun f hf ↦ by
    obtain ⟨hlo, hhi⟩ := hγ_bounds f hf
    simp only [Function.comp_apply, hΔ_eq, hγ_c0, Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hbdd_plug, hwc_plug_le⟩ :=
    (bddAbove_and_worstCaseError_le_iff (polytopeModel_nonempty a)).mpr hpt_plug
  have hwc_plug_ge : (3 / 2 : ℝ) ≤
      worstCaseError (polytopeModel a) (polytopeObs u) γ (γ ∘ Δopti) := by
    have hle := dist_le_worstCaseError_of_mem hbdd_plug hv₀
    have hval : dist (γ v₀) ((γ ∘ Δopti) (polytopeObs u v₀)) = 3 / 2 := by
      simp only [Function.comp_apply, hΔ_eq, hγ_v0, hγ_c0, Real.dist_eq]; norm_num
    linarith
  have hwc_plug_eq : worstCaseError (polytopeModel a) (polytopeObs u) γ (γ ∘ Δopti) = 3 / 2 :=
    le_antisymm hwc_plug_le hwc_plug_ge
  have heb_γ_le : intrinsicError (polytopeModel a) (polytopeObs u) γ ≤ 3 / 4 := by
    rw [intrinsicError_def]
    refine csSup_le ⟨0, ⟨(0, 0),
      mem_sameObsPairs_iff.mpr ⟨zero_mem_polytopeModel a, zero_mem_polytopeModel a, rfl⟩,
      by simp⟩⟩ ?_
    rintro _ ⟨⟨f', f''⟩, hp, rfl⟩
    obtain ⟨hf', hf'', _⟩ := mem_sameObsPairs_iff.mp hp
    dsimp only at hf' hf'' ⊢
    obtain ⟨hlo', hhi'⟩ := hγ_bounds f' hf'
    obtain ⟨hlo'', hhi''⟩ := hγ_bounds f'' hf''
    rw [Real.dist_eq]
    have habs : |γ f' - γ f''| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have heb_γ_ge : (3 / 4 : ℝ) ≤ intrinsicError (polytopeModel a) (polytopeObs u) γ := by
    have hle := dist_div_two_le_intrinsicError
      (bddAbove_intrinsicError_of_bddAbove_worstCaseError (γ ∘ Δopti) hbdd_plug) hv₀ hc₀_mem
      (Subsingleton.elim _ _)
    have hval : dist (γ v₀) (γ c₀) / 2 = 3 / 4 := by rw [hγ_v0, hγ_c0, Real.dist_eq]; norm_num
    linarith
  have heb_γ_eq : intrinsicError (polytopeModel a) (polytopeObs u) γ = 3 / 4 :=
    le_antisymm heb_γ_le heb_γ_ge
  exact ⟨a, u, w, c₀, c, hbdd_id, hwc_id_eq, heb_id_eq, huniq, hbdd_plug, heb_γ_eq,
    hwc_plug_eq, by linarith⟩

end FullApproxAndPlugIn

/-! ### 2. Unconditional non-degenerate joint-hypothesis witness for polytopal LPs -/

section NonVacuityWitness

/-- Explicit unconditional non-degenerate joint-hypothesis witness in `ℓ_∞^2` (`N = 2`, `m = 1`,
`L = Fin 3`, `I = Fin 2`, `0 < intrinsicError`) instantiating `exists_optimal_polytopeOptLP`,
`optimal_supAffine_of_isLeast_polytopeOptLP`, `worstCaseError_polytopeModel_supAffineFun_eq_sInf`,
and `exists_optimal_polytopeFullApproxLP`. -/
theorem polytopeLP_nonvacuity_witness :
    let a : Fin 3 → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := fun
      | 0 => WithLp.toLp 1 (fun j ↦ if j = 0 then (-1 : ℝ) else 0)
      | 1 => WithLp.toLp 1 (fun j ↦ if j = 1 then (-1 : ℝ) else 0)
      | 2 => WithLp.toLp 1 (fun _ ↦ (1 : ℝ))
    let u : Fin 1 → PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
      fun _ ↦ WithLp.toLp 1 (Pi.single 0 (1 : ℝ))
    let w : Fin 2 → PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
      fun i ↦ WithLp.toLp 1 (Pi.single i (1 : ℝ))
    let γ : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) → ℝ := fun f ↦ ⨆ i : Fin 2, linfPairing (w i) f
    BddAbove ((fun p : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) × PiLp ∞ (fun _ : Fin 2 ↦ ℝ) ↦
        dist (γ p.1) (γ p.2) / 2) '' sameObsPairs (polytopeModel a) (polytopeObs u)) ∧
      0 < intrinsicError (polytopeModel a) (polytopeObs u) γ ∧
      (∃ (eHat : ℝ) (eHat' eHat'' : Fin 2 → ℝ) (cHat : Fin 2 → Fin 1 → ℝ)
          (σHat : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) (sHat tHat : Fin 2 → Fin 3 → ℝ),
        IsPolytopeOptLPFeasible a u w eHat eHat' eHat'' cHat σHat sHat tHat ∧
        IsLeast {e : ℝ | ∃ e' e'' c σ s t, IsPolytopeOptLPFeasible a u w e e' e'' c σ s t} eHat ∧
        eHat = intrinsicError (polytopeModel a) (polytopeObs u) γ ∧
        BddAbove ((fun f ↦ dist (γ f)
          (supAffineFun (fun i ↦ eHat - eHat'' i) cHat (polytopeObs u f))) '' polytopeModel a) ∧
        worstCaseError (polytopeModel a) (polytopeObs u) γ
            (supAffineFun (fun i ↦ eHat - eHat'' i) cHat) =
          intrinsicError (polytopeModel a) (polytopeObs u) γ ∧
        worstCaseError (polytopeModel a) (polytopeObs u) γ
            (supAffineFun (fun i ↦ eHat - eHat'' i) cHat) =
          sInf {e : ℝ | ∃ σ τ s t,
            IsPolytopeFixedLPFeasible a u w (fun i ↦ eHat - eHat'' i) cHat e σ τ s t}) ∧
      BddAbove ((fun p : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) × PiLp ∞ (fun _ : Fin 2 ↦ ℝ) ↦
        dist (id p.1) (id p.2) / 2) '' sameObsPairs (polytopeModel a) (polytopeObs u)) ∧
      0 < intrinsicError (polytopeModel a) (polytopeObs u) id ∧
      (∃ (c₀ : PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) (c : Fin 1 → PiLp ∞ (fun _ : Fin 2 ↦ ℝ))
          (s t : Fin 2 → Fin 3 → ℝ),
        IsPolytopeFullApproxLPFeasible a u
          (intrinsicError (polytopeModel a) (polytopeObs u) id) c₀ c s t ∧
        IsLeast {e : ℝ | ∃ c₀' c' s' t', IsPolytopeFullApproxLPFeasible a u e c₀' c' s' t'}
          (intrinsicError (polytopeModel a) (polytopeObs u) id) ∧
        worstCaseError (polytopeModel a) (polytopeObs u) id (linfAffineRecovery c₀ c) =
          intrinsicError (polytopeModel a) (polytopeObs u) id) := by
  intro a u w γ
  have ha_eq : a = triangleConstraints := funext fun ℓ ↦ by fin_cases ℓ <;> rfl
  have ha_mem : ∀ f : PiLp ∞ (fun _ : Fin 2 ↦ ℝ),
      f ∈ polytopeModel a ↔ -f 0 ≤ 1 ∧ -f 1 ≤ 1 ∧ f 0 + f 1 ≤ 1 := by
    rw [ha_eq]; exact mem_trianglePolytope_iff
  have hcoord : ∀ f ∈ polytopeModel a, |f 0| ≤ 2 ∧ |f 1| ≤ 2 := fun f hf ↦ by
    obtain ⟨h₀, h₁, h₂⟩ := (ha_mem f).mp hf
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hγ_eq : ∀ f : PiLp ∞ (fun _ : Fin 2 ↦ ℝ), γ f = max (f 0) (f 1) := fun f ↦ by
    have hbdd_w : BddAbove (Set.range fun i : Fin 2 ↦ linfPairing (w i) f) :=
      Set.Finite.bddAbove (Set.finite_range _)
    have hw0 : linfPairing (w 0) f = f 0 := linfPairing_single_one 0 f
    have hw1 : linfPairing (w 1) f = f 1 := linfPairing_single_one 1 f
    refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
    · fin_cases i
      · exact hw0.le.trans (le_max_left (f 0) (f 1))
      · exact hw1.le.trans (le_max_right (f 0) (f 1))
    · exact hw0 ▸ le_ciSup hbdd_w 0
    · exact hw1 ▸ le_ciSup hbdd_w 1
  have hγ_abs : ∀ f ∈ polytopeModel a, |γ f| ≤ 2 := fun f hf ↦ by
    obtain ⟨hf0, hf1⟩ := hcoord f hf
    rw [hγ_eq, abs_le]
    exact ⟨(abs_le.mp hf0).1.trans (le_max_left _ _),
      max_le (abs_le.mp hf0).2 (abs_le.mp hf1).2⟩
  have hbdd_eb : BddAbove ((fun p : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) × PiLp ∞ (fun _ : Fin 2 ↦ ℝ) ↦
      dist (γ p.1) (γ p.2) / 2) '' sameObsPairs (polytopeModel a) (polytopeObs u)) :=
    ⟨2, by
      rintro _ ⟨⟨f', f''⟩, hp, rfl⟩
      obtain ⟨hf', hf'', _⟩ := mem_sameObsPairs_iff.mp hp
      dsimp only; rw [Real.dist_eq]
      linarith [abs_sub (γ f') (γ f''), hγ_abs f' hf', hγ_abs f'' hf'']⟩
  have hbdd_id : BddAbove ((fun p : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) × PiLp ∞ (fun _ : Fin 2 ↦ ℝ) ↦
      dist (id p.1) (id p.2) / 2) '' sameObsPairs (polytopeModel a) (polytopeObs u)) :=
    ⟨2, by
      rintro _ ⟨⟨f', f''⟩, hp, rfl⟩
      obtain ⟨hf', hf'', _⟩ := mem_sameObsPairs_iff.mp hp
      dsimp only; rw [id_eq, id_eq, dist_eq_norm]
      have hnorm : ‖f' - f''‖ ≤ 4 := by
        rw [piLp_top_norm_le_iff (by norm_num : (0 : ℝ) ≤ 4), Fin.forall_fin_two]
        obtain ⟨h0', h1'⟩ := hcoord f' hf'
        obtain ⟨h0'', h1''⟩ := hcoord f'' hf''
        simp only [PiLp.sub_apply, Real.norm_eq_abs]
        exact ⟨by linarith [abs_sub (f' 0) (f'' 0)], by linarith [abs_sub (f' 1) (f'' 1)]⟩
      linarith⟩
  let fPos : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ (fun j ↦ if j = 0 then (0 : ℝ) else 1)
  let fNeg : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ (fun j ↦ if j = 0 then (0 : ℝ) else -1)
  have hfPos : fPos ∈ polytopeModel a := by rw [ha_mem]; simp [fPos]
  have hfNeg : fNeg ∈ polytopeModel a := by rw [ha_mem]; simp [fNeg]
  have hobs : polytopeObs u fPos = polytopeObs u fNeg := by
    ext k; simp [polytopeObs_apply, u, fPos, fNeg]
  have hγ_pos : 0 < intrinsicError (polytopeModel a) (polytopeObs u) γ := by
    have hle := dist_div_two_le_intrinsicError hbdd_eb hfPos hfNeg hobs
    have hval : dist (γ fPos) (γ fNeg) / 2 = 1 / 2 := by
      rw [hγ_eq, hγ_eq, Real.dist_eq]; simp [fPos, fNeg]
    linarith
  have hid_pos : 0 < intrinsicError (polytopeModel a) (polytopeObs u) id := by
    have hle := dist_div_two_le_intrinsicError hbdd_id hfPos hfNeg hobs
    have hdist : (2 : ℝ) ≤ dist (id fPos) (id fNeg) := by
      rw [id_eq, id_eq, dist_eq_norm]
      simpa [fPos, fNeg] using
        (by norm_num : (2 : ℝ) ≤ |(1 : ℝ) - (-1)|).trans (PiLp.norm_apply_le (fPos - fNeg) 1)
    linarith
  obtain ⟨⟨eHat', eHat'', cHat, σHat, sHat, tHat, hfeas⟩, hmin, _⟩ :=
    exists_optimal_polytopeOptLP a u w hbdd_eb
  obtain ⟨heq, hbdd_wc, hwc_eq⟩ :=
    optimal_supAffine_of_isLeast_polytopeOptLP hbdd_eb hfeas hmin
  have hfixed_eq := worstCaseError_polytopeModel_supAffineFun_eq_sInf a u w
    (fun i ↦ intrinsicError (polytopeModel a) (polytopeObs u) γ - eHat'' i) cHat hbdd_wc
  obtain ⟨⟨c₀, cFull, sFull, tFull, hfeas_full, _, hwc_full⟩, hmin_full, _⟩ :=
    exists_optimal_polytopeFullApproxLP a u hbdd_id
  exact ⟨hbdd_eb, hγ_pos,
    ⟨intrinsicError (polytopeModel a) (polytopeObs u) γ, eHat', eHat'', cHat, σHat, sHat, tHat,
      hfeas, hmin, heq, hbdd_wc, hwc_eq, hfixed_eq⟩,
    hbdd_id, hid_pos, ⟨c₀, cFull, sFull, tFull, hfeas_full, hmin_full, hwc_full⟩⟩

end NonVacuityWitness

end Papers.arxiv_2512_20826

end
