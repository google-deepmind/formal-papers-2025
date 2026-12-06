module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoonbok Lee, Łukasz Pańkowski,
   "Universality of the zeta function in short intervals", arXiv:2502.15364 (v1),
   https://arxiv.org/abs/2502.15364, DOI: https://doi.org/10.1007/s11139-025-01144-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2502_15364.KroneckerWeyl

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Short-Interval Kronecker–Weyl Discretization and Curve Ergodic Theorem

This module formalizes the grid-cube discretization of Jordan-measurable sets, the short-interval
Kronecker–Weyl theorem, and the uniform ergodic theorem along curves uniformly distributed modulo
$1$ in short intervals from Section 2 of Yoonbok Lee and Łukasz Pańkowski (`arXiv:2502.15364v1`,
*Universality of the zeta function in short intervals*):

* **Short-interval Kronecker–Weyl theorem**:
  `Papers.«arxiv-2502.15364».tendsto_shortInterval_of_isUnifDistModOneShort_of_isJordanMeasurable`
  and `Papers.«arxiv-2502.15364».tendsto_shortInterval_kroneckerWeyl`.
* **Uniform ergodic theorem on short-interval curves**:
  `Papers.«arxiv-2502.15364».tendstoUniformlyOn_shortInterval_curve_integral`.

## Main declarations

* `Papers.«arxiv-2502.15364».tendsto_shortInterval_of_isUnifDistModOneShort_of_isJordanMeasurable`
* `Papers.«arxiv-2502.15364».tendsto_shortInterval_kroneckerWeyl`
* `Papers.«arxiv-2502.15364».tendstoUniformlyOn_shortInterval_curve_integral`

## Source correspondence

* `main.tex`, Section 2 (`\label{lem:KroneckerWeyl}`, lines
  194–199): `tendsto_shortInterval_of_isUnifDistModOneShort_of_isJordanMeasurable` and
  `tendsto_shortInterval_kroneckerWeyl`.
* `main.tex`, Section 2 (`\label{lem:unifDistCurv}`, lines
  203–209): `tendstoUniformlyOn_shortInterval_curve_integral`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

namespace Papers.arxiv_2502_15364

/-! ### 1. Grid-Cube Discretization and Short-Interval Kronecker–Weyl Theorem -/

private lemma tendsto_shortInterval_fract_eq_zero_density {n : ℕ} {γ : ℝ → (Fin n → ℝ)}
    {H : ℝ → ℝ} (hγ_ud : IsUnifDistModOneShort γ H) (j₀ : Fin n) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun T : ℝ ↦
      (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) | Int.fract (γ τ j₀) = c})
      atTop (𝓝 0) := by
  have hH_pos := eventually_pos_of_isUnifDistModOneShort hγ_ud
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  set a₀ : ℝ := if c ≤ 1 / 2 then c else c - δ
  set b₀ : ℝ := if c ≤ 1 / 2 then c + δ else c
  let a : Fin n → ℝ := fun j ↦ if j = j₀ then a₀ else 0
  let b : Fin n → ℝ := fun j ↦ if j = j₀ then b₀ else 1
  have hab : ∀ j : Fin n, 0 ≤ a j ∧ a j < b j ∧ b j ≤ 1 := fun j ↦ by
    dsimp only [a, b, a₀, b₀]; split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
  have hprod_eq : (∏ j : Fin n, (b j - a j)) = δ := by
    have hterm : ∀ j : Fin n, b j - a j = if j = j₀ then δ else 1 := fun j ↦ by
      dsimp only [a, b, a₀, b₀]; split_ifs <;> ring
    simp only [hterm, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hbox := (isUnifDistModOneShort_def γ H).mp hγ_ud a b hab
  rw [hprod_eq] at hbox
  have hlt := (tendsto_order.mp hbox).2 ε ((min_le_left _ _).trans_lt (half_lt_self hε))
  filter_upwards [hH_pos, hlt] with T hHT hT_lt
  have hsub : {τ ∈ Icc T (T + H T) | Int.fract (γ τ j₀) = c} ⊆
      {τ ∈ Icc T (T + H T) | MemModOne (γ τ) (Set.pi Set.univ fun j ↦ Icc (a j) (b j))} := by
    intro τ ⟨hτI, hτc⟩
    refine ⟨hτI, (memModOne_def _ _).mpr ⟨fun j ↦ ⌊γ τ j⌋, fun j _ ↦ ?_⟩⟩
    change Int.fract (γ τ j) ∈ Icc (a j) (b j)
    dsimp only [a, b, a₀, b₀]; split_ifs with hj
    · subst hj; rw [hτc]; exact ⟨le_rfl, by linarith⟩
    · subst hj; rw [hτc]; exact ⟨by linarith, le_rfl⟩
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hfin : volume {τ ∈ Icc T (T + H T) |
      MemModOne (γ τ) (Set.pi Set.univ fun j ↦ Icc (a j) (b j))} ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (Set.sep_subset _ _)) measure_Icc_lt_top).ne
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hHT.le) measureReal_nonneg)]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) (inv_nonneg.mpr hHT.le)).trans_lt
    hT_lt

private noncomputable def gridCube {n : ℕ} (N : ℕ) (m : Fin n → Fin N) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun j ↦ Icc ((m j : ℝ) / (N : ℝ)) (((m j : ℕ) + 1 : ℝ) / (N : ℝ))

private noncomputable def openGridCube {n : ℕ} (N : ℕ) (m : Fin n → Fin N) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun j ↦ Ioo ((m j : ℝ) / (N : ℝ)) (((m j : ℕ) + 1 : ℝ) / (N : ℝ))

private noncomputable def gridCenter {n : ℕ} (N : ℕ) (m : Fin n → Fin N) : Fin n → ℝ :=
  fun j ↦ ((m j : ℝ) + 1 / 2) / (N : ℝ)

private def gridBoundary (n N : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∃ (j : Fin n) (r : Fin (N + 1)), x j = (r : ℝ) / (N : ℝ)}

private lemma openGridCube_subset_gridCube {n N : ℕ} (m : Fin n → Fin N) :
    openGridCube N m ⊆ gridCube N m := fun _ hx j hj ↦ Ioo_subset_Icc_self (hx j hj)

private lemma gridCube_subset_unitCube {n N : ℕ} (hN : 1 ≤ N) (m : Fin n → Fin N) :
    gridCube N m ⊆ unitCube n := fun _ hx ↦ mem_unitCube.mpr fun j ↦ by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨hlo, hhi⟩ := hx j (Set.mem_univ j)
  exact ⟨(div_nonneg (Nat.cast_nonneg _) hN_pos.le).trans hlo,
    hhi.trans ((div_le_one hN_pos).mpr (by exact_mod_cast (m j).2))⟩

private lemma gridCenter_mem_gridCube {n N : ℕ} (hN : 1 ≤ N) (m : Fin n → Fin N) :
    gridCenter N m ∈ gridCube N m := fun _ _ ↦ by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  constructor <;> exact div_le_div_of_nonneg_right (by linarith) hN_pos.le

private lemma dist_le_inv_of_mem_gridCube {n N : ℕ} (hN : 1 ≤ N) {m : Fin n → Fin N}
    {x y : Fin n → ℝ} (hx : x ∈ gridCube N m) (hy : y ∈ gridCube N m) :
    dist x y ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  refine (dist_pi_le_iff (by positivity)).mpr fun j ↦ ?_
  obtain ⟨hx1, hx2⟩ := hx j (Set.mem_univ j)
  obtain ⟨hy1, hy2⟩ := hy j (Set.mem_univ j)
  rw [Real.dist_eq, abs_le]
  have hlen : (((m j : ℕ) + 1 : ℝ) / (N : ℝ)) - ((m j : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := by ring
  exact ⟨by linarith, by linarith⟩

private lemma disjoint_openGridCube {n N : ℕ} (hN : 1 ≤ N) {m₁ m₂ : Fin n → Fin N}
    (hne : m₁ ≠ m₂) :
    Disjoint (openGridCube N m₁) (openGridCube N m₂) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [Set.disjoint_left]; intro x hx1 hx2; apply hne; ext j
  obtain ⟨h1lo, h1hi⟩ := hx1 j (Set.mem_univ j)
  obtain ⟨h2lo, h2hi⟩ := hx2 j (Set.mem_univ j)
  by_contra hj
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hle : (((m₁ j : ℕ) + 1 : ℝ) / (N : ℝ)) ≤ (m₂ j : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hN_pos.le
    linarith
  · have hle : (((m₂ j : ℕ) + 1 : ℝ) / (N : ℝ)) ≤ (m₁ j : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgt) hN_pos.le
    linarith

private lemma volume_openGridCube {n N : ℕ} (hN : 1 ≤ N) (m : Fin n → Fin N) :
    volume (openGridCube N m) = ENNReal.ofReal ((1 / (N : ℝ)) ^ n) ∧
      volume.real (openGridCube N m) = (1 / (N : ℝ)) ^ n := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hvol : volume (openGridCube N m) = ENNReal.ofReal ((1 / (N : ℝ)) ^ n) := by
    rw [openGridCube, MeasureTheory.volume_pi_pi]
    have hfac : ∀ j : Fin n,
        volume (Ioo ((m j : ℝ) / (N : ℝ)) (((m j : ℕ) + 1 : ℝ) / (N : ℝ))) =
          ENNReal.ofReal (1 / (N : ℝ)) := fun j ↦ by rw [Real.volume_Ioo]; congr 1; ring
    simp_rw [hfac]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity)]
  exact ⟨hvol, by rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]⟩

private lemma volume_gridBoundary (n N : ℕ) : volume (gridBoundary n N) = 0 := by
  have hsub : gridBoundary n N ⊆
      ⋃ (j : Fin n) (r : Fin (N + 1)),
        Set.pi Set.univ (fun k : Fin n ↦ if k = j then {((r : ℝ) / (N : ℝ))} else Set.univ) := by
    rintro x ⟨j, r, hjr⟩
    refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨r, fun k _ ↦ ?_⟩⟩
    dsimp only; split_ifs with hkj
    · subst hkj; exact hjr
    · trivial
  refine measure_mono_null hsub (measure_iUnion_null fun j ↦ measure_iUnion_null fun _ ↦ ?_)
  rw [MeasureTheory.volume_pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma tendsto_shortInterval_gridBoundary_zero {n N : ℕ} (hN : 1 ≤ N)
    {γ : ℝ → (Fin n → ℝ)} {H : ℝ → ℝ} (hγ_ud : IsUnifDistModOneShort γ H) :
    Tendsto (fun T : ℝ ↦
      (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) | fractVec (γ τ) ∈ gridBoundary n N})
      atTop (𝓝 0) := by
  have hH_pos := eventually_pos_of_isUnifDistModOneShort hγ_ud
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let g : Fin n × Fin (N + 1) → ℝ → ℝ := fun p T ↦
    (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) | Int.fract (γ τ p.1) = (p.2 : ℝ) / (N : ℝ)}
  have hsum_tend : Tendsto (fun T : ℝ ↦ ∑ p : Fin n × Fin (N + 1), g p T) atTop (𝓝 0) := by
    simpa [g] using tendsto_finsetSum Finset.univ fun (p : Fin n × Fin (N + 1)) _ ↦
      tendsto_shortInterval_fract_eq_zero_density hγ_ud p.1
        (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
        ((div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ p.2.2))
  refine squeeze_zero' ?_ ?_ hsum_tend
  · filter_upwards [hH_pos] with T hHT
    exact mul_nonneg (inv_nonneg.mpr hHT.le) measureReal_nonneg
  · filter_upwards [hH_pos] with T hHT
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hHT.le)
    have hcov : {τ ∈ Icc T (T + H T) | fractVec (γ τ) ∈ gridBoundary n N} ⊆
        ⋃ p ∈ (Finset.univ : Finset (Fin n × Fin (N + 1))),
          {τ ∈ Icc T (T + H T) | Int.fract (γ τ p.1) = (p.2 : ℝ) / (N : ℝ)} := by
      rintro τ ⟨hτI, j, r, hjr⟩; rw [fractVec_apply] at hjr
      exact Set.mem_biUnion (Finset.mem_univ (j, r)) ⟨hτI, hjr⟩
    have hfin_u : volume (⋃ p ∈ (Finset.univ : Finset (Fin n × Fin (N + 1))),
        {τ ∈ Icc T (T + H T) | Int.fract (γ τ p.1) = (p.2 : ℝ) / (N : ℝ)}) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (t := Icc T (T + H T)) fun _ hτ ↦ by
        rcases Set.mem_iUnion₂.mp hτ with ⟨p, -, hp⟩; exact hp.1) measure_Icc_lt_top).ne
    exact (measureReal_mono hcov hfin_u).trans (measureReal_biUnion_finset_le _ _)

private lemma memModOne_iff_fractVec_mem_of_forall_fract_ne_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, Int.fract (x j) ≠ 0) {S : Set (Fin n → ℝ)} (hS : S ⊆ unitCube n) :
    MemModOne x S ↔ fractVec x ∈ S := by
  rw [memModOne_def]; constructor
  · rintro ⟨k, hk⟩
    have hcube := mem_unitCube.mp (hS hk)
    have heq : (fun i ↦ x i - (k i : ℝ)) = fractVec x := by
      ext j; rw [fractVec_apply]
      have hf0 : 0 < Int.fract (x j) := lt_of_le_of_ne (Int.fract_nonneg (x j)) (hx j).symm
      have hf1 : Int.fract (x j) < 1 := Int.fract_lt_one (x j)
      obtain ⟨h0, h1⟩ := hcube j
      have hdecomp : x j - (k j : ℝ) = Int.fract (x j) + ((⌊x j⌋ : ℝ) - (k j : ℝ)) := by
        rw [Int.fract]; ring
      have hlt1 : (-1 : ℤ) < ⌊x j⌋ - k j :=
        (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
      have hlt2 : ⌊x j⌋ - k j < 1 :=
        (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
      have hkjR : (⌊x j⌋ : ℝ) - (k j : ℝ) = 0 := by exact_mod_cast (show ⌊x j⌋ - k j = 0 by omega)
      rw [hdecomp, hkjR, add_zero]
    rwa [← heq]
  · intro hfx; refine ⟨fun i ↦ ⌊x i⌋, ?_⟩
    convert hfx using 1; ext i; rw [fractVec_apply, Int.fract]

private lemma fract_ne_zero_of_notMem_gridBoundary {n N : ℕ} {x : Fin n → ℝ}
    (hx : fractVec x ∉ gridBoundary n N) (j : Fin n) :
    Int.fract (x j) ≠ 0 := fun h0 ↦
  hx ⟨j, ⟨0, Nat.zero_lt_succ N⟩, by simp [fractVec_apply, h0]⟩

private lemma exists_openGridCube_of_mem_unitCube_of_notMem_gridBoundary {n N : ℕ} (hN : 1 ≤ N)
    {x : Fin n → ℝ} (hx_cube : x ∈ unitCube n) (hx_bd : x ∉ gridBoundary n N) :
    ∃ m : Fin n → Fin N, x ∈ openGridCube N m := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [mem_unitCube] at hx_cube
  have hcoord : ∀ j : Fin n, ∃ mj : Fin N,
      x j ∈ Ioo ((mj : ℝ) / (N : ℝ)) (((mj : ℕ) + 1 : ℝ) / (N : ℝ)) := fun j ↦ by
    obtain ⟨h0, h1⟩ := hx_cube j
    have hlt1 : x j < 1 := lt_of_le_of_ne h1 fun heq ↦ hx_bd ⟨j, ⟨N, Nat.lt_succ_self N⟩, by
      simp [heq, hN_pos.ne']⟩
    set k : ℕ := ⌊(N : ℝ) * x j⌋.toNat
    have hfl_nn : 0 ≤ ⌊(N : ℝ) * x j⌋ := Int.floor_nonneg.mpr (mul_nonneg hN_pos.le h0)
    have hfl_lt : ⌊(N : ℝ) * x j⌋ < (N : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast (by nlinarith : (N : ℝ) * x j < (N : ℝ)))
    have hk_lt : k < N := by dsimp only [k]; omega
    have hk_cast : (k : ℝ) = (⌊(N : ℝ) * x j⌋ : ℝ) := by
      dsimp only [k]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hlo_le : (k : ℝ) / (N : ℝ) ≤ x j := by
      rw [div_le_iff₀ hN_pos, hk_cast, mul_comm]; exact Int.floor_le _
    refine ⟨⟨k, hk_lt⟩,
      lt_of_le_of_ne hlo_le fun heq ↦ hx_bd ⟨j, ⟨k, Nat.lt_succ_of_lt hk_lt⟩, heq.symm⟩,
      (lt_div_iff₀ hN_pos).mpr (by rw [hk_cast, mul_comm]; exact Int.lt_floor_add_one _)⟩
  choose m hm using hcoord; exact ⟨m, fun j _ ↦ hm j⟩

private lemma mem_openGridCube_iff_mem_gridCube_of_notMem_gridBoundary {n N : ℕ}
    {x : Fin n → ℝ} (hx_bd : x ∉ gridBoundary n N) (m : Fin n → Fin N) :
    x ∈ openGridCube N m ↔ x ∈ gridCube N m := by
  refine ⟨fun hx ↦ openGridCube_subset_gridCube m hx, fun hx j _ ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hx j (Set.mem_univ j)
  refine ⟨lt_of_le_of_ne hlo fun heq ↦ hx_bd ⟨j, ⟨(m j).1, Nat.lt_succ_of_lt (m j).2⟩, heq.symm⟩,
    lt_of_le_of_ne hhi fun heq ↦ hx_bd ⟨j, ⟨(m j).1 + 1, Nat.succ_lt_succ (m j).2⟩, by
      simpa using heq⟩⟩

private lemma tendsto_shortInterval_openGridCube_good {n N : ℕ} (hN : 1 ≤ N)
    {γ : ℝ → (Fin n → ℝ)} {H : ℝ → ℝ}
    (hγ_ud : IsUnifDistModOneShort γ H) (m : Fin n → Fin N) :
    Tendsto (fun T : ℝ ↦
      (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) |
        fractVec (γ τ) ∉ gridBoundary n N ∧ fractVec (γ τ) ∈ openGridCube N m})
      atTop (𝓝 ((1 / (N : ℝ)) ^ n)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hH_pos := eventually_pos_of_isUnifDistModOneShort hγ_ud
  have hbox := (isUnifDistModOneShort_def γ H).mp hγ_ud
    (fun j ↦ (m j : ℝ) / (N : ℝ)) (fun j ↦ (((m j : ℕ) + 1 : ℝ) / (N : ℝ))) fun j ↦
    ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
      div_lt_div_of_pos_right (by linarith) hN_pos,
      (div_le_one hN_pos).mpr (by exact_mod_cast (m j).2)⟩
  have hprod : (∏ j : Fin n, ((((m j : ℕ) + 1 : ℝ) / (N : ℝ)) - ((m j : ℝ) / (N : ℝ)))) =
      (1 / (N : ℝ)) ^ n := by
    have hsub : ∀ j : Fin n,
        (((m j : ℕ) + 1 : ℝ) / (N : ℝ)) - ((m j : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := fun _ ↦ by ring
    simp_rw [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod] at hbox
  have hdiff_tend : Tendsto (fun T : ℝ ↦
      (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) | MemModOne (γ τ) (gridCube N m)} -
        (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) |
          fractVec (γ τ) ∉ gridBoundary n N ∧ fractVec (γ τ) ∈ openGridCube N m})
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_shortInterval_gridBoundary_zero hN hγ_ud)
    filter_upwards [hH_pos] with T hHT
    set S_box : Set ℝ := {τ ∈ Icc T (T + H T) | MemModOne (γ τ) (gridCube N m)}
    set S_good : Set ℝ := {τ ∈ Icc T (T + H T) |
      fractVec (γ τ) ∉ gridBoundary n N ∧ fractVec (γ τ) ∈ openGridCube N m}
    set S_bd : Set ℝ := {τ ∈ Icc T (T + H T) | fractVec (γ τ) ∈ gridBoundary n N}
    have hsub1 : S_good ⊆ S_box := by
      rintro τ ⟨hτI, hτbd, hτop⟩; refine ⟨hτI, ?_⟩
      rw [memModOne_iff_fractVec_mem_of_forall_fract_ne_zero
        (fract_ne_zero_of_notMem_gridBoundary hτbd) (gridCube_subset_unitCube hN m)]
      exact openGridCube_subset_gridCube m hτop
    have hsub2 : S_box ⊆ S_good ∪ S_bd := by
      rintro τ ⟨hτI, hτm⟩
      by_cases hbd : fractVec (γ τ) ∈ gridBoundary n N
      · exact Or.inr ⟨hτI, hbd⟩
      · refine Or.inl ⟨hτI, hbd, ?_⟩
        rw [mem_openGridCube_iff_mem_gridCube_of_notMem_gridBoundary hbd m]
        exact (memModOne_iff_fractVec_mem_of_forall_fract_ne_zero
          (fract_ne_zero_of_notMem_gridBoundary hbd) (gridCube_subset_unitCube hN m)).mp hτm
    have hfin_box : volume S_box ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (by dsimp only [S_box]; exact fun _ h ↦ h.1))
        measure_Icc_lt_top).ne
    have hfin_u : volume (S_good ∪ S_bd) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (t := Icc T (T + H T)) (by
        dsimp only [S_good, S_bd]; rintro _ (h | h) <;> exact h.1)) measure_Icc_lt_top).ne
    have hle1 : volume.real S_good ≤ volume.real S_box := measureReal_mono hsub1 hfin_box
    have hle2 : volume.real S_box ≤ volume.real S_good + volume.real S_bd :=
      (measureReal_mono hsub2 hfin_u).trans (measureReal_union_le S_good S_bd)
    rw [← mul_sub, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hHT.le) (sub_nonneg.mpr hle1))]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hHT.le)
  have hlim := hbox.sub hdiff_tend; rw [sub_zero] at hlim
  exact hlim.congr fun T ↦ sub_sub_cancel _ _

private lemma exists_thickening_frontier_volume_lt {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsJordanMeasurable S) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, volume.real (Metric.thickening r (frontier S)) < ε ∧
      volume (Metric.thickening r (frontier S)) ≠ ⊤ := by
  obtain ⟨hbdd, hfr⟩ := (isJordanMeasurable_def S).mp hS
  let A : ℕ → Set (Fin n → ℝ) := fun k ↦ Metric.thickening (1 / ((k : ℝ) + 1)) (frontier S)
  have hA_fin : ∀ k : ℕ, volume (A k) ≠ ⊤ := fun k ↦
    (hbdd.closure.subset frontier_subset_closure).thickening.measure_lt_top.ne
  have hiInter : (⋂ k : ℕ, A k) = frontier S := by
    let s : Set ℝ := Set.range fun k : ℕ ↦ 1 / ((k : ℝ) + 1)
    have hcl := Metric.closure_eq_iInter_thickening' (frontier S) s
      (by rintro _ ⟨k, rfl⟩; exact one_div_pos.mpr (by positivity))
      fun δ hδ ↦ by
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
        have hr_lt : 1 / ((k : ℝ) + 1) < δ := (div_lt_iff₀ (by positivity)).mpr
          (by have := (div_lt_iff₀ hδ).mp (by linarith : 1 / δ < (k : ℝ) + 1); linarith)
        exact ⟨1 / ((k : ℝ) + 1), ⟨k, rfl⟩, one_div_pos.mpr (by positivity), hr_lt.le⟩
    rw [isClosed_frontier.closure_eq, Set.biInter_range] at hcl; exact hcl.symm
  have hlim := MeasureTheory.tendsto_measure_iInter_atTop (s := A)
    (fun _ ↦ Metric.isOpen_thickening.measurableSet.nullMeasurableSet)
    (fun _ _ hk ↦ Metric.thickening_mono (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1)) _) ⟨0, hA_fin 0⟩
  rw [hiInter, hfr] at hlim
  obtain ⟨k, hk⟩ :=
    ((tendsto_order.mp hlim).2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)).exists
  refine ⟨1 / ((k : ℝ) + 1), one_div_pos.mpr (by positivity), ?_, hA_fin k⟩
  rw [Measure.real]; exact (ENNReal.toReal_lt_of_lt_ofReal hk).trans_le le_rfl

private lemma gridCube_subset_thickening_frontier {n N : ℕ} (hN : 1 ≤ N) {S : Set (Fin n → ℝ)}
    {m : Fin n → Fin N} {r : ℝ} (hr : 1 / (N : ℝ) < r)
    (hnot_in : ¬ gridCube N m ⊆ interior S) (hmeet_cl : (gridCube N m ∩ closure S).Nonempty) :
    gridCube N m ⊆ Metric.thickening r (frontier S) := by
  have hmeet_fr : (gridCube N m ∩ frontier S).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcov : gridCube N m ⊆ interior S ∪ (closure S)ᶜ := fun x hx ↦ by
      by_cases hx_cl : x ∈ closure S
      · refine Or.inl ?_; by_contra hx_int
        exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hx_cl, hx_int⟩
      · exact Or.inr hx_cl
    have h1 : (gridCube N m ∩ interior S).Nonempty := by
      obtain ⟨x, hx_cube, hx_cl⟩ := hmeet_cl
      refine ⟨x, hx_cube, ?_⟩; by_contra hx_int
      exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx_cube, hx_cl, hx_int⟩
    have h2 : (gridCube N m ∩ (closure S)ᶜ).Nonempty := by
      obtain ⟨y, hy_cube, hy_nint⟩ : ∃ y ∈ gridCube N m, y ∉ interior S := by
        by_contra! hall; exact hnot_in hall
      exact ⟨y, hy_cube, fun hy_cl ↦
        Set.eq_empty_iff_forall_notMem.mp hemp y ⟨hy_cube, hy_cl, hy_nint⟩⟩
    obtain ⟨w, hw⟩ := (convex_pi fun _ _ ↦ convex_Icc _ _).isPreconnected (interior S) (closure S)ᶜ
      isOpen_interior isClosed_closure.isOpen_compl hcov h1 h2
    exact hw.2.2 (subset_closure (interior_subset hw.2.1))
  obtain ⟨z, hz_cube, hz_fr⟩ := hmeet_fr
  exact fun _ hx_cube ↦ Metric.mem_thickening_iff.mpr
    ⟨z, hz_fr, (dist_le_inv_of_mem_gridCube hN hx_cube hz_cube).trans_lt hr⟩

private lemma volume_real_biUnion_openGridCube {n N : ℕ} (hN : 1 ≤ N)
    (M : Finset (Fin n → Fin N)) :
    volume.real (⋃ m ∈ M, openGridCube N m) = (M.card : ℝ) * (1 / (N : ℝ)) ^ n := by
  rw [Measure.real, measure_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_openGridCube hN hne)
    (fun _ _ ↦ (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet)]
  simp_rw [(volume_openGridCube hN _).1]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)]

private lemma volume_real_le_card_hit_gridCube {n N : ℕ} (hN : 1 ≤ N)
    {S : Set (Fin n → ℝ)} (hS_sub : S ⊆ unitCube n) (M_hit : Finset (Fin n → Fin N))
    (hM_hit : ∀ x ∈ S, x ∉ gridBoundary n N →
      ∀ m : Fin n → Fin N, x ∈ openGridCube N m → m ∈ M_hit) :
    volume.real S ≤ (M_hit.card : ℝ) * (1 / (N : ℝ)) ^ n := by
  have hcube_fin : volume (unitCube n) ≠ ⊤ := by
    rw [unitCube_def]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).isBounded.measure_lt_top.ne
  have hcov : S ⊆ (⋃ m ∈ M_hit, openGridCube N m) ∪ gridBoundary n N := fun x hx ↦ by
    by_cases hbd : x ∈ gridBoundary n N
    · exact Or.inr hbd
    · obtain ⟨m, hxm⟩ :=
        exists_openGridCube_of_mem_unitCube_of_notMem_gridBoundary hN (hS_sub hx) hbd
      exact Or.inl (Set.mem_biUnion (hM_hit x hx hbd m hxm) hxm)
  have hfin_u : volume ((⋃ m ∈ M_hit, openGridCube N m) ∪ gridBoundary n N) ≠ ⊤ := by
    refine (measure_union_lt_top_iff.mpr
      ⟨?_, by rw [volume_gridBoundary]; exact ENNReal.zero_lt_top⟩).ne
    refine lt_of_le_of_lt (measure_mono (t := unitCube n) fun _ hx ↦ ?_) hcube_fin.lt_top
    rcases Set.mem_iUnion₂.mp hx with ⟨m, -, hxm⟩
    exact gridCube_subset_unitCube hN m (openGridCube_subset_gridCube m hxm)
  calc volume.real S
      ≤ volume.real (⋃ m ∈ M_hit, openGridCube N m) + volume.real (gridBoundary n N) :=
        (measureReal_mono hcov hfin_u).trans (measureReal_union_le _ _)
    _ = (M_hit.card : ℝ) * (1 / (N : ℝ)) ^ n := by
        rw [volume_real_biUnion_openGridCube hN M_hit, Measure.real, volume_gridBoundary,
          ENNReal.toReal_zero, add_zero]

private lemma card_sdiff_hit_in_mul_pow_lt {n N : ℕ} (hN : 1 ≤ N)
    {S : Set (Fin n → ℝ)} {r η : ℝ} (hr : 1 / (N : ℝ) < r)
    (hr_vol : volume.real (Metric.thickening r (frontier S)) < η)
    (hr_fin : volume (Metric.thickening r (frontier S)) ≠ ⊤)
    {M_in M_hit : Finset (Fin n → Fin N)}
    (hM_spec : ∀ m ∈ M_hit \ M_in,
      ¬ gridCube N m ⊆ interior S ∧ (gridCube N m ∩ closure S).Nonempty) :
    ((M_hit \ M_in).card : ℝ) * (1 / (N : ℝ)) ^ n < η := by
  rw [← volume_real_biUnion_openGridCube hN (M_hit \ M_in)]
  refine (measureReal_mono ?_ hr_fin).trans_lt hr_vol
  intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨m, hm, hxm⟩
  obtain ⟨hnot_in, hmeet_cl⟩ := hM_spec m hm
  exact gridCube_subset_thickening_frontier hN hr hnot_in hmeet_cl
    (openGridCube_subset_gridCube m hxm)

private lemma card_univ_fin_fin_mul_pow {n N : ℕ} (hN : 1 ≤ N) :
    ((Finset.univ : Finset (Fin n → Fin N)).card : ℝ) * (1 / (N : ℝ)) ^ n = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Nat.cast_pow, Fintype.card_fin]
  rw [← mul_pow, mul_one_div_cancel hN_pos.ne', one_pow]

private lemma fin_union_gridBoundary_biUnion {n N : ℕ}
    {γ : ℝ → (Fin n → ℝ)} (T H : ℝ) (A : Finset (Fin n → Fin N)) :
    volume ({τ ∈ Icc T (T + H) | fractVec (γ τ) ∈ gridBoundary n N} ∪
      ⋃ m ∈ A, {τ ∈ Icc T (T + H) |
        fractVec (γ τ) ∉ gridBoundary n N ∧ fractVec (γ τ) ∈ openGridCube N m}) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (t := Icc T (T + H)) fun _ h ↦ by
    rcases h with hB | hG
    · exact hB.1
    · rcases Set.mem_iUnion₂.mp hG with ⟨_, -, hm⟩; exact hm.1) measure_Icc_lt_top).ne

private lemma volume_real_union_gridBoundary_biUnion_le {n N : ℕ}
    {γ : ℝ → (Fin n → ℝ)} (T H : ℝ) (A : Finset (Fin n → Fin N)) :
    volume.real ({τ ∈ Icc T (T + H) | fractVec (γ τ) ∈ gridBoundary n N} ∪
      ⋃ m ∈ A, {τ ∈ Icc T (T + H) |
        fractVec (γ τ) ∉ gridBoundary n N ∧ fractVec (γ τ) ∈ openGridCube N m}) ≤
      volume.real {τ ∈ Icc T (T + H) | fractVec (γ τ) ∈ gridBoundary n N} +
        ∑ m ∈ A, volume.real {τ ∈ Icc T (T + H) |
          fractVec (γ τ) ∉ gridBoundary n N ∧ fractVec (γ τ) ∈ openGridCube N m} :=
  (measureReal_union_le _ _).trans (add_le_add_right (measureReal_biUnion_finset_le _ _) _)

/-- For any curve $\gamma : \mathbb{R} \to \mathbb{R}^n$ that is uniformly distributed modulo $1$
in short intervals of length $H(T)$ and any Jordan-measurable subset $S \subseteq [0, 1]^n$, the
normalized short-interval visit measure converges to the Lebesgue volume of $S$. -/
theorem tendsto_shortInterval_of_isUnifDistModOneShort_of_isJordanMeasurable {n : ℕ}
    {γ : ℝ → (Fin n → ℝ)} {H : ℝ → ℝ} (hγ_ud : IsUnifDistModOneShort γ H)
    {S : Set (Fin n → ℝ)} (hS_sub : S ⊆ unitCube n) (hS_jord : IsJordanMeasurable S) :
    Tendsto (fun T : ℝ ↦
      (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) | MemModOne (γ τ) S})
      atTop (𝓝 (volume.real S)) := by
  classical
  have hH_pos := eventually_pos_of_isUnifDistModOneShort hγ_ud
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr_pos, hr_vol, hr_fin⟩ := exists_thickening_frontier_volume_lt hS_jord (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / r)
  set N : ℕ := N₀ + 1
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le N₀)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hinv_lt_r : 1 / (N : ℝ) < r :=
    (div_lt_iff₀ hN_pos).mpr (by
      have h1 : 1 / r < (N : ℝ) := by dsimp only [N]; push_cast; linarith
      have := (div_lt_iff₀ hr_pos).mp h1; linarith)
  let M_in : Finset (Fin n → Fin N) := Finset.univ.filter fun m ↦ gridCube N m ⊆ interior S
  let M_hit : Finset (Fin n → Fin N) :=
    Finset.univ.filter fun m ↦ (gridCube N m ∩ closure S).Nonempty
  have hM_sub : M_in ⊆ M_hit := fun m hm ↦ by
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.mem_univ m, ⟨gridCenter N m, gridCenter_mem_gridCube hN m,
      subset_closure (interior_subset (hm.2 (gridCenter_mem_gridCube hN m)))⟩⟩
  set L_in : ℝ := (M_in.card : ℝ) * (1 / (N : ℝ)) ^ n
  set L_hit : ℝ := (M_hit.card : ℝ) * (1 / (N : ℝ)) ^ n
  have hcube_fin : volume (unitCube n) ≠ ⊤ := by
    rw [unitCube_def]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).isBounded.measure_lt_top.ne
  have hS_lo : L_in ≤ volume.real S := by
    dsimp only [L_in]; rw [← volume_real_biUnion_openGridCube hN M_in]
    refine measureReal_mono (fun _ hx ↦ ?_)
      (lt_of_le_of_lt (measure_mono hS_sub) hcube_fin.lt_top).ne
    rcases Set.mem_iUnion₂.mp hx with ⟨m, hm, hxm⟩
    exact interior_subset ((Finset.mem_filter.mp hm).2 (openGridCube_subset_gridCube m hxm))
  have hS_hi : volume.real S ≤ L_hit :=
    volume_real_le_card_hit_gridCube hN hS_sub M_hit fun x hx _ m hxm ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ m,
        ⟨x, openGridCube_subset_gridCube m hxm, subset_closure hx⟩⟩
  have hgap : L_hit - L_in < ε / 2 := by
    have heq : L_hit - L_in = ((M_hit \ M_in).card : ℝ) * (1 / (N : ℝ)) ^ n := by
      dsimp only [L_hit, L_in]
      rw [Finset.card_sdiff_of_subset hM_sub, Nat.cast_sub (Finset.card_le_card hM_sub), sub_mul]
    rw [heq]
    exact card_sdiff_hit_in_mul_pow_lt hN hinv_lt_r hr_vol hr_fin fun m hm ↦ by
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hm
      exact ⟨fun hsub ↦ hm.2 ⟨Finset.mem_univ m, hsub⟩, hm.1.2⟩
  let gGood : (Fin n → Fin N) → ℝ → ℝ := fun m T ↦
    (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) |
      fractVec (γ τ) ∉ gridBoundary n N ∧ fractVec (γ τ) ∈ openGridCube N m}
  let gBd : ℝ → ℝ := fun T ↦
    (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) | fractVec (γ τ) ∈ gridBoundary n N}
  have hgGood_tend : ∀ m : Fin n → Fin N, Tendsto (gGood m) atTop (𝓝 ((1 / (N : ℝ)) ^ n)) :=
    fun m ↦ tendsto_shortInterval_openGridCube_good hN hγ_ud m
  have hgBd_tend : Tendsto gBd atTop (𝓝 0) := tendsto_shortInterval_gridBoundary_zero hN hγ_ud
  have hcompl_lim : ((Finset.univ \ M_in).card : ℝ) * (1 / (N : ℝ)) ^ n = 1 - L_in := by
    dsimp only [L_in]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ M_in),
      Nat.cast_sub (Finset.card_le_card (Finset.subset_univ M_in)), sub_mul,
      card_univ_fin_fin_mul_pow hN]
  let fLo : ℝ → ℝ := fun T ↦ 1 - gBd T - ∑ m ∈ Finset.univ \ M_in, gGood m T
  let fHi : ℝ → ℝ := fun T ↦ gBd T + ∑ m ∈ M_hit, gGood m T
  have hfLo_tend : Tendsto fLo atTop (𝓝 L_in) := by
    have hsum : Tendsto (fun T ↦ ∑ m ∈ Finset.univ \ M_in, gGood m T) atTop (𝓝 (1 - L_in)) := by
      rw [← hcompl_lim, ← nsmul_eq_mul, ← Finset.sum_const]
      exact tendsto_finsetSum _ fun m _ ↦ hgGood_tend m
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hgBd_tend).sub hsum
    rw [sub_zero, sub_sub_cancel] at hlim
    exact hlim
  have hfHi_tend : Tendsto fHi atTop (𝓝 L_hit) := by
    have hsum : Tendsto (fun T ↦ ∑ m ∈ M_hit, gGood m T) atTop (𝓝 L_hit) := by
      dsimp only [L_hit]; rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact tendsto_finsetSum _ fun m _ ↦ hgGood_tend m
    simpa using hgBd_tend.add hsum
  have hlo_ev := (tendsto_order.mp hfLo_tend).1 (volume.real S - ε) (by linarith)
  have hhi_ev := (tendsto_order.mp hfHi_tend).2 (volume.real S + ε) (by linarith)
  filter_upwards [hH_pos, hlo_ev, hhi_ev] with T hHT hT_lo hT_hi
  set E_T : Set ℝ := {τ ∈ Icc T (T + H T) | MemModOne (γ τ) S}
  set B_T : Set ℝ := {τ ∈ Icc T (T + H T) | fractVec (γ τ) ∈ gridBoundary n N}
  let G_T : (Fin n → Fin N) → Set ℝ := fun m ↦ {τ ∈ Icc T (T + H T) |
    fractVec (γ τ) ∉ gridBoundary n N ∧ fractVec (γ τ) ∈ openGridCube N m}
  have hE_upper : (H T)⁻¹ * volume.real E_T ≤ fHi T := by
    have hcov : E_T ⊆ B_T ∪ ⋃ m ∈ M_hit, G_T m := by
      rintro τ ⟨hτI, hτm⟩
      by_cases hbd : fractVec (γ τ) ∈ gridBoundary n N
      · exact Or.inl ⟨hτI, hbd⟩
      · have hfx_S : fractVec (γ τ) ∈ S :=
          (memModOne_iff_fractVec_mem_of_forall_fract_ne_zero
            (fract_ne_zero_of_notMem_gridBoundary hbd) hS_sub).mp hτm
        obtain ⟨m, hxm⟩ := exists_openGridCube_of_mem_unitCube_of_notMem_gridBoundary hN
          (fractVec_mem_unitCube (γ τ)) hbd
        exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ m,
          ⟨fractVec (γ τ), openGridCube_subset_gridCube m hxm, subset_closure hfx_S⟩⟩)
          ⟨hτI, hbd, hxm⟩)
    have hvol_le := (measureReal_mono hcov (fin_union_gridBoundary_biUnion T (H T) M_hit)).trans
      (volume_real_union_gridBoundary_biUnion_le T (H T) M_hit)
    dsimp only [fHi, gBd, gGood]; rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left hvol_le (inv_nonneg.mpr hHT.le)
  have hE_lower : fLo T ≤ (H T)⁻¹ * volume.real E_T := by
    have hcov_Icc : Icc T (T + H T) ⊆ E_T ∪ (B_T ∪ ⋃ m ∈ Finset.univ \ M_in, G_T m) := by
      intro τ hτI
      by_cases hbd : fractVec (γ τ) ∈ gridBoundary n N
      · exact Or.inr (Or.inl ⟨hτI, hbd⟩)
      · obtain ⟨m, hxm⟩ := exists_openGridCube_of_mem_unitCube_of_notMem_gridBoundary hN
          (fractVec_mem_unitCube (γ τ)) hbd
        by_cases hm_in : m ∈ M_in
        · refine Or.inl ⟨hτI, ?_⟩
          rw [memModOne_iff_fractVec_mem_of_forall_fract_ne_zero
            (fract_ne_zero_of_notMem_gridBoundary hbd) hS_sub]
          exact interior_subset ((Finset.mem_filter.mp hm_in).2
            (openGridCube_subset_gridCube m hxm))
        · exact Or.inr (Or.inr (Set.mem_biUnion
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm_in⟩) ⟨hτI, hbd, hxm⟩))
    have hfin_u : volume (E_T ∪ (B_T ∪ ⋃ m ∈ Finset.univ \ M_in, G_T m)) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (t := Icc T (T + H T)) fun _ h ↦ by
        rcases h with hE | hB | hG
        · exact hE.1
        · exact hB.1
        · rcases Set.mem_iUnion₂.mp hG with ⟨_, -, hm⟩; exact hm.1) measure_Icc_lt_top).ne
    have hvol_le : H T ≤ volume.real E_T + volume.real B_T +
        ∑ m ∈ Finset.univ \ M_in, volume.real (G_T m) := by
      calc H T = volume.real (Icc T (T + H T)) := by
            rw [Measure.real, Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_ofReal hHT.le]
        _ ≤ volume.real E_T + (volume.real B_T +
              ∑ m ∈ Finset.univ \ M_in, volume.real (G_T m)) :=
            ((measureReal_mono hcov_Icc hfin_u).trans (measureReal_union_le _ _)).trans
              (add_le_add le_rfl (volume_real_union_gridBoundary_biUnion_le T (H T) _))
        _ = volume.real E_T + volume.real B_T +
              ∑ m ∈ Finset.univ \ M_in, volume.real (G_T m) := by ring
    have hmul := mul_le_mul_of_nonneg_left hvol_le (inv_nonneg.mpr hHT.le)
    rw [inv_mul_cancel₀ hHT.ne', mul_add, mul_add, Finset.mul_sum] at hmul
    dsimp only [fLo, gBd, gGood]; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Short-interval Kronecker–Weyl theorem: for $\alpha_1, \dots, \alpha_n \in \mathbb{R}$ linearly
independent over $\mathbb{Q}$, any Jordan-measurable subset $\gamma \subseteq [0, 1]^n$, and any
window function $H(T) \to \infty$ as $T \to \infty$, the normalized short-interval Lebesgue measure
$H(T)^{-1}\,\mu\{\tau \in [T, T + H(T)] : \tau \alpha \in \gamma \pmod{1}\}$ converges to the
Lebesgue volume of $\gamma$. -/
theorem tendsto_shortInterval_kroneckerWeyl {n : ℕ} {α : Fin n → ℝ}
    (hα : LinearIndependent ℚ α) {γ : Set (Fin n → ℝ)} (hγ_sub : γ ⊆ unitCube n)
    (hγ_jord : IsJordanMeasurable γ) {H : ℝ → ℝ} (hH : Tendsto H atTop atTop) :
    Tendsto (fun T : ℝ ↦
      (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) | MemModOne (fun i ↦ τ * α i) γ})
      atTop (𝓝 (volume.real γ)) :=
  tendsto_shortInterval_of_isUnifDistModOneShort_of_isJordanMeasurable
    (isUnifDistModOneShort_linear hα hH) hγ_sub hγ_jord

/-! ### 2. Uniform Ergodic Theorem on Short-Interval Curves -/

private lemma exists_delta_of_equicontinuous_on_compact {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD_comp : IsCompact D) {Ω : Set C(D, ℂ)}
    (hΩ_eq : Equicontinuous (fun (F : Ω) (x : D) ↦ (F : C(D, ℂ)) x))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ F ∈ Ω, ∀ x y : D, dist x y ≤ δ → ‖F x - F y‖ < η := by
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · exact ⟨1, zero_lt_one, fun _ _ x ↦ x.2.elim⟩
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD_comp
  have : Nonempty D := hD_ne.to_subtype
  have hloc : ∀ x : D, ∃ r > 0, ∀ y : D, dist y x < r →
      ∀ F : Ω, dist ((F : C(D, ℂ)) x) ((F : C(D, ℂ)) y) < η / 2 := fun x ↦
    Metric.equicontinuousAt_iff.mp (hΩ_eq x) (η / 2) (half_pos hη)
  choose r hr_pos hr_bound using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x : D ↦ Metric.ball x (r x / 2))
    (fun x _ ↦ Metric.ball_mem_nhds x (half_pos (hr_pos x)))
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty D›
    obtain ⟨x, hxs, _⟩ := Set.mem_iUnion₂.mp (hs.2 (Set.mem_univ x₀))
    exact ⟨x, hxs⟩
  set m : ℝ := s.inf' hs_ne (fun x ↦ r x / 2)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ half_pos (hr_pos x)
  refine ⟨m / 2, half_pos hm_pos, fun F hF y z hyz ↦ ?_⟩
  obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs.2 (Set.mem_univ y))
  rw [Metric.mem_ball] at hyx
  have hm_le : m ≤ r x / 2 := Finset.inf'_le _ hxs
  have hyx' : dist y x < r x := hyx.trans_le (by linarith [hr_pos x])
  have hzx' : dist z x < r x := by
    calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
      _ = dist y z + dist y x := by rw [dist_comm z y]
      _ ≤ m / 2 + dist y x := add_le_add hyz le_rfl
      _ < r x / 2 + r x / 2 := by linarith [hr_pos x]
      _ = r x := add_halves (r x)
  have h1 := hr_bound x y hyx' ⟨F, hF⟩
  have h2 := hr_bound x z hzx' ⟨F, hF⟩
  have hdist : dist ((F : C(D, ℂ)) y) ((F : C(D, ℂ)) z) < η :=
    (dist_triangle _ ((F : C(D, ℂ)) x) _).trans_lt (by
      rw [dist_comm ((F : C(D, ℂ)) y) ((F : C(D, ℂ)) x)]; linarith)
  rw [dist_eq_norm] at hdist
  exact hdist

private lemma measurable_evalOnSubtype {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD_closed : IsClosed D) (F : C(D, ℂ)) :
    Measurable (evalOnSubtype F) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (F.continuous.isOpen_preimage U hU)
  have hpre : (evalOnSubtype F) ⁻¹' U = (D ∩ V) ∪ (if (0 : ℂ) ∈ U then Dᶜ else ∅) := by
    ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]
    by_cases hx : x ∈ D
    · simp only [evalOnSubtype_of_mem F hx, hx, true_and]
      have hxV : x ∈ V ↔ (⟨x, hx⟩ : D) ∈ (F : D → ℂ) ⁻¹' U := by rw [← hV_eq]; rfl
      rw [hxV, Set.mem_preimage]; split_ifs <;> simp [hx]
    · simp only [evalOnSubtype_of_notMem F hx, hx, false_and, false_or]
      split_ifs with h0 <;> simp [hx, h0]
  rw [hpre]
  refine (hD_closed.measurableSet.inter hV_open.measurableSet).union ?_
  split_ifs
  · exact hD_closed.isOpen_compl.measurableSet
  · exact MeasurableSet.empty

private lemma measurableSet_shortInterval_memModOne {n : ℕ}
    {γ : ℝ → (Fin n → ℝ)} (hγ_meas : Measurable γ)
    {D : Set (Fin n → ℝ)} (hD_closed : IsClosed D) (T H : ℝ) :
    MeasurableSet {τ ∈ Icc T (T + H) | MemModOne (γ τ) D} := by
  have heq : {τ ∈ Icc T (T + H) | MemModOne (γ τ) D} =
      Icc T (T + H) ∩ ⋃ k : Fin n → ℤ, (fun τ ↦ fun i ↦ γ τ i - (k i : ℝ)) ⁻¹' D := by
    ext τ; simp [memModOne_def]
  rw [heq]
  refine measurableSet_Icc.inter (MeasurableSet.iUnion fun k ↦ ?_)
  exact hD_closed.measurableSet.preimage
    (Measurable.of_eval fun i ↦ (measurable_pi_apply i |>.comp hγ_meas).sub measurable_const)

private lemma measurable_fractVec {n : ℕ} : Measurable (fractVec (n := n)) := by
  rw [funext fractVec_def]
  exact Measurable.of_eval fun i ↦ measurable_fract.comp (measurable_pi_apply i)

private lemma norm_evalOnSubtype_le {n : ℕ} {D : Set (Fin n → ℝ)} {F : C(D, ℂ)} {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hF : ∀ x : D, ‖F x‖ ≤ M₀) (x : Fin n → ℝ) :
    ‖evalOnSubtype F x‖ ≤ M₀ := by
  by_cases hx : x ∈ D
  · rw [evalOnSubtype_of_mem F hx]; exact hF ⟨x, hx⟩
  · rw [evalOnSubtype_of_notMem F hx, norm_zero]; exact hM₀

/-- Uniform ergodic theorem on short-interval curves: if $\gamma : \mathbb{R} \to \mathbb{R}^n$ is
measurable and uniformly distributed modulo $1$ in short intervals of length $H(T)$, $D \subseteq
[0, 1]^n$ is closed and Jordan measurable, and $\Omega \subseteq C(D, \mathbb{C})$ is uniformly
bounded and equicontinuous, then
$H(T)^{-1} \int_{\{\tau \in [T, T + H(T)] : \gamma(\tau) \in D \pmod{1}\}}
F(\{\gamma(\tau)\})\,\mathrm{d}\tau \to \int_D F(x)\,\mathrm{d}x$ uniformly for $F \in \Omega$. -/
theorem tendstoUniformlyOn_shortInterval_curve_integral {n : ℕ}
    {γ : ℝ → (Fin n → ℝ)} (hγ_meas : Measurable γ)
    {H : ℝ → ℝ} (hγ_ud : IsUnifDistModOneShort γ H)
    {D : Set (Fin n → ℝ)} (hD_sub : D ⊆ unitCube n) (hD_closed : IsClosed D)
    (hD_jord : IsJordanMeasurable D)
    {Ω : Set C(D, ℂ)} (hΩ_bdd : ∃ M : ℝ, ∀ F ∈ Ω, ∀ x : D, ‖F x‖ ≤ M)
    (hΩ_eq : Equicontinuous (fun (F : Ω) (x : D) ↦ (F : C(D, ℂ)) x)) :
    TendstoUniformlyOn
      (fun (T : ℝ) (F : C(D, ℂ)) ↦
        (H T)⁻¹ • ∫ τ in {τ ∈ Icc T (T + H T) | MemModOne (γ τ) D},
          evalOnSubtype F (fractVec (γ τ)))
      (fun F : C(D, ℂ) ↦ ∫ x in D, evalOnSubtype F x)
      atTop Ω := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := hΩ_bdd
  set M₀ : ℝ := max M 1
  have hM₀_ge1 : 1 ≤ M₀ := le_max_right M 1
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀_ge1
  have hF_bound : ∀ F ∈ Ω, ∀ x : D, ‖F x‖ ≤ M₀ := fun F hF x ↦
    (hM F hF x).trans (le_max_left M 1)
  have hcube_comp : IsCompact (unitCube n) := by
    rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcube_fin : volume (unitCube n) ≠ ⊤ := hcube_comp.isBounded.measure_lt_top.ne
  have hcube_vol : volume.real (unitCube n) = 1 := by
    rw [Measure.real, unitCube_def, MeasureTheory.volume_pi_pi]; simp [Real.volume_Icc]
  have hD_fin : volume D ≠ ⊤ := (lt_of_le_of_lt (measure_mono hD_sub) hcube_fin.lt_top).ne
  set η : ℝ := min 1 (ε / (2 * (6 * M₀ + 4)))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_eps : (6 * M₀ + 4) * η < ε := by
    have h2 : (2 * (6 * M₀ + 4)) * η ≤ ε := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    have h3 : 0 < (6 * M₀ + 4) * η := by positivity
    linarith
  obtain ⟨r, hr_pos, hr_vol, hr_fin⟩ := exists_thickening_frontier_volume_lt hD_jord hη_pos
  obtain ⟨δ, hδ_pos, hδ_eq⟩ := exists_delta_of_equicontinuous_on_compact
    (hcube_comp.of_isClosed_subset hD_closed hD_sub) hΩ_eq hη_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / min r δ)
  set N : ℕ := N₀ + 1
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le N₀)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hinv_lt : 1 / (N : ℝ) < min r δ :=
    (div_lt_iff₀ hN_pos).mpr (by
      have hmin_pos : 0 < min r δ := lt_min hr_pos hδ_pos
      have h1 : 1 / min r δ < (N : ℝ) := by dsimp only [N]; push_cast; linarith
      have := (div_lt_iff₀ hmin_pos).mp h1; linarith)
  have hinv_lt_r : 1 / (N : ℝ) < r := hinv_lt.trans_le (min_le_left r δ)
  have hinv_le_δ : 1 / (N : ℝ) ≤ δ := (hinv_lt.trans_le (min_le_right r δ)).le
  let M_in : Finset (Fin n → Fin N) := Finset.univ.filter fun m ↦ gridCube N m ⊆ interior D
  let M_hit : Finset (Fin n → Fin N) := Finset.univ.filter fun m ↦ (gridCube N m ∩ D).Nonempty
  have hM_sub : M_in ⊆ M_hit := fun m hm ↦ by
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.mem_univ m, ⟨gridCenter N m, gridCenter_mem_gridCube hN m,
      interior_subset (hm.2 (gridCenter_mem_gridCube hN m))⟩⟩
  have hcenter_mem : ∀ m ∈ M_in, gridCenter N m ∈ D := fun m hm ↦
    interior_subset ((Finset.mem_filter.mp hm).2 (gridCenter_mem_gridCube hN m))
  set L_in : ℝ := (M_in.card : ℝ) * (1 / (N : ℝ)) ^ n
  set L_hit : ℝ := (M_hit.card : ℝ) * (1 / (N : ℝ)) ^ n
  set U_in : Set (Fin n → ℝ) := ⋃ m ∈ M_in, openGridCube N m
  have hU_in_sub : U_in ⊆ D := fun _ hx ↦ by
    rcases Set.mem_iUnion₂.mp hx with ⟨m, hm, hxm⟩
    exact interior_subset ((Finset.mem_filter.mp hm).2 (openGridCube_subset_gridCube m hxm))
  have hU_in_meas : MeasurableSet U_in := Finset.measurableSet_biUnion M_in fun _ _ ↦
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet
  have hU_in_vol : volume.real U_in = L_in := volume_real_biUnion_openGridCube hN M_in
  have hL_in_le1 : L_in ≤ 1 := by
    rw [← hU_in_vol, ← hcube_vol]; exact measureReal_mono (hU_in_sub.trans hD_sub) hcube_fin
  have hD_hi : volume.real D ≤ L_hit :=
    volume_real_le_card_hit_gridCube hN hD_sub M_hit fun x hx _ m hxm ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, ⟨x, openGridCube_subset_gridCube m hxm, hx⟩⟩
  have hgap : L_hit - L_in < η := by
    have heq : L_hit - L_in = ((M_hit \ M_in).card : ℝ) * (1 / (N : ℝ)) ^ n := by
      dsimp only [L_hit, L_in]
      rw [Finset.card_sdiff_of_subset hM_sub, Nat.cast_sub (Finset.card_le_card hM_sub), sub_mul]
    rw [heq]
    exact card_sdiff_hit_in_mul_pow_lt hN hinv_lt_r hr_vol hr_fin fun m hm ↦ by
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hm
      exact ⟨fun hsub ↦ hm.2 ⟨Finset.mem_univ m, hsub⟩,
        by rw [hD_closed.closure_eq]; exact hm.1.2⟩
  have hdet_approx : ∀ F ∈ Ω,
      ‖(∫ x in D, evalOnSubtype F x) -
        ∑ m ∈ M_in.attach, ((1 / (N : ℝ)) ^ n) • F ⟨gridCenter N m.1, hcenter_mem m.1 m.2⟩‖ ≤
      (1 + M₀) * η := by
    intro F hF
    have hF_intD : IntegrableOn (evalOnSubtype F) D volume :=
      IntegrableOn.of_bound hD_fin.lt_top
        (measurable_evalOnSubtype hD_closed F).aestronglyMeasurable M₀
        (Eventually.of_forall fun x ↦ norm_evalOnSubtype_le hM₀_pos.le (hF_bound F hF) x)
    have hsplit : ∫ x in D, evalOnSubtype F x =
        (∫ x in U_in, evalOnSubtype F x) + (∫ x in D \ U_in, evalOnSubtype F x) := by
      rw [← setIntegral_union disjoint_sdiff_self_right (hD_closed.measurableSet.diff hU_in_meas)
        (hF_intD.mono_set hU_in_sub) (hF_intD.mono_set Set.sdiff_subset),
        Set.union_sdiff_cancel hU_in_sub]
    have hU_sum : ∫ x in U_in, evalOnSubtype F x =
        ∑ m ∈ M_in.attach, ∫ x in openGridCube N m.1, evalOnSubtype F x := by
      dsimp only [U_in]
      rw [integral_biUnion_finset (s := openGridCube N) M_in
        (fun _ _ ↦ (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet)
        (fun _ _ _ _ hne ↦ disjoint_openGridCube hN hne)
        (fun m hm ↦ hF_intD.mono_set ((openGridCube_subset_gridCube m).trans
          ((Finset.mem_filter.mp hm).2.trans interior_subset))),
        ← Finset.sum_attach]
    have hcube_err : ∀ m (hm : m ∈ M_in),
        ‖(∫ x in openGridCube N m, evalOnSubtype F x) -
          ((1 / (N : ℝ)) ^ n) • F ⟨gridCenter N m, hcenter_mem m hm⟩‖ ≤
        η * (1 / (N : ℝ)) ^ n := fun m hm ↦ by
      have hopen_sub_D : openGridCube N m ⊆ D :=
        (openGridCube_subset_gridCube m).trans
          ((Finset.mem_filter.mp hm).2.trans interior_subset)
      have hfin : volume (openGridCube N m) < ⊤ :=
        (volume_openGridCube hN m).1 ▸ ENNReal.ofReal_lt_top
      have hconst_int : ∫ _x in openGridCube N m, F ⟨gridCenter N m, hcenter_mem m hm⟩ =
          ((1 / (N : ℝ)) ^ n) • F ⟨gridCenter N m, hcenter_mem m hm⟩ := by
        rw [setIntegral_const, (volume_openGridCube hN m).2]
      rw [← hconst_int, ← integral_sub (hF_intD.mono_set hopen_sub_D)
        (integrableOn_const (hs := hfin.ne))]
      calc ‖∫ x in openGridCube N m,
              (evalOnSubtype F x - F ⟨gridCenter N m, hcenter_mem m hm⟩)‖
          ≤ η * volume.real (openGridCube N m) :=
            norm_setIntegral_le_of_norm_le_const hfin fun x hx ↦ by
              have hxD : x ∈ D := hopen_sub_D hx
              rw [evalOnSubtype_of_mem F hxD]
              exact (hδ_eq F hF ⟨x, hxD⟩ ⟨gridCenter N m, hcenter_mem m hm⟩
                ((dist_le_inv_of_mem_gridCube hN (openGridCube_subset_gridCube m hx)
                  (gridCenter_mem_gridCube hN m)).trans hinv_le_δ)).le
        _ = η * (1 / (N : ℝ)) ^ n := by rw [(volume_openGridCube hN m).2]
    have hU_err : ‖(∫ x in U_in, evalOnSubtype F x) -
        ∑ m ∈ M_in.attach,
          ((1 / (N : ℝ)) ^ n) • F ⟨gridCenter N m.1, hcenter_mem m.1 m.2⟩‖ ≤ η := by
      rw [hU_sum, ← Finset.sum_sub_distrib]
      calc ‖∑ m ∈ M_in.attach, ((∫ x in openGridCube N m.1, evalOnSubtype F x) -
              ((1 / (N : ℝ)) ^ n) • F ⟨gridCenter N m.1, hcenter_mem m.1 m.2⟩)‖
          ≤ ∑ _m ∈ M_in.attach, η * (1 / (N : ℝ)) ^ n :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ hcube_err m.1 m.2)
        _ = η * L_in := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; dsimp only [L_in]; ring
        _ ≤ η := (mul_le_mul_of_nonneg_left hL_in_le1 hη_pos.le).trans_eq (mul_one η)
    have hrem_vol : volume.real (D \ U_in) ≤ η := by
      rw [measureReal_sdiff hU_in_sub hU_in_meas hD_fin, hU_in_vol]; linarith
    have hrem_err : ‖∫ x in D \ U_in, evalOnSubtype F x‖ ≤ M₀ * η :=
      (norm_setIntegral_le_of_norm_le_const
        (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hD_fin.lt_top)
        fun x _ ↦ norm_evalOnSubtype_le hM₀_pos.le (hF_bound F hF) x).trans
        (mul_le_mul_of_nonneg_left hrem_vol hM₀_pos.le)
    rw [hsplit, add_sub_right_comm]
    calc ‖((∫ x in U_in, evalOnSubtype F x) -
            ∑ m ∈ M_in.attach, ((1 / (N : ℝ)) ^ n) • F ⟨gridCenter N m.1, hcenter_mem m.1 m.2⟩) +
            ∫ x in D \ U_in, evalOnSubtype F x‖
        ≤ η + M₀ * η := (norm_add_le _ _).trans (add_le_add hU_err hrem_err)
      _ = (1 + M₀) * η := by ring
  have hH_pos := eventually_pos_of_isUnifDistModOneShort hγ_ud
  have hbd_ev := (Metric.tendsto_nhds.mp (tendsto_shortInterval_gridBoundary_zero hN hγ_ud))
    η hη_pos
  set δ_cube : ℝ := η / ((N : ℝ) ^ n + 1)
  have hδ_cube_pos : 0 < δ_cube := by positivity
  have hcube_ev : ∀ᶠ T in atTop, ∀ m : Fin n → Fin N,
      |(H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) |
        fractVec (γ τ) ∉ gridBoundary n N ∧ fractVec (γ τ) ∈ openGridCube N m} -
        (1 / (N : ℝ)) ^ n| < δ_cube := by
    rw [eventually_all]; intro m
    have hm := (Metric.tendsto_nhds.mp (tendsto_shortInterval_openGridCube_good hN hγ_ud m))
      δ_cube hδ_cube_pos
    filter_upwards [hm] with T hT; rwa [Real.dist_eq] at hT
  filter_upwards [hH_pos, hbd_ev, hcube_ev] with T hHT hT_bd hT_cube
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (inv_nonneg.mpr hHT.le) measureReal_nonneg)] at hT_bd
  have hsum_cube_err : ∀ A : Finset (Fin n → Fin N),
      ∑ m ∈ A, |(H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) |
        fractVec (γ τ) ∉ gridBoundary n N ∧ fractVec (γ τ) ∈ openGridCube N m} -
        (1 / (N : ℝ)) ^ n| ≤ η := fun A ↦ by
    have hcard_le : (A.card : ℝ) ≤ (N : ℝ) ^ n :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ A))).trans_eq
        (mul_right_cancel₀ (by positivity : ((1 / (N : ℝ)) ^ n) ≠ 0)
          ((card_univ_fin_fin_mul_pow hN).trans (by
            rw [← mul_pow, mul_one_div_cancel hN_pos.ne', one_pow])))
    calc ∑ m ∈ A, |(H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) |
          fractVec (γ τ) ∉ gridBoundary n N ∧ fractVec (γ τ) ∈ openGridCube N m} -
          (1 / (N : ℝ)) ^ n|
        ≤ ((N : ℝ) ^ n + 1) * δ_cube :=
          ((Finset.sum_le_sum fun m _ ↦ (hT_cube m).le).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])).trans
            (mul_le_mul_of_nonneg_right (by linarith) hδ_cube_pos.le)
      _ = η := mul_div_cancel₀ η (by positivity)
  intro F hF
  rw [dist_eq_norm, norm_sub_rev]
  set S_T : Set ℝ := {τ ∈ Icc T (T + H T) | MemModOne (γ τ) D}
  set B_T : Set ℝ := {τ ∈ Icc T (T + H T) | fractVec (γ τ) ∈ gridBoundary n N}
  let G_T : (Fin n → Fin N) → Set ℝ := fun m ↦ {τ ∈ Icc T (T + H T) |
    fractVec (γ τ) ∉ gridBoundary n N ∧ fractVec (γ τ) ∈ openGridCube N m}
  have hG_T_meas : ∀ m : Fin n → Fin N, MeasurableSet (G_T m) := fun m ↦ by
    have hbd_meas : MeasurableSet (gridBoundary n N) := by
      have heq : gridBoundary n N =
          ⋃ (j : Fin n) (r : Fin (N + 1)), {x : Fin n → ℝ | x j = (r : ℝ) / (N : ℝ)} := by
        ext x; simp [gridBoundary]
      rw [heq]
      exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
        (isClosed_eq (continuous_apply j) continuous_const).measurableSet
    have hset_eq : G_T m = Icc T (T + H T) ∩ (fractVec ∘ γ) ⁻¹' (gridBoundary n N)ᶜ ∩
        (fractVec ∘ γ) ⁻¹' openGridCube N m := by
      ext τ; simp [G_T, Function.comp_apply, and_assoc]
    rw [hset_eq]
    exact (measurableSet_Icc.inter (hbd_meas.compl.preimage
      (measurable_fractVec.comp hγ_meas))).inter
      ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet.preimage
        (measurable_fractVec.comp hγ_meas))
  have hG_T_sub_S : ∀ m ∈ M_in, G_T m ⊆ S_T := by
    rintro m hm τ ⟨hτI, hτbd, hτop⟩; refine ⟨hτI, ?_⟩
    rw [memModOne_iff_fractVec_mem_of_forall_fract_ne_zero
      (fract_ne_zero_of_notMem_gridBoundary hτbd) hD_sub]
    exact interior_subset ((Finset.mem_filter.mp hm).2 (openGridCube_subset_gridCube m hτop))
  set U_T : Set ℝ := ⋃ m ∈ M_in, G_T m
  have hU_T_sub : U_T ⊆ S_T := Set.iUnion₂_subset hG_T_sub_S
  have hU_T_meas : MeasurableSet U_T := Finset.measurableSet_biUnion M_in fun m _ ↦ hG_T_meas m
  have hS_T_fin : volume S_T < ⊤ :=
    lt_of_le_of_lt (measure_mono (by dsimp only [S_T]; exact fun _ h ↦ h.1)) measure_Icc_lt_top
  have hF_intS : IntegrableOn (fun τ : ℝ ↦ evalOnSubtype F (fractVec (γ τ))) S_T volume :=
    IntegrableOn.of_bound hS_T_fin
      ((measurable_evalOnSubtype hD_closed F).comp
        (measurable_fractVec.comp hγ_meas)).aestronglyMeasurable
      M₀ (Eventually.of_forall fun τ ↦ norm_evalOnSubtype_le hM₀_pos.le (hF_bound F hF) _)
  have hU_T_in_vol : ∑ m ∈ M_in, (H T)⁻¹ * volume.real (G_T m) ≤ 1 + η := by
    have hdiff := (Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans (hsum_cube_err M_in)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hdiff
    dsimp only [L_in] at hL_in_le1; linarith
  have hU_T_approx : ‖((H T)⁻¹ • ∫ τ in U_T, evalOnSubtype F (fractVec (γ τ))) -
      ∑ m ∈ M_in.attach, ((1 / (N : ℝ)) ^ n) • F ⟨gridCenter N m.1, hcenter_mem m.1 m.2⟩‖ ≤
      (1 + η) * η + M₀ * η := by
    dsimp only [U_T]
    rw [integral_biUnion_finset (s := G_T) M_in
      (fun m _ ↦ hG_T_meas m)
      (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        Set.disjoint_left.mp (disjoint_openGridCube hN hne) h1.2.2 h2.2.2)
      (fun m hm ↦ hF_intS.mono_set (hG_T_sub_S m hm)),
      Finset.smul_sum, ← Finset.sum_attach, ← Finset.sum_sub_distrib]
    have hterm_err : ∀ m (hm : m ∈ M_in),
        ‖((H T)⁻¹ • ∫ τ in G_T m, evalOnSubtype F (fractVec (γ τ))) -
          ((1 / (N : ℝ)) ^ n) • F ⟨gridCenter N m, hcenter_mem m hm⟩‖ ≤
        ((H T)⁻¹ * volume.real (G_T m)) * η +
          |(H T)⁻¹ * volume.real (G_T m) - (1 / (N : ℝ)) ^ n| * M₀ := fun m hm ↦ by
      set c_m : D := ⟨gridCenter N m, hcenter_mem m hm⟩
      have hG_fin : volume (G_T m) < ⊤ :=
        lt_of_le_of_lt (measure_mono fun _ h ↦ h.1) measure_Icc_lt_top
      have h1 : ‖((H T)⁻¹ • ∫ τ in G_T m, evalOnSubtype F (fractVec (γ τ))) -
          ((H T)⁻¹ * volume.real (G_T m)) • F c_m‖ ≤
          ((H T)⁻¹ * volume.real (G_T m)) * η := by
        rw [show ((H T)⁻¹ * volume.real (G_T m)) • F c_m = (H T)⁻¹ • ∫ _τ in G_T m, F c_m by
              rw [setIntegral_const, smul_smul],
          ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hHT.le),
          ← integral_sub (hF_intS.mono_set (hG_T_sub_S m hm))
            (integrableOn_const (hs := hG_fin.ne))]
        have hint_le : ‖∫ τ in G_T m, (evalOnSubtype F (fractVec (γ τ)) - F c_m)‖ ≤
            η * volume.real (G_T m) :=
          norm_setIntegral_le_of_norm_le_const hG_fin fun τ hτ ↦ by
            have hfx_cube := openGridCube_subset_gridCube m hτ.2.2
            have hfx_D : fractVec (γ τ) ∈ D :=
              interior_subset ((Finset.mem_filter.mp hm).2 hfx_cube)
            rw [evalOnSubtype_of_mem F hfx_D]
            exact (hδ_eq F hF ⟨fractVec (γ τ), hfx_D⟩ c_m
              ((dist_le_inv_of_mem_gridCube hN hfx_cube (gridCenter_mem_gridCube hN m)).trans
                hinv_le_δ)).le
        exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hHT.le)).trans_eq (by ring)
      have h2 : ‖((H T)⁻¹ * volume.real (G_T m)) • F c_m -
          ((1 / (N : ℝ)) ^ n) • F c_m‖ ≤
          |(H T)⁻¹ * volume.real (G_T m) - (1 / (N : ℝ)) ^ n| * M₀ := by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hF_bound F hF c_m) (abs_nonneg _)
      calc ‖((H T)⁻¹ • ∫ τ in G_T m, evalOnSubtype F (fractVec (γ τ))) -
              ((1 / (N : ℝ)) ^ n) • F c_m‖
          = ‖(((H T)⁻¹ • ∫ τ in G_T m, evalOnSubtype F (fractVec (γ τ))) -
                ((H T)⁻¹ * volume.real (G_T m)) • F c_m) +
              (((H T)⁻¹ * volume.real (G_T m)) • F c_m -
                ((1 / (N : ℝ)) ^ n) • F c_m)‖ := by congr 1; abel
        _ ≤ ((H T)⁻¹ * volume.real (G_T m)) * η +
              |(H T)⁻¹ * volume.real (G_T m) - (1 / (N : ℝ)) ^ n| * M₀ :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
    calc ‖∑ m ∈ M_in.attach, (((H T)⁻¹ • ∫ τ in G_T m.1, evalOnSubtype F (fractVec (γ τ))) -
            ((1 / (N : ℝ)) ^ n) • F ⟨gridCenter N m.1, hcenter_mem m.1 m.2⟩)‖
        ≤ (∑ m ∈ M_in, (H T)⁻¹ * volume.real (G_T m)) * η +
            (∑ m ∈ M_in, |(H T)⁻¹ * volume.real (G_T m) - (1 / (N : ℝ)) ^ n|) * M₀ := by
          refine ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun m _ ↦ hterm_err m.1 m.2)).trans_eq ?_
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          congr 1
          · exact congrArg (· * η)
              (Finset.sum_attach M_in fun m ↦ (H T)⁻¹ * volume.real (G_T m))
          · exact congrArg (· * M₀)
              (Finset.sum_attach M_in fun m ↦
                |(H T)⁻¹ * volume.real (G_T m) - (1 / (N : ℝ)) ^ n|)
      _ ≤ (1 + η) * η + M₀ * η := by
          have h1 := mul_le_mul_of_nonneg_right hU_T_in_vol hη_pos.le
          have h2 := mul_le_mul_of_nonneg_right (hsum_cube_err M_in) hM₀_pos.le
          linarith
  have hrem_T_cov : S_T \ U_T ⊆ B_T ∪ ⋃ m ∈ M_hit \ M_in, G_T m := by
    rintro τ ⟨⟨hτI, hτD⟩, hτnU⟩
    by_cases hbd : fractVec (γ τ) ∈ gridBoundary n N
    · exact Or.inl ⟨hτI, hbd⟩
    · have hfx_D : fractVec (γ τ) ∈ D :=
        (memModOne_iff_fractVec_mem_of_forall_fract_ne_zero
          (fract_ne_zero_of_notMem_gridBoundary hbd) hD_sub).mp hτD
      obtain ⟨m, hxm⟩ := exists_openGridCube_of_mem_unitCube_of_notMem_gridBoundary hN
        (fractVec_mem_unitCube (γ τ)) hbd
      have hm_not_in : m ∉ M_in := fun hm_in ↦ hτnU (Set.mem_biUnion hm_in ⟨hτI, hbd, hxm⟩)
      exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ m, ⟨fractVec (γ τ), openGridCube_subset_gridCube m hxm, hfx_D⟩⟩,
        hm_not_in⟩) ⟨hτI, hbd, hxm⟩)
  have hrem_T_vol : (H T)⁻¹ * volume.real (S_T \ U_T) ≤ 3 * η := by
    have hvol_le :=
      (measureReal_mono hrem_T_cov (fin_union_gridBoundary_biUnion T (H T) (M_hit \ M_in))).trans
        (volume_real_union_gridBoundary_biUnion_le T (H T) (M_hit \ M_in))
    have hsum_sdiff : ∑ m ∈ M_hit \ M_in, (H T)⁻¹ * volume.real (G_T m) ≤ 2 * η := by
      have hdiff :=
        (Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans (hsum_cube_err (M_hit \ M_in))
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        show ((M_hit \ M_in).card : ℝ) * (1 / (N : ℝ)) ^ n = L_hit - L_in by
          dsimp only [L_hit, L_in]
          rw [Finset.card_sdiff_of_subset hM_sub, Nat.cast_sub (Finset.card_le_card hM_sub),
            sub_mul]] at hdiff
      linarith
    calc (H T)⁻¹ * volume.real (S_T \ U_T)
        ≤ (H T)⁻¹ * volume.real B_T + ∑ m ∈ M_hit \ M_in, (H T)⁻¹ * volume.real (G_T m) :=
          (mul_le_mul_of_nonneg_left hvol_le (inv_nonneg.mpr hHT.le)).trans_eq
            (by rw [mul_add, Finset.mul_sum])
      _ ≤ 3 * η := by linarith
  have hrem_T_err :
      ‖(H T)⁻¹ • ∫ τ in S_T \ U_T, evalOnSubtype F (fractVec (γ τ))‖ ≤ 3 * M₀ * η := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hHT.le)]
    calc (H T)⁻¹ * ‖∫ τ in S_T \ U_T, evalOnSubtype F (fractVec (γ τ))‖
        ≤ (H T)⁻¹ * (M₀ * volume.real (S_T \ U_T)) :=
          mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const
            (lt_of_le_of_lt (measure_mono (by dsimp only [S_T]; exact fun _ h ↦ h.1.1))
              measure_Icc_lt_top)
            fun τ _ ↦ norm_evalOnSubtype_le hM₀_pos.le (hF_bound F hF) _) (inv_nonneg.mpr hHT.le)
      _ ≤ 3 * M₀ * η := by nlinarith
  set R_sum : ℂ :=
    ∑ m ∈ M_in.attach, ((1 / (N : ℝ)) ^ n) • F ⟨gridCenter N m.1, hcenter_mem m.1 m.2⟩
  have hS_split : ∫ τ in S_T, evalOnSubtype F (fractVec (γ τ)) =
      (∫ τ in U_T, evalOnSubtype F (fractVec (γ τ))) +
        ∫ τ in S_T \ U_T, evalOnSubtype F (fractVec (γ τ)) := by
    have hS_meas : MeasurableSet S_T :=
      measurableSet_shortInterval_memModOne hγ_meas hD_closed T (H T)
    rw [← setIntegral_union disjoint_sdiff_self_right (hS_meas.diff hU_T_meas)
      (hF_intS.mono_set hU_T_sub) (hF_intS.mono_set Set.sdiff_subset),
      Set.union_sdiff_cancel hU_T_sub]
  rw [hS_split, smul_add]
  calc ‖(((H T)⁻¹ • ∫ τ in U_T, evalOnSubtype F (fractVec (γ τ))) +
          (H T)⁻¹ • ∫ τ in S_T \ U_T, evalOnSubtype F (fractVec (γ τ))) -
          ∫ x in D, evalOnSubtype F x‖
      = ‖(((H T)⁻¹ • ∫ τ in U_T, evalOnSubtype F (fractVec (γ τ))) - R_sum) +
          ((H T)⁻¹ • ∫ τ in S_T \ U_T, evalOnSubtype F (fractVec (γ τ))) -
          ((∫ x in D, evalOnSubtype F x) - R_sum)‖ := by congr 1; abel
    _ ≤ ((1 + η) * η + M₀ * η) + 3 * M₀ * η + (1 + M₀) * η :=
        (norm_sub_le_of_le (norm_add_le _ _) le_rfl).trans
          (add_le_add (add_le_add hU_T_approx hrem_T_err) (hdet_approx F hF))
    _ ≤ (6 * M₀ + 4) * η := by nlinarith
    _ < ε := hη_eps

end Papers.arxiv_2502_15364
