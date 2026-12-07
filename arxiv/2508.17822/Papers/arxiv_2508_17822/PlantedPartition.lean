module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Rubin, Sahil Loomba, Nick S.
   Jones, "Limits of message passing for node classification: How class-bottlenecks restrict
   signal-to-noise ratio", arXiv:2508.17822 (v1), https://arxiv.org/abs/2508.17822. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SparseGeodesic
public import Papers.arxiv_2508_17822.Defs
import Papers.arxiv_2508_17822.PoissonAndEnsembles
import Papers.arxiv_2508_17822.OptimalConnectivity
public import Papers.arxiv_2508_17822.SbmHomophily
public import Papers.arxiv_2508_17822.SbmBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Planted-Partition SBM Connectivity (`lemma:planted_partition_connectivity`)

Formalizes `lemma:planted_partition_connectivity` (`main.tex:1997–2018`, `eq:planted_B`,
`eq:homophily_approx`, `eq:total_conn_approx`, `eq:self_conn_approx`, and
`eq:sbm_homophily_estimates` `L667–670`) from Rubin, Loomba, and Jones
(`arXiv:2508.17822v1`), proved unconditionally under standard Lean axioms:

1. **Exact planted-partition block algebra (`π = fun _ ↦ k⁻¹`)**:
   - `sbmDegreeVec_plantedPartitionB`: `d_u = d` for all classes `u : Fin k`.
   - `sbmMeanDegree_plantedPartitionB`: `⟨d⟩ = d`.
   - `normalizedBlockMatrix_plantedPartitionB`: `Bhat = (h - (1-h)/(k-1)) • 1 + ((1-h)/(k-1)) • J`.
   - `pow_normalizedBlockMatrix_plantedPartitionB`: exact closed-form power expansion
     `Bhat ^ ℓ = λ ^ ℓ • 1 + ((1 - λ ^ ℓ) / k) • J`, where `λ = (k * h - 1) / (k - 1)`.
   - `trace_piSqrt_pow_plantedPartitionB_eq`: exact closed-form trace
     `Tr(Π¹/² Bhat^ℓ Π¹/²) = k⁻¹ * (1 + (k - 1) * ((k * h - 1) / (k - 1)) ^ ℓ)`.
   - `sum_piSqrt_pow_plantedPartitionB_eq`: `∑ u v, √(π u) (Bhat^ℓ)_{uv} √(π v) = 1`.
   - `planted_partition_two_even_sym`: `k = 2`, `Even ℓ` invariance under `h ↔ 1 - h`
     ("mid-homophily pitfall" at `h = 1/2`, `main.tex:671`).
2. **Sparse planted-partition asymptotic specialization**:
   - `planted_partition_connectivity`: applies `sbm_higher_order_homophily_bounds` (`hB_sym`,
     `hB_nn`, `hB_le_n`, `hπ_pos`, `hπ_emp`, `hdeg_cmp`, `hdeg2l`) with perfect true labels
     `y = yHat` (`C = Π`) to obtain explicit closed-form two-sided `O(⟨d_n⟩⁻¹)` asymptotic bounds
     on `E[h(Â_sym^ℓ)]` and `E[τ(Â_sym^ℓ)]`, plus the `O(⟨d_n⟩⁻¹ ^ ((ℓ + 1) / 2) + |V n|⁻¹)`
     bound on `E[η(Â_sym^ℓ)]`.

## Source correspondence

`main.tex`:
- `lemma:planted_partition_connectivity` (`L1997–2018`), proof (`L2020–2054`),
- `eq:planted_B` (`L2005`), `eq:sbm_homophily_estimates` (`L667–671`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators NNReal Topology unitInterval

namespace Papers.arxiv_2508_17822

/-! ### 1. Planted-Partition Block Algebra and Exact Eigenvalue Power Formula -/

section PlantedPartitionAlgebra

/-- All-ones `k × k` matrix `J`. -/
def allOnesMat (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ _ ↦ 1

theorem allOnesMat_def (k : ℕ) : allOnesMat k = Matrix.of fun _ _ ↦ (1 : ℝ) := by
  unfold allOnesMat; rfl

@[simp]
theorem allOnesMat_apply (k : ℕ) (u v : Fin k) : allOnesMat k u v = 1 := by
  rw [allOnesMat_def, Matrix.of_apply]

private lemma allOnesMat_sq (k : ℕ) : allOnesMat k * allOnesMat k = (k : ℝ) • allOnesMat k := by
  ext u v
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, allOnesMat_apply]
  simp [allOnesMat_apply]

theorem isSymm_plantedPartitionB (k : ℕ) (d h : ℝ) : (plantedPartitionB k d h).IsSymm := by
  ext u v
  by_cases huv : u = v
  · subst huv; rfl
  · simp [plantedPartitionB_apply_ne, huv, Ne.symm huv]

theorem plantedPartitionB_nonneg {k : ℕ} (hk : 2 ≤ k) {d h : ℝ} (hd : 0 ≤ d)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (u v : Fin k) :
    0 ≤ plantedPartitionB k d h u v := by
  by_cases huv : u = v
  · subst huv; rw [plantedPartitionB_apply_eq]; positivity
  · rw [plantedPartitionB_apply_ne d h huv]
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h1h : 0 ≤ 1 - h := by linarith
    positivity

theorem sbmDegreeVec_plantedPartitionB {k : ℕ} (hk : 2 ≤ k) (d h : ℝ) (u : Fin k) :
    sbmDegreeVec (plantedPartitionB k d h) (fun _ ↦ (k : ℝ)⁻¹) u = d := by
  rw [sbmDegreeVec_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    plantedPartitionB_apply_eq]
  have hsum_off :
      ∑ v ∈ Finset.univ.erase u, plantedPartitionB k d h u v * (k : ℝ)⁻¹ =
        ((k - 1 : ℕ) : ℝ) * ((k : ℝ) * d * ((1 - h) / ((k : ℝ) - 1)) * (k : ℝ)⁻¹) := by
    have hpt : ∀ v ∈ Finset.univ.erase u,
        plantedPartitionB k d h u v * (k : ℝ)⁻¹ =
          (k : ℝ) * d * ((1 - h) / ((k : ℝ) - 1)) * (k : ℝ)⁻¹ := fun v hv ↦ by
      rw [plantedPartitionB_apply_ne d h (Finset.ne_of_mem_erase hv).symm]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum_off]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  field_simp [hk0, hk1]
  ring

theorem sbmMeanDegree_plantedPartitionB {k : ℕ} (hk : 2 ≤ k) (d h : ℝ) :
    sbmMeanDegree (plantedPartitionB k d h) (fun _ ↦ (k : ℝ)⁻¹) = d := by
  rw [sbmMeanDegree_def]
  have hpt : ∀ u : Fin k,
      (k : ℝ)⁻¹ * sbmDegreeVec (plantedPartitionB k d h) (fun _ ↦ (k : ℝ)⁻¹) u =
        (k : ℝ)⁻¹ * d := fun u ↦ by
    rw [sbmDegreeVec_plantedPartitionB hk d h u]
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]

theorem normalizedBlockMatrix_plantedPartitionB {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 < d)
    (h : ℝ) :
    normalizedBlockMatrix (plantedPartitionB k d h) (fun _ ↦ (k : ℝ)⁻¹) =
      ((k * h - 1) / ((k : ℝ) - 1)) • (1 : Matrix (Fin k) (Fin k) ℝ) +
        ((1 - h) / ((k : ℝ) - 1)) • allOnesMat k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  ext u v
  rw [normalizedBlockMatrix_apply, sbmDegreeVec_plantedPartitionB hk d h u,
    sbmDegreeVec_plantedPartitionB hk d h v, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, allOnesMat_apply, mul_one]
  have hsqrt_d : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = d⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hd.le]
  have hsqrt_k : Real.sqrt (k : ℝ)⁻¹ * Real.sqrt (k : ℝ)⁻¹ = (k : ℝ)⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr hk_pos.le)
  by_cases huv : u = v
  · subst huv
    rw [plantedPartitionB_apply_eq, Matrix.one_apply_eq, mul_one]
    have hmul : (Real.sqrt d)⁻¹ * Real.sqrt (k : ℝ)⁻¹ * ((k : ℝ) * d * h) *
        Real.sqrt (k : ℝ)⁻¹ * (Real.sqrt d)⁻¹ =
        ((Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹) * (Real.sqrt (k : ℝ)⁻¹ * Real.sqrt (k : ℝ)⁻¹) *
          ((k : ℝ) * d * h) := by ring
    rw [hmul, hsqrt_d, hsqrt_k]
    field_simp [hk0, hk1, hd.ne']
    ring
  · rw [plantedPartitionB_apply_ne d h huv, Matrix.one_apply_ne huv, mul_zero, zero_add]
    have hmul : (Real.sqrt d)⁻¹ * Real.sqrt (k : ℝ)⁻¹ * ((k : ℝ) * d * ((1 - h) / ((k : ℝ) - 1))) *
        Real.sqrt (k : ℝ)⁻¹ * (Real.sqrt d)⁻¹ =
        ((Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹) * (Real.sqrt (k : ℝ)⁻¹ * Real.sqrt (k : ℝ)⁻¹) *
          ((k : ℝ) * d * ((1 - h) / ((k : ℝ) - 1))) := by ring
    rw [hmul, hsqrt_d, hsqrt_k]
    field_simp [hk0, hk1, hd.ne']

/-- Exact closed-form matrix power for the planted-partition normalized block matrix:
`Bhat ^ ℓ = λ ^ ℓ • 1 + ((1 - λ ^ ℓ) / k) • J`, where `λ = (k * h - 1) / (k - 1)`. -/
theorem pow_normalizedBlockMatrix_plantedPartitionB {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 < d)
    (h : ℝ) (ℓ : ℕ) :
    let lam := ((k : ℝ) * h - 1) / ((k : ℝ) - 1)
    normalizedBlockMatrix (plantedPartitionB k d h) (fun _ ↦ (k : ℝ)⁻¹) ^ ℓ =
      lam ^ ℓ • (1 : Matrix (Fin k) (Fin k) ℝ) + ((1 - lam ^ ℓ) / (k : ℝ)) • allOnesMat k := by
  dsimp only
  set lam : ℝ := ((k : ℝ) * h - 1) / ((k : ℝ) - 1)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hbeta : (1 - h) / ((k : ℝ) - 1) = (1 - lam) / (k : ℝ) := by
    dsimp [lam]; field_simp [hk0, hk1]; ring
  have hbase : normalizedBlockMatrix (plantedPartitionB k d h) (fun _ ↦ (k : ℝ)⁻¹) =
      lam • (1 : Matrix (Fin k) (Fin k) ℝ) + ((1 - lam) / (k : ℝ)) • allOnesMat k := by
    rw [normalizedBlockMatrix_plantedPartitionB hk hd h, hbeta]
  induction ℓ with
  | zero =>
    rw [pow_zero, pow_zero, sub_self, zero_div, zero_smul, add_zero, one_smul]
  | succ ℓ ih =>
    rw [pow_succ, ih, hbase]
    have hj : allOnesMat k * allOnesMat k = (k : ℝ) • allOnesMat k := allOnesMat_sq k
    calc
      (lam ^ ℓ • (1 : Matrix (Fin k) (Fin k) ℝ) + ((1 - lam ^ ℓ) / (k : ℝ)) • allOnesMat k) *
          (lam • (1 : Matrix (Fin k) (Fin k) ℝ) + ((1 - lam) / (k : ℝ)) • allOnesMat k)
          = (lam ^ ℓ * lam) • (1 : Matrix (Fin k) (Fin k) ℝ) +
              (lam ^ ℓ * ((1 - lam) / (k : ℝ)) + ((1 - lam ^ ℓ) / (k : ℝ)) * lam +
                ((1 - lam ^ ℓ) / (k : ℝ)) * ((1 - lam) / (k : ℝ)) * (k : ℝ)) •
                allOnesMat k := by
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
              Matrix.one_mul, hj, smul_smul]
            module
      _ = lam ^ (ℓ + 1) • (1 : Matrix (Fin k) (Fin k) ℝ) +
            ((1 - lam ^ (ℓ + 1)) / (k : ℝ)) • allOnesMat k := by
          refine congrArg₂ (· + ·) (by rw [pow_succ]) ?_
          refine congrArg (· • allOnesMat k) ?_
          rw [pow_succ]
          field_simp [hk0]
          ring

/-- Exact trace `Tr(Π¹/² Bhat^ℓ Π¹/²) = k⁻¹ * (1 + (k - 1) * ((k h - 1) / (k - 1)) ^ ℓ)`
(`main.tex:2040–2043`). -/
theorem trace_piSqrt_pow_plantedPartitionB_eq {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 < d)
    (h : ℝ) (ℓ : ℕ) :
    let π : Fin k → ℝ := fun _ ↦ (k : ℝ)⁻¹
    let Bhat := normalizedBlockMatrix (plantedPartitionB k d h) π
    (sbmPiSqrtMat π * Bhat ^ ℓ * sbmPiSqrtMat π).trace =
      (k : ℝ)⁻¹ * (1 + ((k : ℝ) - 1) * (((k : ℝ) * h - 1) / ((k : ℝ) - 1)) ^ ℓ) := by
  dsimp only
  set π : Fin k → ℝ := fun _ ↦ (k : ℝ)⁻¹
  set Bhat := normalizedBlockMatrix (plantedPartitionB k d h) π
  set lam : ℝ := ((k : ℝ) * h - 1) / ((k : ℝ) - 1)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : sbmPiSqrtMat π * Bhat ^ ℓ * sbmPiSqrtMat π = (k : ℝ)⁻¹ • Bhat ^ ℓ := by
    ext u v
    rw [Matrix.mul_assoc, sbmPiSqrtMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul]
    have hsq : Real.sqrt (k : ℝ)⁻¹ * Real.sqrt (k : ℝ)⁻¹ = (k : ℝ)⁻¹ :=
      Real.mul_self_sqrt (inv_nonneg.mpr hk_pos.le)
    calc
      Real.sqrt (π u) * ((Bhat ^ ℓ) u v * Real.sqrt (π v))
          = (Real.sqrt (k : ℝ)⁻¹ * Real.sqrt (k : ℝ)⁻¹) * (Bhat ^ ℓ) u v := by simp only [π]; ring
      _ = (k : ℝ)⁻¹ * (Bhat ^ ℓ) u v := by rw [hsq]
  rw [hpi, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [show Bhat = normalizedBlockMatrix (plantedPartitionB k d h) (fun _ ↦ (k : ℝ)⁻¹) from rfl,
    pow_normalizedBlockMatrix_plantedPartitionB hk hd h ℓ, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  have htrJ : (allOnesMat k).trace = (k : ℝ) := by
    rw [Matrix.trace]
    simp [Matrix.diag_apply, allOnesMat_apply]
  rw [htrJ]
  field_simp [hk0]
  ring

/-- Exact planted-partition total-connectivity sum `∑ u v, √(π u) (Bhat^ℓ)_{uv} √(π v) = 1`
(`main.tex:2049–2052`). -/
theorem sum_piSqrt_pow_plantedPartitionB_eq {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 < d)
    (h : ℝ) (ℓ : ℕ) :
    let π : Fin k → ℝ := fun _ ↦ (k : ℝ)⁻¹
    let Bhat := normalizedBlockMatrix (plantedPartitionB k d h) π
    (∑ u : Fin k, ∑ v : Fin k, Real.sqrt (π u) * (Bhat ^ ℓ) u v * Real.sqrt (π v)) = 1 := by
  dsimp only
  set π : Fin k → ℝ := fun _ ↦ (k : ℝ)⁻¹
  let Bhat : Matrix (Fin k) (Fin k) ℝ := normalizedBlockMatrix (plantedPartitionB k d h) π
  change (∑ u : Fin k, ∑ v : Fin k, Real.sqrt (π u) * (Bhat ^ ℓ) u v * Real.sqrt (π v)) = 1
  set lam : ℝ := ((k : ℝ) * h - 1) / ((k : ℝ) - 1)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : Real.sqrt (k : ℝ)⁻¹ * Real.sqrt (k : ℝ)⁻¹ = (k : ℝ)⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr hk_pos.le)
  have hpt : ∀ u v : Fin k, Real.sqrt (π u) * (Bhat ^ ℓ) u v * Real.sqrt (π v) =
      (k : ℝ)⁻¹ * (Bhat ^ ℓ) u v := fun u v ↦ by
    calc
      Real.sqrt (π u) * (Bhat ^ ℓ) u v * Real.sqrt (π v)
          = (Real.sqrt (k : ℝ)⁻¹ * Real.sqrt (k : ℝ)⁻¹) * (Bhat ^ ℓ) u v := by simp only [π]; ring
      _ = (k : ℝ)⁻¹ * (Bhat ^ ℓ) u v := by rw [hsq]
  simp_rw [hpt, ← Finset.mul_sum]
  rw [show Bhat = normalizedBlockMatrix (plantedPartitionB k d h) (fun _ ↦ (k : ℝ)⁻¹) from rfl,
    pow_normalizedBlockMatrix_plantedPartitionB hk hd h ℓ]
  have hsum : (∑ u : Fin k, ∑ v : Fin k,
      (lam ^ ℓ • (1 : Matrix (Fin k) (Fin k) ℝ) + ((1 - lam ^ ℓ) / (k : ℝ)) • allOnesMat k) u v) =
      (k : ℝ) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, allOnesMat_apply, mul_one,
      Finset.sum_add_distrib]
    have h1 : (∑ u : Fin k, ∑ v : Fin k, lam ^ ℓ * (1 : Matrix (Fin k) (Fin k) ℝ) u v) =
        (k : ℝ) * lam ^ ℓ := by
      have hrow : ∀ u : Fin k, (∑ v : Fin k, lam ^ ℓ * (1 : Matrix (Fin k) (Fin k) ℝ) u v) =
          lam ^ ℓ := fun u ↦ by
        rw [Finset.sum_eq_single u (fun v _ hv ↦ by simp [Matrix.one_apply_ne hv.symm])
          (fun h ↦ absurd (Finset.mem_univ u) h), Matrix.one_apply_eq, mul_one]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (∑ u : Fin k, ∑ v : Fin k, (1 - lam ^ ℓ) / (k : ℝ)) =
        (k : ℝ) * (1 - lam ^ ℓ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hk0]
    rw [h1, h2]
    ring
  rw [hsum]
  exact inv_mul_cancel₀ hk0

/-- Mid-homophily symmetry (`main.tex:671`): for `k = 2` and `Even ℓ`, the planted-partition
homophily expression is invariant under `h ↦ 1 - h` (equal at `h = 0` and `h = 1`, minimal at
`h = 1 / 2`). -/
theorem planted_partition_two_even_sym (h : ℝ) {ℓ : ℕ} (hEven : Even ℓ) :
    (2 : ℝ)⁻¹ * (1 + ((2 : ℝ) - 1) * (((2 : ℝ) * (1 - h) - 1) / ((2 : ℝ) - 1)) ^ ℓ) =
      (2 : ℝ)⁻¹ * (1 + ((2 : ℝ) - 1) * (((2 : ℝ) * h - 1) / ((2 : ℝ) - 1)) ^ ℓ) := by
  have hneg : (((2 : ℝ) * (1 - h) - 1) / ((2 : ℝ) - 1)) =
      -(((2 : ℝ) * h - 1) / ((2 : ℝ) - 1)) := by ring
  rw [hneg, hEven.neg_pow]

end PlantedPartitionAlgebra

/-! ### 2. Asymptotic Specialization (`lemma:planted_partition_connectivity`) -/

section Asymptotics

/-- Lemma `lemma:planted_partition_connectivity` (`main.tex:1997–2018`,
`eq:homophily_approx`, `eq:total_conn_approx`, `eq:self_conn_approx`, and
`eq:sbm_homophily_estimates` `L667–670`): for a sequence of equi-sized `k`-community planted
partition SBMs (`2 ≤ k`) with mean degree sequence `d n` and edge homophilies `h n ∈ [0, 1]`,
satisfying `B_{uv} ≤ |V n|`, `d n = o(|V n|)`, and `(max 1 ⟨d_n⟩)^(2ℓ) = o(|V n|)` (`1 ≤ ℓ`),
asymptotically whenever `1 ≤ expectedMeanDegree (p n)`:
1. `|E[higherOrderHomophily G.moorePenroseSymmAdj ℓ (y n)] -
   k⁻¹ (1 + (k - 1)((k h n - 1)/(k - 1))^ℓ)| ≤ K ⟨d_n⟩⁻¹`,
2. `|E[higherOrderTotalConn G.moorePenroseSymmAdj ℓ] - 1| ≤ K ⟨d_n⟩⁻¹`,
3. `E[higherOrderSelfConn G.moorePenroseSymmAdj ℓ] ≤ K_self (⟨d_n⟩⁻¹ ^ ((ℓ + 1) / 2) + |V n|⁻¹)`
   (and `≤ 1` deterministically for every graph). -/
theorem planted_partition_connectivity {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {k : ℕ} (hk : 2 ≤ k) (d h : ℕ → ℝ) (y : ∀ n, V n → Fin k) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hcard : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop)
    (hd_pos : ∀ᶠ n in atTop, 0 < d n)
    (hh0 : ∀ᶠ n in atTop, 0 ≤ h n)
    (hh1 : ∀ᶠ n in atTop, h n ≤ 1)
    (hB_le_n : ∀ᶠ n in atTop, ∀ u v : Fin k,
      plantedPartitionB k (d n) (h n) u v ≤ (Fintype.card (V n) : ℝ))
    (hπ_emp : ∀ᶠ n in atTop, ∀ u : Fin k, empClassProp (y n) u = (k : ℝ)⁻¹)
    (hmean_o : d =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ))
    (hdeg2l : (fun n ↦ (max 1 (expectedMeanDegree
      (sbmEdgeProb (plantedPartitionB k (d n) (h n))
        (isSymm_plantedPartitionB k (d n) (h n)) (y n) (Fintype.card (V n))))) ^ (2 * ℓ))
      =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ)) :
    let p := fun n ↦ sbmEdgeProb (plantedPartitionB k (d n) (h n))
      (isSymm_plantedPartitionB k (d n) (h n)) (y n) (Fintype.card (V n))
    ∃ K K_self : ℝ,
      0 < K ∧ 0 < K_self ∧
      (∀ n (G : SimpleGraph (V n)), higherOrderSelfConn G.moorePenroseSymmAdj ℓ ≤ 1) ∧
      ∀ᶠ n in atTop, 1 ≤ expectedMeanDegree (p n) →
        |∫ G, higherOrderHomophily G.moorePenroseSymmAdj ℓ (y n)
            ∂(inhomogeneousRandomMeasure (V n) (p n)) -
          ((k : ℝ)⁻¹ *
            (1 + ((k : ℝ) - 1) * (((k : ℝ) * h n - 1) / ((k : ℝ) - 1)) ^ ℓ))| ≤
          K * (expectedMeanDegree (p n))⁻¹ ∧
        |∫ G, higherOrderTotalConn G.moorePenroseSymmAdj ℓ
            ∂(inhomogeneousRandomMeasure (V n) (p n)) - 1| ≤
          K * (expectedMeanDegree (p n))⁻¹ ∧
        ∫ G, higherOrderSelfConn G.moorePenroseSymmAdj ℓ
            ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
          K_self * ((expectedMeanDegree (p n))⁻¹ ^ ((ℓ + 1) / 2) +
            (Fintype.card (V n) : ℝ)⁻¹) := by
  intro p
  let B : ∀ n, Matrix (Fin k) (Fin k) ℝ := fun n ↦ plantedPartitionB k (d n) (h n)
  let hB : ∀ n, (B n).IsSymm := fun n ↦ isSymm_plantedPartitionB k (d n) (h n)
  let π : ∀ _ : ℕ, Fin k → ℝ := fun _ _ ↦ (k : ℝ)⁻¹
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hB_nn : ∀ᶠ n in atTop, ∀ u v : Fin k, 0 ≤ B n u v := by
    filter_upwards [hd_pos, hh0, hh1] with n hdp h0 h1 u v
    exact plantedPartitionB_nonneg hk hdp.le h0 h1 u v
  have hπ_pos : ∀ᶠ n in atTop, ∀ u : Fin k, 0 < π n u :=
    Eventually.of_forall fun _ _ ↦ inv_pos.mpr hk_pos
  have hd_mean_pos : ∀ᶠ n in atTop, 0 < sbmMeanDegree (B n) (π n) := by
    filter_upwards [hd_pos] with n hdp
    simpa [B, π, sbmMeanDegree_plantedPartitionB hk] using hdp
  have hB_deg : ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ u v : Fin k,
      B n u v ≤ C * sbmMeanDegree (B n) (π n) := by
    refine ⟨(k : ℝ), hk_pos, ?_⟩
    filter_upwards [hd_pos, hh0, hh1] with n hdp h0 h1 u v
    rw [show sbmMeanDegree (B n) (π n) = d n from sbmMeanDegree_plantedPartitionB hk (d n) (h n)]
    by_cases huv : u = v
    · subst huv; dsimp [B]; rw [plantedPartitionB_apply_eq]
      exact mul_le_of_le_one_right (mul_nonneg hk_pos.le hdp.le) h1
    · dsimp [B]; rw [plantedPartitionB_apply_ne _ _ huv]
      have hfrac : (1 - h n) / ((k : ℝ) - 1) ≤ 1 := by
        rw [div_le_one hk1_pos]
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact mul_le_of_le_one_right (mul_nonneg hk_pos.le hdp.le) hfrac
  have hdeg_cmp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ᶠ n in atTop, ∀ u : Fin k,
      c₁ * sbmMeanDegree (B n) (π n) ≤ sbmDegreeVec (B n) (π n) u ∧
      sbmDegreeVec (B n) (π n) u ≤ c₂ * sbmMeanDegree (B n) (π n) := by
    refine ⟨1, 1, zero_lt_one, le_rfl, Eventually.of_forall fun n u ↦ ?_⟩
    rw [one_mul, sbmDegreeVec_plantedPartitionB hk, sbmMeanDegree_plantedPartitionB hk]
    exact ⟨le_rfl, le_rfl⟩
  have hmean_o' : (fun n ↦ sbmMeanDegree (B n) (π n)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ) := by
    simpa only [B, π, sbmMeanDegree_plantedPartitionB hk] using hmean_o
  obtain ⟨K, K_self, hK, hK_self, hself, hev⟩ :=
    sbm_higher_order_homophily_bounds hB π y y hℓ hcard hB_nn hB_le_n hπ_pos hπ_emp
      hd_mean_pos hB_deg hdeg_cmp hmean_o' hdeg2l
  refine ⟨K, K_self, hK, hK_self, hself, ?_⟩
  filter_upwards [hev, hd_pos, hπ_emp] with n hn hdp hpe h1d
  have ⟨h1, h2, h3⟩ := hn h1d
  have hconf_eq : confusionMatrix (y n) (y n) = sbmPiMat (π n) := by
    ext u v
    by_cases huv : u = v
    · subst huv
      rw [confusionMatrix_apply, sbmPiMat_apply_self, show π n u = (k : ℝ)⁻¹ from rfl, ← hpe u,
        empClassProp_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [kroneckerDelta_def]
      split_ifs <;> ring
    · rw [confusionMatrix_apply, sbmPiMat_apply_of_ne _ huv]
      have h0 : ∑ i : V n, kroneckerDelta (y n i) u * kroneckerDelta (y n i) v = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          by_cases hiu : y n i = u
          · have hiv : y n i ≠ v := fun hiv' ↦ huv (hiu.symm.trans hiv')
            rw [kroneckerDelta_apply_ne hiv, mul_zero]
          · rw [kroneckerDelta_apply_ne hiu, zero_mul]
      rw [h0, mul_zero]
  have hpi_conj : (sbmPiMat (π n))ᵀ * sbmPiInvSqrtMat (π n) *
      normalizedBlockMatrix (B n) (π n) ^ ℓ * sbmPiInvSqrtMat (π n) * sbmPiMat (π n) =
      sbmPiSqrtMat (π n) * normalizedBlockMatrix (B n) (π n) ^ ℓ * sbmPiSqrtMat (π n) := by
    have hpi_sym : (sbmPiMat (π n)).IsSymm := by rw [sbmPiMat_def]; exact Matrix.isSymm_diagonal _
    have hsq : sbmPiMat (π n) * sbmPiInvSqrtMat (π n) = sbmPiSqrtMat (π n) := by
      rw [sbmPiMat_def, sbmPiInvSqrtMat_def, sbmPiSqrtMat_def, Matrix.diagonal_mul_diagonal]
      congr 1; ext u
      have hsu : Real.sqrt (π n u) ≠ 0 := (Real.sqrt_pos.mpr (inv_pos.mpr hk_pos)).ne'
      field_simp [hsu]
      exact (Real.sq_sqrt (inv_pos.mpr hk_pos).le).symm
    have hsq_r : sbmPiInvSqrtMat (π n) * sbmPiMat (π n) = sbmPiSqrtMat (π n) := by
      rw [sbmPiInvSqrtMat_def, sbmPiMat_def, sbmPiSqrtMat_def, Matrix.diagonal_mul_diagonal]
      congr 1; ext u
      have hsu : Real.sqrt (π n u) ≠ 0 := (Real.sqrt_pos.mpr (inv_pos.mpr hk_pos)).ne'
      field_simp [hsu]
      exact (Real.sq_sqrt (inv_pos.mpr hk_pos).le).symm
    rw [hpi_sym.eq, hsq, Matrix.mul_assoc, Matrix.mul_assoc, hsq_r, ← Matrix.mul_assoc]
  rw [hconf_eq, hpi_conj, trace_piSqrt_pow_plantedPartitionB_eq hk hdp (h n) ℓ] at h1
  rw [sum_piSqrt_pow_plantedPartitionB_eq hk hdp (h n) ℓ] at h2
  exact ⟨h1, h2, h3⟩

end Asymptotics

end Papers.arxiv_2508_17822
