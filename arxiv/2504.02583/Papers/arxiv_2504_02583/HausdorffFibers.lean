module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Li, Bo Wang, "Ramírez's problems and
   fibers on well approximable set of systems of affine forms", arXiv:2504.02583 (v1),
   https://arxiv.org/abs/2504.02583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.UniformRotation
public import Papers.arxiv_2504_02583.KurzweilFibers
public import Papers.arxiv_2504_02583.SuperexponentialCover
public import Papers.arxiv_2504_02583.SuperexponentialUniform

import PaperLib.Algebra.ContinuedFractions.Evaluation
import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Hausdorff Dimension of One-Dimensional Universal Shift Fibers $\Omega_\alpha(1, 1)$

This module formalizes Section 4.2 and the accompanying dimension remarks of `arXiv:2504.02583v1`:
the auxiliary $1$-dimensional fiber set $\Gamma_\alpha(1, 1)$ and its inclusions between one-sided
and two-sided uniform inhomogeneous irrational rotation sets, the universal upper bound
$\dim_{\mathrm{H}}(\Omega_\alpha(1, 1)) \le \frac{2}{w(\alpha) + 1}$ (Theorem 1.9(i), under
standard Lean axioms), the exact dimension formula
$\dim_{\mathrm{H}}(\Omega_\alpha(1, 1)) = \frac{1}{w(\alpha) + 1}$ for irrationals with
superexponential convergent denominators (Theorem 1.9(ii), upper bound under standard Lean axioms
and lower bound via Lemma 4.3 using the Kim–Liao pillar), the Liouville zero-dimension remark
(Remark 1.12, under standard Lean axioms), the existence of superexponential irrationals with any
prescribed exponent $r > 1$, and the lower bound
$\dim_{\mathrm{H}}(\{\gamma \in [0, 1) : \Omega^\gamma(1, 1) \neq \emptyset\}) \ge 1 / 2$
(Remark 1.10).

## Main declarations

- `Papers.arxiv_2504_02583.gammaVecOne`,
  `Papers.arxiv_2504_02583.vec1Equiv_image_omegaVec_eq_gammaVecOne_diff`,
  `Papers.arxiv_2504_02583.not_vec1Equiv_image_omegaVec_eq_gammaVecOne_diff_nat`,
  `Papers.arxiv_2504_02583.dimH_omegaVec_one_eq_dimH_gammaVecOne`,
  `Papers.arxiv_2504_02583.iUnion_uniformInhomApproxSet_subset_gammaVecOne`,
  `Papers.arxiv_2504_02583.gammaVecOne_subset_twoSidedUniformInhomApproxSet_one`: the auxiliary
  set $\Gamma_\alpha(1, 1)$, its countable-difference identification with $\Omega_\alpha(1, 1)$,
  the counterexample to the one-sided orbit subtraction, and its uniform rotation sandwich under
  standard Lean axioms.
- `Papers.arxiv_2504_02583.dimH_omegaVec_one_le`,
  `Papers.arxiv_2504_02583.dimH_omegaVec_one_eq`: Theorem 1.9(i)–(ii).
- `Papers.arxiv_2504_02583.dimH_omegaVec_one_eq_zero_of_liouville`: Liouville zero-dimension
  remark (Remark 1.12, under standard Lean axioms).
- `Papers.arxiv_2504_02583.exists_irrational_superexponential_exponent`,
  `Papers.arxiv_2504_02583.setOf_nonempty_omegaMat_one_eq_iUnion`,
  `Papers.arxiv_2504_02583.dimH_nonempty_omegaMat_one_ge_half`: construction of superexponential
  irrationals with prescribed exponent $r > 1$ (under standard Lean axioms) and the $1/2$ lower
  bound on $\{\gamma \in [0, 1) : \Omega^\gamma(1, 1) \neq \emptyset\}$ (Remark 1.10).
- `Papers.arxiv_2504_02583.exists_nondegenerate_omegaVec_one_le_witness`,
  `Papers.arxiv_2504_02583.exists_nondegenerate_superexponential_omegaVec_one_witness`,
  `Papers.arxiv_2504_02583.exists_nondegenerate_liouville_omegaVec_one_zero`,
  `Papers.arxiv_2504_02583.exists_counterexample_one_sided_orbit_diff`: intended-domain
  non-vacuity and counterexample witnesses for Theorem 1.9(i), Lemma 4.3 / Theorem 1.9(ii),
  Remark 1.12, and the Section 4.2 one-sided orbit subtraction step.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.02583v1`):
- Section 1.2 & Section 4.2, Theorem 1.9 (`main.tex` lines 222–225, 1037–1065):
  `gammaVecOne`, `vec1Equiv_image_omegaVec_eq_gammaVecOne_diff`,
  `not_vec1Equiv_image_omegaVec_eq_gammaVecOne_diff_nat`,
  `dimH_omegaVec_one_eq_dimH_gammaVecOne`, `iUnion_uniformInhomApproxSet_subset_gammaVecOne`,
  `gammaVecOne_subset_twoSidedUniformInhomApproxSet_one`, `dimH_omegaVec_one_le`,
  `dimH_omegaVec_one_eq`.
- Section 1.2, Remark 1.10 (`main.tex` lines 227–235): `setOf_nonempty_omegaMat_one_eq_iUnion`,
  `dimH_nonempty_omegaMat_one_ge_half`.
- Section 1.2, Remark 1.12 (`main.tex` lines 247–249): `dimH_omegaVec_one_eq_zero_of_liouville`.

## Formalization notes

In the proof of Theorem 1.9 (`main.tex` line 1044), the unnumbered display subtracts only the
one-sided positive-integer orbit $\{q\alpha + p : q \in \mathbb{N},\, p \in \mathbb{Z}\}$ from
$\Gamma_\alpha(1, 1)$; for every irrational $\alpha \in [0, 1)$, $\gamma = 1 - \alpha$ witnesses
that the full two-sided nonzero integer orbit $q \in \mathbb{Z} \setminus \{0\}$ must be removed
(`not_vec1Equiv_image_omegaVec_eq_gammaVecOne_diff_nat`, repaired in
`vec1Equiv_image_omegaVec_eq_gammaVecOne_diff`). Theorem 1.9 itself holds verbatim. See
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology DiophantineApproximation Matrix.Norms.Elementwise

namespace Papers.arxiv_2504_02583

open DiophantineApproximation

/-! ### Auxiliary Fiber Set $\Gamma_\alpha(1, 1)$ and Uniform Rotation Inclusions -/

private lemma intVecSupNorm_fin_one (q : Fin 1 → ℤ) : intVecSupNorm q = (q 0).natAbs := by
  simp [intVecSupNorm_def]

private lemma distIntVec_affineResidual_one (α γ : ℝ) (q : Fin 1 → ℤ) :
    distIntVec (affineResidual (mat11Equiv.symm α) (vec1Equiv.symm γ) q) =
      Real.distInt ((q 0 : ℝ) * α - γ) := by
  rw [distIntVec_def]
  simp [affineResidual_apply, Real.coe_toNNReal _ (Real.distInt_nonneg _), mul_comm]

private lemma distInt_intCast_mul_eq_natAbs_one (α : ℝ) (q : ℤ) :
    Real.distInt ((q : ℝ) * α) = Real.distInt ((q.natAbs : ℝ) * α) := by
  rcases le_or_gt 0 q with hnn | hneg
  · have hq : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hnn
    rw [← Int.cast_natCast, hq]
  · have hq : (q.natAbs : ℤ) = -q := Int.ofNat_natAbs_of_nonpos hneg.le
    rw [← Int.cast_natCast, hq, Int.cast_neg, neg_mul, Real.distInt_neg]

private lemma one_div_two_mul_lt_abs_convergent_err_one {α : ℝ} (hα : Irrational α) (k : ℕ) :
    1 / (2 * ((α.convergent (k + 1)).den : ℝ)) <
      |((α.convergent k).den : ℝ) * α - (α.convergent k).num| := by
  set q : ℕ := (α.convergent k).den
  set q' : ℕ := (α.convergent (k + 1)).den
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (α.convergent k).pos
  have hq'_pos : (0 : ℝ) < q' := by exact_mod_cast (α.convergent (k + 1)).pos
  have hqq' : (q : ℝ) ≤ q' := by exact_mod_cast Real.monotone_den_convergent α k.le_succ
  have hconv : |(q : ℝ) * α - ((α.convergent k).num : ℝ)| = (q : ℝ) * |α - α.convergent k| := by
    calc |(q : ℝ) * α - ((α.convergent k).num : ℝ)|
        = |(q : ℝ) * (α - (α.convergent k : ℝ))| := by
            rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hq_pos.ne']
      _ = (q : ℝ) * |α - (α.convergent k : ℝ)| := by rw [abs_mul, abs_of_pos hq_pos]
  rw [hconv]
  have hcf := mul_lt_mul_of_pos_left (Real.one_div_lt_abs_sub_convergent hα k) hq_pos
  have hlow : 1 / ((q : ℝ) + q') < (q : ℝ) * |α - α.convergent k| := by
    field_simp [hq_pos.ne'] at hcf ⊢; linarith
  exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hlow

private lemma shellMinSeries_zero_eq_top_of_irrational {α : ℝ} (hα : Irrational α) :
    shellMinSeries (mat11Equiv.symm α) 0 1 = ⊤ := by
  rw [← top_le_iff, ← not_lt]; intro hfin
  have htend := tendsto_pow_mul_shellMinDist_pow (m := 1) (n := 1) le_rfl hfin
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 4) (by norm_num)
  obtain ⟨k, hk⟩ := ((Real.tendsto_den_convergent hα).eventually_ge_atTop (max N 2 + 1)).exists
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
    cases k with
    | zero => simp [Real.convergent_zero] at hk
    | succ j => rfl⟩
  set q' : ℕ := (α.convergent (k' + 1)).den
  let t : ℕ := q' - 1
  have ht_ge_N : N ≤ t := by omega
  have ht_ge2 : 2 ≤ t := by omega
  have hlt := hN t ht_ge_N
  rw [pow_one, pow_one, Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg t) (shellMinDist_nonneg ..))] at hlt
  obtain ⟨qv, hq1, hq2, hq_eq⟩ := exists_mem_shell_eq_shellMinDist le_rfl
    (mat11Equiv.symm α) (0 : Fin 1 → ℝ) (by omega : 1 ≤ t)
  rw [intVecSupNorm_fin_one] at hq1 hq2
  have hdist_eq : shellMinDist (mat11Equiv.symm α) 0 1 t =
      Real.distInt (((qv 0).natAbs : ℝ) * α) := by
    rw [← hq_eq, show (0 : Fin 1 → ℝ) = vec1Equiv.symm 0 by ext i; fin_cases i; rfl,
      distIntVec_affineResidual_one, sub_zero, distInt_intCast_mul_eq_natAbs_one]
  have hlag := Real.abs_den_convergent_mul_sub_num_le_distInt (hα.not_of_terminatedAt k') hq1
    (by omega : (qv 0).natAbs < q')
  have herr := one_div_two_mul_lt_abs_convergent_err_one hα k'
  have hd_gt : 1 / (2 * (q' : ℝ)) < shellMinDist (mat11Equiv.symm α) 0 1 t := by
    rw [hdist_eq]; exact herr.trans_le hlag
  have hq'_pos : (0 : ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hratio : (1 / 4 : ℝ) ≤ (t : ℝ) * (1 / (2 * (q' : ℝ))) := by
    rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hnat : q' ≤ 2 * t := by omega
    have hR : (q' : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hnat
    linarith
  have hmul_gt := mul_lt_mul_of_pos_left hd_gt ht_pos
  linarith

private lemma shellMinSeries_eq_top_of_distInt_eq_zero {α γ : ℝ} (hα : Irrational α)
    {q₀ : ℤ} (hq₀ : Real.distInt ((q₀ : ℝ) * α - γ) = 0) :
    shellMinSeries (mat11Equiv.symm α) (vec1Equiv.symm γ) (q₀.natAbs + 1) = ⊤ := by
  obtain ⟨p₀, hp₀⟩ := Real.distInt_eq_zero_iff.mp hq₀
  let l : ℕ := q₀.natAbs + 1
  rw [shellMinSeries_eq_top_iff_not_summable]; intro hsum
  have hnot0 : ¬ Summable (fun t : ℕ ↦
      if 1 ≤ t then (t : ℝ) ^ 0 * (shellMinDist (mat11Equiv.symm α) 0 1 t) ^ 1 else 0) :=
    (shellMinSeries_eq_top_iff_not_summable (mat11Equiv.symm α) 0 1).mp
      (shellMinSeries_zero_eq_top_of_irrational hα)
  apply hnot0
  rw [← summable_nat_add_iff (l + q₀.natAbs)]
  rw [← summable_nat_add_iff l] at hsum
  refine Summable.of_nonneg_of_le (fun _ ↦ by
    split_ifs <;> simp [shellMinDist_nonneg]) (fun k ↦ ?_) hsum
  have hk1 : 1 ≤ k + (l + q₀.natAbs) := by omega
  have hkl : l ≤ k + l := Nat.le_add_left l k
  have hk_raw : q₀.natAbs + 1 ≤ k + l := hkl
  simp only [hk1, hk_raw, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, pow_one]
  obtain ⟨qv, hq1, hq2, hq_eq⟩ := exists_mem_shell_eq_shellMinDist le_rfl
    (mat11Equiv.symm α) (vec1Equiv.symm γ) hkl
  rw [intVecSupNorm_fin_one] at hq1 hq2
  let q' : Fin 1 → ℤ := fun _ ↦ qv 0 - q₀
  have hq'_ge1 : 1 ≤ intVecSupNorm q' := by
    rw [intVecSupNorm_fin_one]; change 1 ≤ (qv 0 - q₀).natAbs
    have hne : qv 0 ≠ q₀ := fun h ↦ by subst h; omega
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hq'_le : intVecSupNorm q' ≤ k + (l + q₀.natAbs) := by
    rw [intVecSupNorm_fin_one]; change (qv 0 - q₀).natAbs ≤ k + (l + q₀.natAbs)
    have hsub := Int.natAbs_sub_le (qv 0) q₀
    omega
  have hdist_eq : distIntVec (affineResidual (mat11Equiv.symm α) 0 q') =
      distIntVec (affineResidual (mat11Equiv.symm α) (vec1Equiv.symm γ) qv) := by
    rw [show (0 : Fin 1 → ℝ) = vec1Equiv.symm 0 by ext i; fin_cases i; rfl,
      distIntVec_affineResidual_one, distIntVec_affineResidual_one, sub_zero]
    have heq : (qv 0 : ℝ) * α - γ = ((q' 0 : ℝ) * α) + (p₀ : ℝ) := by
      dsimp [q']; push_cast; linarith
    rw [heq, Real.distInt_add_intCast]
  calc shellMinDist (mat11Equiv.symm α) 0 1 (k + (l + q₀.natAbs))
      ≤ distIntVec (affineResidual (mat11Equiv.symm α) 0 q') :=
        shellMinDist_le (mat11Equiv.symm α) 0 hq'_ge1 hq'_le
    _ = shellMinDist (mat11Equiv.symm α) (vec1Equiv.symm γ) l (k + l) := hdist_eq.trans hq_eq

/-- The auxiliary one-dimensional fiber set
$\Gamma_\alpha(1, 1) = \{\gamma \in [0, 1) : S_1(\alpha, \gamma) < \infty\}$. -/
def gammaVecOne (α : ℝ) : Set ℝ :=
  {γ ∈ Set.Ico (0 : ℝ) 1 | shellMinSeries (mat11Equiv.symm α) (vec1Equiv.symm γ) 1 < ⊤}

theorem gammaVecOne_def (α : ℝ) :
    gammaVecOne α =
      {γ ∈ Set.Ico (0 : ℝ) 1 | shellMinSeries (mat11Equiv.symm α) (vec1Equiv.symm γ) 1 < ⊤} :=
  by rfl

@[simp, grind =]
theorem mem_gammaVecOne {α γ : ℝ} :
    γ ∈ gammaVecOne α ↔
      γ ∈ Set.Ico (0 : ℝ) 1 ∧ shellMinSeries (mat11Equiv.symm α) (vec1Equiv.symm γ) 1 < ⊤ :=
  by rfl

/-- Under standard Lean axioms, for every irrational $\alpha \in [0, 1)$, the image of the shift
fiber $\Omega_\alpha(1, 1)$ under `vec1Equiv` equals $\Gamma_\alpha(1, 1)$ minus the countable
orbit $\{\gamma \in \mathbb{R} : \exists q \in \mathbb{Z} \setminus \{0\},\,
\langle q\alpha - \gamma \rangle = 0\}$. -/
theorem vec1Equiv_image_omegaVec_eq_gammaVecOne_diff {α : ℝ}
    (hα_mem : α ∈ Set.Ico (0 : ℝ) 1) (hα : Irrational α) :
    vec1Equiv '' omegaVec 1 1 (mat11Equiv.symm α) =
      gammaVecOne α \ {γ : ℝ | ∃ q : ℤ, q ≠ 0 ∧ Real.distInt ((q : ℝ) * α - γ) = 0} := by
  have hA_cube : mat11Equiv.symm α ∈ unitCubeMat 1 1 := fun _ _ ↦ hα_mem
  ext γ
  simp only [mem_image, Set.mem_sdiff, mem_gammaVecOne, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv_mem, rfl⟩
    have hv_eq : v = vec1Equiv.symm (vec1Equiv v) := (vec1Equiv.symm_apply_apply v).symm
    have hv_cube : vec1Equiv.symm (vec1Equiv v) ∈ unitCubeVec 1 :=
      hv_eq ▸ omegaVec_subset_unitCubeVec 1 1 (mat11Equiv.symm α) hv_mem
    have hall := (mem_omegaPairs_iff_forall_shellMinSeries_lt_top le_rfl hA_cube hv_cube).mp
      (hv_eq ▸ hv_mem)
    refine ⟨⟨mem_unitCubeVec.mp hv_cube 0, hall 1 le_rfl⟩, ?_⟩
    rintro ⟨q₀, _, hq₀⟩
    exact (hall (q₀.natAbs + 1) (Nat.succ_pos _)).ne
      (shellMinSeries_eq_top_of_distInt_eq_zero hα hq₀)
  · rintro ⟨⟨hγ_ico, hS1⟩, hno_zero⟩
    refine ⟨vec1Equiv.symm γ, ?_, vec1Equiv.apply_symm_apply γ⟩
    have hγ_cube : vec1Equiv.symm γ ∈ unitCubeVec 1 := mem_unitCubeVec.mpr fun _ ↦ hγ_ico
    refine (mem_omegaVec_iff_shellMinSeries_one_lt_top le_rfl hA_cube hγ_cube ?_).mpr hS1
    intro q hq_ne
    have hq0_ne : q 0 ≠ 0 := fun h0 ↦ hq_ne (funext fun i ↦ by fin_cases i; exact h0)
    rw [distIntVec_affineResidual_one]
    exact (Real.distInt_nonneg _).lt_of_ne' fun h0 ↦ hno_zero ⟨q 0, hq0_ne, h0⟩

/-- Under standard Lean axioms, for every irrational $\alpha \in [0, 1)$, subtracting only the
one-sided orbit $\{q\alpha + p : q \in \mathbb{N},\, p \in \mathbb{Z}\}$ from
$\Gamma_\alpha(1, 1)$ does not equal `vec1Equiv '' omegaVec 1 1 (mat11Equiv.symm α)`: the shift
$\gamma = 1 - \alpha \in [0, 1)$ belongs to the right-hand side (via $q = -1$) but lies outside
the universal fiber $\Omega_\alpha(1, 1)$. -/
theorem not_vec1Equiv_image_omegaVec_eq_gammaVecOne_diff_nat {α : ℝ}
    (hα_mem : α ∈ Set.Ico (0 : ℝ) 1) (hα : Irrational α) :
    vec1Equiv '' omegaVec 1 1 (mat11Equiv.symm α) ≠
      gammaVecOne α \ {γ : ℝ | ∃ (q : ℕ) (p : ℤ), γ = (q : ℝ) * α + (p : ℝ)} := by
  intro heq
  have hα_pos : 0 < α :=
    hα_mem.1.lt_of_ne' fun h0 ↦ hα.ne_rat 0 (by simpa using h0)
  let γ : ℝ := 1 - α
  have hγ_ico : γ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by dsimp [γ]; linarith [hα_mem.2], by dsimp [γ]; linarith⟩
  have hdist_neg1 : Real.distInt (((-1 : ℤ) : ℝ) * α - γ) = 0 := by
    rw [Real.distInt_eq_zero_iff]
    exact ⟨-1, by dsimp [γ]; push_cast; ring⟩
  have hγ_gamma : γ ∈ gammaVecOne α := by
    refine ⟨hγ_ico, (shellMinSeries_lt_top_iff_summable ..).mpr ?_⟩
    refine summable_zero.congr fun t ↦ ?_
    split_ifs with ht
    · have h0 : shellMinDist (mat11Equiv.symm α) (vec1Equiv.symm γ) 1 t = 0 := by
        refine le_antisymm ?_ (shellMinDist_nonneg ..)
        let qv : Fin 1 → ℤ := fun _ ↦ -1
        have hqv1 : 1 ≤ intVecSupNorm qv := by rw [intVecSupNorm_fin_one]; simp [qv]
        have hqvt : intVecSupNorm qv ≤ t := by rw [intVecSupNorm_fin_one]; simpa [qv] using ht
        calc shellMinDist (mat11Equiv.symm α) (vec1Equiv.symm γ) 1 t
            ≤ distIntVec (affineResidual (mat11Equiv.symm α) (vec1Equiv.symm γ) qv) :=
              shellMinDist_le _ _ hqv1 hqvt
          _ = Real.distInt (((-1 : ℤ) : ℝ) * α - γ) := by
              simpa [qv] using distIntVec_affineResidual_one α γ qv
          _ = 0 := hdist_neg1
      simp [h0]
    · rfl
  have hγ_not_nat : γ ∉ {x : ℝ | ∃ (q : ℕ) (p : ℤ), x = (q : ℝ) * α + (p : ℝ)} := by
    rintro ⟨q, p, hqp⟩
    have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hrat : α = (((1 - p : ℤ) : ℚ) / ((q + 1 : ℕ) : ℚ) : ℚ) := by
      push_cast
      rw [eq_div_iff hq1_pos.ne']
      dsimp [γ] at hqp
      linarith
    exact hα.ne_rat (((1 - p : ℤ) : ℚ) / ((q + 1 : ℕ) : ℚ)) hrat
  have hγ_rhs : γ ∈ gammaVecOne α \
      {x : ℝ | ∃ (q : ℕ) (p : ℤ), x = (q : ℝ) * α + (p : ℝ)} := ⟨hγ_gamma, hγ_not_nat⟩
  rw [← heq, vec1Equiv_image_omegaVec_eq_gammaVecOne_diff hα_mem hα] at hγ_rhs
  exact hγ_rhs.2 ⟨-1, by decide, hdist_neg1⟩

/-- Under standard Lean axioms, for every irrational $\alpha \in [0, 1)$,
$\dim_{\mathrm{H}}(\Omega_\alpha(1, 1)) = \dim_{\mathrm{H}}(\Gamma_\alpha(1, 1))$. -/
theorem dimH_omegaVec_one_eq_dimH_gammaVecOne {α : ℝ}
    (hα_mem : α ∈ Set.Ico (0 : ℝ) 1) (hα : Irrational α) :
    dimH (omegaVec 1 1 (mat11Equiv.symm α)) = dimH (gammaVecOne α) := by
  let C : Set ℝ := {γ : ℝ | ∃ q : ℤ, q ≠ 0 ∧ Real.distInt ((q : ℝ) * α - γ) = 0}
  have hC_count : C.Countable := by
    refine (Set.countable_range fun pq : ℤ × ℤ ↦ (pq.1 : ℝ) * α - (pq.2 : ℝ)).mono ?_
    rintro γ ⟨q, _, h0⟩
    obtain ⟨p, hp⟩ := Real.distInt_eq_zero_iff.mp h0
    exact ⟨(q, p), by dsimp; linarith⟩
  rw [← vec1Equiv.isometry.dimH_image, vec1Equiv_image_omegaVec_eq_gammaVecOne_diff hα_mem hα]
  refine le_antisymm (dimH_mono sdiff_subset) ?_
  calc dimH (gammaVecOne α)
      ≤ dimH ((gammaVecOne α \ C) ∪ C) := dimH_mono (subset_sdiff_union _ _)
    _ = max (dimH (gammaVecOne α \ C)) (dimH C) := dimH_union _ _
    _ = dimH (gammaVecOne α \ C) := by simp [hC_count.dimH_zero]

/-- Under standard Lean axioms, $\bigcup_{\tau > 1} \mathcal{U}_\tau[\alpha] \subseteq
\Gamma_\alpha(1, 1)$ for every $\alpha \in \mathbb{R}$. -/
theorem iUnion_uniformInhomApproxSet_subset_gammaVecOne (α : ℝ) :
    (⋃ (τ : ℝ) (_ : 1 < τ), uniformInhomApproxSet α τ) ⊆ gammaVecOne α := by
  intro γ hγ
  simp only [mem_iUnion, exists_prop, mem_uniformInhomApproxSet] at hγ
  obtain ⟨τ, hτ, hγ_ico, hev⟩ := hγ
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨hγ_ico, (shellMinSeries_lt_top_iff_summable ..).mpr ?_⟩
  let K : ℕ := max Q₀ 1
  rw [← summable_nat_add_iff K]
  have hp : Summable (fun t : ℕ ↦ ((t : ℝ) ^ τ)⁻¹) := Real.summable_nat_rpow_inv.mpr hτ
  refine Summable.of_nonneg_of_le (fun k ↦ by
    split_ifs <;> simp [shellMinDist_nonneg]) (fun k ↦ ?_) ((summable_nat_add_iff K).mpr hp)
  have hk1 : 1 ≤ k + K := by omega
  simp only [hk1, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, pow_one]
  obtain ⟨q, hq1, hqQ, hdist⟩ := hQ₀ (k + K) (by omega)
  let qv : Fin 1 → ℤ := fun _ ↦ (q : ℤ)
  have hqv1 : 1 ≤ intVecSupNorm qv := by rw [intVecSupNorm_fin_one]; simpa [qv] using hq1
  have hqvQ : intVecSupNorm qv ≤ k + K := by rw [intVecSupNorm_fin_one]; simpa [qv] using hqQ
  have hle : shellMinDist (mat11Equiv.symm α) (vec1Equiv.symm γ) 1 (k + K) ≤
      Real.distInt ((q : ℝ) * α - γ) := by
    simpa [distIntVec_affineResidual_one, qv] using
      shellMinDist_le (mat11Equiv.symm α) (vec1Equiv.symm γ) hqv1 hqvQ
  exact hle.trans (hdist.le.trans_eq (Real.rpow_neg (Nat.cast_nonneg _) τ))

/-- Under standard Lean axioms, $\Gamma_\alpha(1, 1) \subseteq \mathcal{U}_1^{\pm}[\alpha]$ for
every $\alpha \in \mathbb{R}$, by the generalized Olivier asymptotic
`tendsto_pow_mul_shellMinDist_pow`. -/
theorem gammaVecOne_subset_twoSidedUniformInhomApproxSet_one (α : ℝ) :
    gammaVecOne α ⊆ twoSidedUniformInhomApproxSet α 1 := by
  rintro γ ⟨hγ_ico, hS1⟩
  refine ⟨hγ_ico, ?_⟩
  have htend := tendsto_pow_mul_shellMinDist_pow (m := 1) (n := 1) le_rfl hS1
  filter_upwards [Filter.eventually_ge_atTop 1,
    htend.eventually (gt_mem_nhds zero_lt_one)] with Q hQ1 hQlt
  obtain ⟨qv, hq1, hq2, hq_eq⟩ := exists_mem_shell_eq_shellMinDist le_rfl
    (mat11Equiv.symm α) (vec1Equiv.symm γ) hQ1
  rw [intVecSupNorm_fin_one] at hq1 hq2
  rw [distIntVec_affineResidual_one] at hq_eq
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  refine ⟨qv 0, hq1, hq2, ?_⟩
  rw [hq_eq, Real.rpow_neg_one, inv_eq_one_div, lt_div_iff₀' hQ_pos]
  simpa [pow_one] using hQlt

/-! ### Hausdorff Dimension of $\Omega_\alpha(1, 1)$ and Liouville Case -/

/-- Under standard Lean axioms, for every irrational $\alpha \in [0, 1)$,
$\dim_{\mathrm{H}}(\Omega_\alpha(1, 1)) \le \frac{2}{w(\alpha) + 1}$. -/
theorem dimH_omegaVec_one_le {α : ℝ} (hα_mem : α ∈ Set.Ico (0 : ℝ) 1) (hα : Irrational α) :
    dimH (omegaVec 1 1 (mat11Equiv.symm α)) ≤ 2 / (TauCeti.simultaneousExponent ![α] + 1) := by
  rw [dimH_omegaVec_one_eq_dimH_gammaVecOne hα_mem hα]
  exact (dimH_mono (gammaVecOne_subset_twoSidedUniformInhomApproxSet_one α)).trans
    (dimH_twoSidedUniformInhomApproxSet_one_le hα)

/-- For every irrational $\alpha \in [0, 1)$ whose continued-fraction convergent denominators
satisfy $\liminf_{k \to \infty} \frac{\log q_{k+1}}{\log q_k} > 1$, one has
$\dim_{\mathrm{H}}(\Omega_\alpha(1, 1)) = \frac{1}{w(\alpha) + 1}$.
The upper bound is proved under standard Lean axioms; the lower bound uses the Kim–Liao pillar
`PaperLib.DiophantineApproximation.kim_liao_dimH_uniformInhomApproxSet`. -/
theorem dimH_omegaVec_one_eq {α : ℝ} (hα_mem : α ∈ Set.Ico (0 : ℝ) 1) (hα : Irrational α)
    (hliminf : 1 < Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
      (Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den)) Filter.atTop) :
    dimH (omegaVec 1 1 (mat11Equiv.symm α)) = 1 / (TauCeti.simultaneousExponent ![α] + 1) := by
  rw [dimH_omegaVec_one_eq_dimH_gammaVecOne hα_mem hα]
  refine le_antisymm ?_ ?_
  · exact (dimH_mono (gammaVecOne_subset_twoSidedUniformInhomApproxSet_one α)).trans
      (dimH_twoSidedUniformInhomApproxSet_one_le_inv_add_one hα hliminf)
  · rw [← (dimH_uniformInhomApproxSet_of_superexponential hα_mem hα hliminf).1]
    exact dimH_mono (iUnion_uniformInhomApproxSet_subset_gammaVecOne α)

/-- Under standard Lean axioms, for every irrational Liouville number $\alpha \in [0, 1)$
(i.e. $w(\alpha) = \infty$), $\dim_{\mathrm{H}}(\Omega_\alpha(1, 1)) = 0$. -/
theorem dimH_omegaVec_one_eq_zero_of_liouville {α : ℝ} (hα_mem : α ∈ Set.Ico (0 : ℝ) 1)
    (hα : Irrational α) (hw : TauCeti.simultaneousExponent ![α] = ⊤) :
    dimH (omegaVec 1 1 (mat11Equiv.symm α)) = 0 := by
  have hle := dimH_omegaVec_one_le hα_mem hα
  rw [hw] at hle
  simpa using hle

/-! ### Superexponential Irrational Construction and Lower Bound $1 / 2$ -/

private noncomputable def superexpStep (r : ℝ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 1, 0)
  | k + 1 =>
      let prev := superexpStep r k
      let d : ℕ := if k = 0 then 2 else max 1 ⌊(prev.2.1 : ℝ) ^ (r - 1)⌋₊
      (prev.2.1, d * prev.2.1 + prev.1, d)

/-- Under standard Lean axioms, for every real $r > 1$, there exists an irrational number
$\alpha \in [0, 1)$ whose continued-fraction convergent denominators satisfy
$\lim_{k \to \infty} \frac{\log q_{k+1}}{\log q_k} = r$; in particular, both the `liminf` growth
rate and the simultaneous exponent $w(\alpha)$ equal `ENNReal.ofReal r`. -/
theorem exists_irrational_superexponential_exponent {r : ℝ} (hr : 1 < r) :
    ∃ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational α ∧
      Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den)) Filter.atTop =
        ENNReal.ofReal r ∧
      TauCeti.simultaneousExponent ![α] = ENNReal.ofReal r := by
  let a : ℕ → ℕ := fun k ↦ (superexpStep r k).2.2
  let q : ℕ → ℕ := fun k ↦ (superexpStep r k).2.1
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun i hi ↦ by
    cases i with
    | zero => omega
    | succ k =>
        dsimp [a, superexpStep]
        split_ifs
        · omega
        · exact le_max_left 1 _
  let α : ℝ := GenContFract.infEvalInt 0 a
  have hα_mem : α ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(GenContFract.infEvalInt_zero_pos ha).le, GenContFract.infEvalInt_zero_lt_one ha⟩
  have hα_irr : Irrational α := GenContFract.irrational_infEvalInt 0 ha
  have hpair_s : ∀ k : ℕ,
      ∃ gp : GenContFract.Pair ℝ,
        (GenContFract.of α).s.get? k = some gp ∧ gp.a = 1 ∧ gp.b = (a (k + 1) : ℝ) := fun k ↦ by
    obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp (hα_irr.not_of_terminatedAt k)
    have hga : gp.a = 1 := (GenContFract.of_partNum_eq_one_and_exists_int_partDen_eq hgp).1
    have hpd : (GenContFract.of α).partDens.get? k = some gp.b := GenContFract.partDen_eq_s_b hgp
    have hcf := GenContFract.of_partDens_get?_eq_cfDigit hα_mem (hα_irr.not_of_terminatedAt k)
    have hdig : GenContFract.cfDigit α (k + 1) = a (k + 1) :=
      GenContFract.cfDigit_infEvalInt_zero ha (Nat.succ_pos k)
    rw [hpd, hdig] at hcf
    exact ⟨gp, hgp, hga, Option.some.inj hcf⟩
  have hq_fst : ∀ k : ℕ, (superexpStep r (k + 1)).1 = q k := fun _ ↦ rfl
  have hq_rec : ∀ k : ℕ, q (k + 2) = a (k + 2) * q (k + 1) + q k := fun k ↦ by
    dsimp [q, a, superexpStep]
  have hden_pair : ∀ k : ℕ,
      (GenContFract.of α).dens k = (q k : ℝ) ∧
        (GenContFract.of α).dens (k + 1) = (q (k + 1) : ℝ) := fun k ↦ by
    induction k with
    | zero =>
        obtain ⟨gp, hgp, _, hgb⟩ := hpair_s 0
        refine ⟨by simp [q, superexpStep], ?_⟩
        rw [GenContFract.first_den_eq hgp, hgb]
        simp [q, a, superexpStep]
    | succ k ih =>
        obtain ⟨gp, hgp, hga, hgb⟩ := hpair_s (k + 1)
        refine ⟨ih.2, ?_⟩
        rw [GenContFract.dens_recurrence hgp ih.1 ih.2, hga, hgb, one_mul, hq_rec k]
        push_cast; ring
  have hden_eq : ∀ k : ℕ, (α.convergent k).den = q k := fun k ↦ by
    have h := (Real.den_convergent α k).trans (hden_pair k).1
    exact_mod_cast h
  have hq_top : Tendsto q atTop atTop := by
    simpa [hden_eq] using Real.tendsto_den_convergent hα_irr
  have hlog_top : Tendsto (fun k : ℕ ↦ Real.log (q k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hq_top)
  have hrpow_top : Tendsto (fun k : ℕ ↦ (q k : ℝ) ^ (r - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hr)).comp (tendsto_natCast_atTop_atTop.comp hq_top)
  have htend_err : Tendsto (fun k : ℕ ↦ Real.log 2 / Real.log (q k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hratio_tend : Tendsto (fun k : ℕ ↦
      Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den) atTop (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa [sub_zero] using (tendsto_const_nhds (x := r)).sub htend_err)
      (by simpa [add_zero] using (tendsto_const_nhds (x := r)).add htend_err) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1, hq_top.eventually_ge_atTop 2,
        hrpow_top.eventually_ge_atTop 2] with k hk1 hqk2 hrp2
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [hden_eq (j + 1), hden_eq (j + 1 + 1)]
      have hqj1_pos : (0 : ℝ) < q (j + 1) := by exact_mod_cast (by omega : 0 < q (j + 1))
      have hlog_pos : 0 < Real.log (q (j + 1) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < q (j + 1)))
      have ha_eq : a (j + 2) = ⌊(q (j + 1) : ℝ) ^ (r - 1)⌋₊ := by
        have hfl2 : 2 ≤ ⌊(q (j + 1) : ℝ) ^ (r - 1)⌋₊ := Nat.le_floor (by exact_mod_cast hrp2)
        have hmax : max 1 ⌊(q (j + 1) : ℝ) ^ (r - 1)⌋₊ = ⌊(q (j + 1) : ℝ) ^ (r - 1)⌋₊ :=
          max_eq_right (by omega)
        simpa [a, q, superexpStep] using hmax
      have ha_ge : (q (j + 1) : ℝ) ^ (r - 1) / 2 ≤ (a (j + 2) : ℝ) := by
        rw [ha_eq]
        linarith [Nat.sub_one_lt_floor ((q (j + 1) : ℝ) ^ (r - 1))]
      have hq2_ge : (q (j + 1) : ℝ) ^ r / 2 ≤ (q (j + 2) : ℝ) := by
        have hrecR : (q (j + 2) : ℝ) = (a (j + 2) : ℝ) * (q (j + 1) : ℝ) + (q j : ℝ) := by
          exact_mod_cast hq_rec j
        have hr_split : (q (j + 1) : ℝ) ^ r = (q (j + 1) : ℝ) ^ (r - 1) * (q (j + 1) : ℝ) := by
          rw [← Real.rpow_add_one hqj1_pos.ne', sub_add_cancel]
        have hmul := mul_le_mul_of_nonneg_right ha_ge hqj1_pos.le
        have hq_nn : (0 : ℝ) ≤ q j := Nat.cast_nonneg _
        linarith
      have hlog_ge : r * Real.log (q (j + 1) : ℝ) - Real.log 2 ≤ Real.log (q (j + 2) : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hq2_ge
        rw [Real.log_div (Real.rpow_pos_of_pos hqj1_pos r).ne' two_ne_zero,
          Real.log_rpow hqj1_pos] at h1
        linarith
      rw [le_div_iff₀ hlog_pos, sub_mul, div_mul_cancel₀ _ hlog_pos.ne']
      exact hlog_ge
    · filter_upwards [Filter.eventually_ge_atTop 1, hq_top.eventually_ge_atTop 2,
        hrpow_top.eventually_ge_atTop 2] with k hk1 hqk2 hrp2
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [hden_eq (j + 1), hden_eq (j + 1 + 1)]
      have hqj1_pos : (0 : ℝ) < q (j + 1) := by exact_mod_cast (by omega : 0 < q (j + 1))
      have hlog_pos : 0 < Real.log (q (j + 1) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < q (j + 1)))
      have ha_eq : a (j + 2) = ⌊(q (j + 1) : ℝ) ^ (r - 1)⌋₊ := by
        have hfl2 : 2 ≤ ⌊(q (j + 1) : ℝ) ^ (r - 1)⌋₊ := Nat.le_floor (by exact_mod_cast hrp2)
        have hmax : max 1 ⌊(q (j + 1) : ℝ) ^ (r - 1)⌋₊ = ⌊(q (j + 1) : ℝ) ^ (r - 1)⌋₊ :=
          max_eq_right (by omega)
        simpa [a, q, superexpStep] using hmax
      have ha_le : (a (j + 2) : ℝ) ≤ (q (j + 1) : ℝ) ^ (r - 1) := by
        rw [ha_eq]; exact Nat.floor_le (by positivity)
      have hqj_le : (q j : ℝ) ≤ (q (j + 1) : ℝ) := by
        have hmono := Real.monotone_den_convergent α j.le_succ
        dsimp only at hmono
        rw [hden_eq j, hden_eq (j + 1)] at hmono
        exact_mod_cast hmono
      have hq2_le : (q (j + 2) : ℝ) ≤ 2 * (q (j + 1) : ℝ) ^ r := by
        have hrecR : (q (j + 2) : ℝ) = (a (j + 2) : ℝ) * (q (j + 1) : ℝ) + (q j : ℝ) := by
          exact_mod_cast hq_rec j
        have hr_split : (q (j + 1) : ℝ) ^ r = (q (j + 1) : ℝ) ^ (r - 1) * (q (j + 1) : ℝ) := by
          rw [← Real.rpow_add_one hqj1_pos.ne', sub_add_cancel]
        have hmul := mul_le_mul_of_nonneg_right ha_le hqj1_pos.le
        have hpow_ge : (q (j + 1) : ℝ) ≤ (q (j + 1) : ℝ) ^ r := by
          nlinarith [hqj1_pos, hrp2]
        linarith
      have hq2_pos : (0 : ℝ) < q (j + 2) := by
        rw [← hden_eq (j + 2)]; exact_mod_cast (α.convergent (j + 2)).pos
      have hlog_le : Real.log (q (j + 2) : ℝ) ≤ r * Real.log (q (j + 1) : ℝ) + Real.log 2 := by
        have h1 := Real.log_le_log hq2_pos hq2_le
        rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hqj1_pos r).ne',
          Real.log_rpow hqj1_pos] at h1
        linarith
      rw [div_le_iff₀ hlog_pos, add_mul, div_mul_cancel₀ _ hlog_pos.ne']
      exact hlog_le
  have htend_enn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal
      (Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den))
      atTop (𝓝 (ENNReal.ofReal r)) :=
    ENNReal.tendsto_ofReal hratio_tend
  have hw_eq : TauCeti.simultaneousExponent ![α] = ENNReal.ofReal r := by
    have h1 : TauCeti.simultaneousExponent ![α] + 1 = ENNReal.ofReal r + 1 := by
      rw [hα_irr.simultaneousExponent_add_one,
        TauCeti.irrationalityExponent_eq_one_add_limsup hα_irr, htend_enn.limsup_eq, add_comm]
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp h1
  exact ⟨α, hα_mem, hα_irr, htend_enn.liminf_eq, hw_eq⟩

/-- Union identity for nonempty $1$-dimensional matrix fibers:
$\{\gamma \in [0, 1) : \Omega^\gamma(1, 1) \neq \emptyset\} =
\bigcup_{\alpha \in [0, 1)} \Omega_\alpha(1, 1)$ (in `Fin 1 → ℝ`). -/
theorem setOf_nonempty_omegaMat_one_eq_iUnion :
    {γ : Fin 1 → ℝ | γ ∈ unitCubeVec 1 ∧ (omegaMat 1 1 γ).Nonempty} =
      ⋃ α ∈ Set.Ico (0 : ℝ) 1, omegaVec 1 1 (mat11Equiv.symm α) := by
  ext γ
  simp only [Set.mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨_, A, hA⟩
    have hA_cube : A ∈ unitCubeMat 1 1 := (omegaPairs_subset_prod 1 1 hA).1
    refine ⟨mat11Equiv A, hA_cube 0 0, ?_⟩
    rw [mem_omegaVec, mat11Equiv.symm_apply_apply]
    exact hA
  · rintro ⟨α, _, hmem⟩
    exact ⟨(omegaPairs_subset_prod 1 1 hmem).2, mat11Equiv.symm α, hmem⟩

/-- The set of shifts $\gamma \in [0, 1)$ whose $1$-dimensional matrix fiber $\Omega^\gamma(1, 1)$
is nonempty has Hausdorff dimension at least $1 / 2$.
Uses `dimH_omegaVec_one_eq` (via the Kim–Liao pillar). -/
theorem dimH_nonempty_omegaMat_one_ge_half :
    (1 / 2 : ℝ≥0∞) ≤ dimH {γ : Fin 1 → ℝ | γ ∈ unitCubeVec 1 ∧ (omegaMat 1 1 γ).Nonempty} := by
  let seq_r : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have htend_r : Tendsto seq_r atTop (𝓝 (1 : ℝ)) := by
    simpa [seq_r, one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htend_val : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0∞) / (ENNReal.ofReal (seq_r n) + 1)) atTop
      (𝓝 (1 / 2 : ℝ≥0∞)) := by
    have hreal : Tendsto (fun n : ℕ ↦ 1 / (seq_r n + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa only [one_div, one_add_one_eq_two] using
        (htend_r.add (tendsto_const_nhds (x := (1 : ℝ)))).inv₀ (by norm_num)
    have h12 : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [← h12]
    refine (ENNReal.tendsto_ofReal hreal).congr fun n ↦ ?_
    have hr_pos : 0 < seq_r n := by dsimp [seq_r]; positivity
    rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_one,
      ENNReal.ofReal_add hr_pos.le zero_le_one, ENNReal.ofReal_one]
  refine le_of_tendsto_of_tendsto' htend_val tendsto_const_nhds fun n ↦ ?_
  have hr1 : 1 < seq_r n := by
    dsimp [seq_r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  obtain ⟨α, hα_mem, hα_irr, hliminf, hw⟩ := exists_irrational_superexponential_exponent hr1
  have hlim1 : 1 < Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
      (Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den)) Filter.atTop := by
    rw [hliminf, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr1)).mpr hr1
  have hdim := dimH_omegaVec_one_eq hα_mem hα_irr hlim1
  rw [hw] at hdim
  rw [← hdim, setOf_nonempty_omegaMat_one_eq_iUnion]
  exact dimH_mono
    (Set.subset_iUnion₂ (s := fun a (_ : a ∈ Set.Ico (0 : ℝ) 1) ↦ omegaVec 1 1 (mat11Equiv.symm a))
      α hα_mem)

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete intended-domain witness under standard Lean axioms:
$\alpha = \sqrt{2} - 1 \in [0, 1) \setminus \mathbb{Q}$ satisfies all hypotheses of
`dimH_omegaVec_one_le`. -/
theorem exists_nondegenerate_omegaVec_one_le_witness :
    ∃ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational α ∧
      dimH (omegaVec 1 1 (mat11Equiv.symm α)) ≤ 2 / (TauCeti.simultaneousExponent ![α] + 1) := by
  let α : ℝ := Real.sqrt 2 - 1
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hα_mem : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [α]; nlinarith, by dsimp [α]; nlinarith⟩
  have hα_irr : Irrational α := by simpa [α] using irrational_sqrt_two.sub_intCast 1
  exact ⟨α, hα_mem, hα_irr, dimH_omegaVec_one_le hα_mem hα_irr⟩

/-- Concrete superexponential intended-domain witness with finite exponent $w(\alpha) = 2$:
$\alpha \in [0, 1) \setminus \mathbb{Q}$ satisfies
$\liminf_{k \to \infty} \frac{\log q_{k+1}}{\log q_k} = 2 > 1$ and
$\dim_{\mathrm{H}}(\Omega_\alpha(1, 1)) = 1 / 3$. -/
theorem exists_nondegenerate_superexponential_omegaVec_one_witness :
    ∃ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational α ∧
      1 < Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den)) Filter.atTop ∧
      TauCeti.simultaneousExponent ![α] = 2 ∧
      dimH (omegaVec 1 1 (mat11Equiv.symm α)) = 1 / 3 := by
  obtain ⟨α, hα_mem, hα_irr, hliminf, hw⟩ :=
    exists_irrational_superexponential_exponent (r := 2) one_lt_two
  have hlim1 : 1 < Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
      (Real.log (α.convergent (k + 1)).den / Real.log (α.convergent k).den)) Filter.atTop := by
    rw [hliminf, ENNReal.ofReal_ofNat]; norm_num
  have hw2 : TauCeti.simultaneousExponent ![α] = 2 := by simpa using hw
  have hdim := dimH_omegaVec_one_eq hα_mem hα_irr hlim1
  rw [hw2] at hdim
  refine ⟨α, hα_mem, hα_irr, hlim1, hw2, ?_⟩
  simpa [show (2 : ℝ≥0∞) + 1 = 3 by norm_num] using hdim

/-- Concrete Liouville intended-domain witness under standard Lean axioms:
$\alpha = \{L_2\} \in [0, 1) \setminus \mathbb{Q}$ (fractional part of Liouville's constant)
satisfies $w(\alpha) = \infty$ and $\dim_{\mathrm{H}}(\Omega_\alpha(1, 1)) = 0$. -/
theorem exists_nondegenerate_liouville_omegaVec_one_zero :
    ∃ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational α ∧ TauCeti.simultaneousExponent ![α] = ⊤ ∧
      dimH (omegaVec 1 1 (mat11Equiv.symm α)) = 0 := by
  let α : ℝ := Int.fract (liouvilleNumber 2)
  have hL : Liouville (liouvilleNumber 2) := liouville_liouvilleNumber le_rfl
  have hα_mem : α ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hα_eq : α = liouvilleNumber 2 + ((-⌊liouvilleNumber 2⌋ : ℤ) : ℚ) := by
    dsimp [α]; rw [Int.fract]; push_cast; ring
  have hα_irr : Irrational α := by
    rw [hα_eq]; exact hL.irrational.add_ratCast _
  have hirr_top : TauCeti.irrationalityExponent α = ⊤ := by
    rw [hα_eq, TauCeti.irrationalityExponent_add_ratCast,
      TauCeti.irrationalityExponent_eq_top_iff]
    exact hL
  have hw_top : TauCeti.simultaneousExponent ![α] = ⊤ := by
    have hadd := hα_irr.simultaneousExponent_add_one
    rw [hirr_top] at hadd
    exact (ENNReal.add_eq_top.mp hadd).resolve_right ENNReal.one_ne_top
  exact ⟨α, hα_mem, hα_irr, hw_top, dimH_omegaVec_one_eq_zero_of_liouville hα_mem hα_irr hw_top⟩

/-- Concrete intended-domain counterexample under standard Lean axioms showing that
$\alpha = \sqrt{2} - 1 \in [0, 1) \setminus \mathbb{Q}$ fails the one-sided orbit subtraction
identity $\Omega_\alpha(1, 1) = \Gamma_\alpha(1, 1) \setminus \{q\alpha + p : q \in \mathbb{N},\,
p \in \mathbb{Z}\}$. -/
theorem exists_counterexample_one_sided_orbit_diff :
    ∃ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational α ∧
      vec1Equiv '' omegaVec 1 1 (mat11Equiv.symm α) ≠
        gammaVecOne α \ {γ : ℝ | ∃ (q : ℕ) (p : ℤ), γ = (q : ℝ) * α + (p : ℝ)} := by
  let α : ℝ := Real.sqrt 2 - 1
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hα_mem : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [α]; nlinarith, by dsimp [α]; nlinarith⟩
  have hα_irr : Irrational α := by simpa [α] using irrational_sqrt_two.sub_intCast 1
  exact ⟨α, hα_mem, hα_irr, not_vec1Equiv_image_omegaVec_eq_gammaVecOne_diff_nat hα_mem hα_irr⟩

end Papers.arxiv_2504_02583
