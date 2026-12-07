module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, Joonwoo Bae, "Quantum Advantage in Locally Differentially Private Hypothesis Testing",
   arXiv:2501.10152 (v1), https://arxiv.org/abs/2501.10152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10152.ProblemFormulation

import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Depolarized Pure-State Mechanisms and Exact QLDP Characterization

Depolarized pure-state quantum privacy mechanisms `Q_x = (μ / d) I_d + (1 - μ) |ψ_x⟩⟨ψ_x|`,
classical-quantum channel validity range `μ ∈ [0, d / (d - 1)]`, pure-state overlap extrema,
depolarizing-parameter thresholds, and necessary and sufficient `ε`-QLDP characterization,
corresponding to Section V (up to Subsection V.A) and Section VIII.1 of Nam, Park, Lee, and Bae
(`arXiv:2501.10152v4`).

## Main declarations

- `Papers.arxiv_2501_10152.depolarizedPureState`,
  `Papers.arxiv_2501_10152.isDensityMatrix_depolarizedPureState`,
  `Papers.arxiv_2501_10152.isDensityMatrix_depolarizedPureState_iff`,
  `Papers.arxiv_2501_10152.depolarizedPureMech`,
  `Papers.arxiv_2501_10152.isCQChannel_depolarizedPureMech`,
  `Papers.arxiv_2501_10152.isCQChannel_depolarizedPureMech_iff`:
  depolarized pure-state mechanism `Q_x = (μ / d) I_d + (1 - μ) |ψ_x⟩⟨ψ_x|` and its
  classical-quantum channel validity range `μ ∈ [0, d / (d - 1)]`.
- `Papers.arxiv_2501_10152.pureOverlap`, `Papers.arxiv_2501_10152.minPureOverlap`,
  `Papers.arxiv_2501_10152.maxPureOverlap`, `Papers.arxiv_2501_10152.qldpRootMinus`,
  `Papers.arxiv_2501_10152.qldpRootPlus`, `Papers.arxiv_2501_10152.minDepolarizingParam`,
  `Papers.arxiv_2501_10152.maxDepolarizingParam`,
  `Papers.arxiv_2501_10152.isQLDP_depolarizedPureMech_iff`:
  pure-state overlap extrema, depolarizing-parameter thresholds, and necessary and sufficient
  `ε`-QLDP characterization.

## Source correspondence

- `draft.tex`, Section `\label{sec:Q_mech}` (Footnote 1 and
  Subsection `Depolarizing parameter to satisfy \epsilon-QLDP`) and
  Section `\label{sec:pfs}`, Subsection `\label{sec:Q_achiev_QLDP_pf}` (`arXiv:2501.10152v4`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2501_10152

private lemma ofReal_smul_mat {d : ℕ} (r : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (r : ℂ) • A = r • A := by
  ext i j; simp [Complex.real_smul]

/-! ### Section 1: Depolarized Pure-State Mechanism -/

section DepolarizedPureMech

/-- Depolarized pure quantum state `(μ / d) I_d + (1 - μ) |ψ⟩⟨ψ|`. -/
def depolarizedPureState {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) (μ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((μ / d : ℝ) : ℂ) • 1 + ((1 - μ : ℝ) : ℂ) • rankOneMat ψ

/-- Definitional unfolding of `depolarizedPureState`. -/
theorem depolarizedPureState_def {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) (μ : ℝ) :
    depolarizedPureState ψ μ =
      ((μ / d : ℝ) : ℂ) • 1 + ((1 - μ : ℝ) : ℂ) • rankOneMat ψ := rfl

/-- Spectral two-projector decomposition of `depolarizedPureState ψ μ` in terms of `|ψ⟩⟨ψ|` and
`I_d - |ψ⟩⟨ψ|`. -/
theorem depolarizedPureState_eq_smul_proj_add_smul_one_sub {d : ℕ}
    (ψ : EuclideanSpace ℂ (Fin d)) (μ : ℝ) :
    depolarizedPureState ψ μ =
      ((1 - μ + μ / d : ℝ) : ℂ) • rankOneMat ψ +
        ((μ / d : ℝ) : ℂ) • (1 - rankOneMat ψ) := by
  rw [depolarizedPureState_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_sub]
  ring

/-- `depolarizedPureState ψ μ` is Hermitian for every `ψ` and real `μ`. -/
theorem depolarizedPureState_isHermitian {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) (μ : ℝ) :
    (depolarizedPureState ψ μ).IsHermitian := by
  rw [depolarizedPureState_def, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    (rankOneMat_isHermitian ψ).eq]
  simp [RCLike.star_def]

/-- For `d ≥ 1` and a unit vector `ψ`, `depolarizedPureState ψ μ` has trace `1`. -/
theorem trace_depolarizedPureState {d : ℕ} (hd : 1 ≤ d) {ψ : EuclideanSpace ℂ (Fin d)}
    (hψ : ‖ψ‖ = 1) (μ : ℝ) : (depolarizedPureState ψ μ).trace = 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [depolarizedPureState_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, trace_rankOneMat_of_norm_eq_one hψ, smul_eq_mul,
    smul_eq_mul, mul_one, Complex.ofReal_div, Complex.ofReal_natCast, div_mul_cancel₀ _ hd_ne,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- For `d ≥ 2`, `‖ψ‖ = 1`, and `0 ≤ μ ≤ d / (d - 1)`, `depolarizedPureState ψ μ` is a density
matrix. -/
theorem isDensityMatrix_depolarizedPureState {d : ℕ} (hd : 2 ≤ d)
    {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ (d : ℝ) / (d - 1)) : (depolarizedPureState ψ μ).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, trace_depolarizedPureState (by omega) hψ μ⟩
  rw [depolarizedPureState_eq_smul_proj_add_smul_one_sub, ofReal_smul_mat, ofReal_smul_mat]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ 1 - μ + μ / d := by
    have hdiv : μ * ((d : ℝ) - 1) / d ≤ 1 :=
      (div_le_one hd_pos).mpr ((le_div_iff₀ (by linarith)).mp hμ1)
    have heq : 1 - μ + μ / d = 1 - μ * ((d : ℝ) - 1) / d := by field_simp [hd_pos.ne']; ring
    linarith
  exact ((rankOneMat_posSemidef ψ).smul ha).add
    ((one_sub_rankOneMat_posSemidef hψ).smul (div_nonneg hμ0 hd_pos.le))

private lemma exists_unit_orthogonal {d : ℕ} (hd : 2 ≤ d)
    (ψ : EuclideanSpace ℂ (Fin d)) (hψ : ‖ψ‖ = 1) :
    ∃ φ : EuclideanSpace ℂ (Fin d), ‖φ‖ = 1 ∧ ⟪ψ, φ⟫_ℂ = 0 := by
  let e₀ : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left, Fin.ext_iff]
  let v₀ := e₀ - ⟪ψ, e₀⟫_ℂ • ψ
  let v₁ := e₁ - ⟪ψ, e₁⟫_ℂ • ψ
  have hv₀ : ⟪ψ, v₀⟫_ℂ = 0 := by
    simp [v₀, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  have hv₁ : ⟪ψ, v₁⟫_ℂ = 0 := by
    simp [v₁, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  have hnb : v₀ ≠ 0 ∨ v₁ ≠ 0 := by
    by_contra hboth; push Not at hboth
    have he₀_eq := sub_eq_zero.mp hboth.1; have he₁_eq := sub_eq_zero.mp hboth.2
    have h0 : ‖⟪ψ, e₀⟫_ℂ‖ = 1 := by
      simpa [e₀, norm_smul, hψ] using (congrArg norm he₀_eq).symm
    have h1 : ‖⟪ψ, e₁⟫_ℂ‖ = 1 := by
      simpa [e₁, norm_smul, hψ] using (congrArg norm he₁_eq).symm
    have hin : ⟪e₀, e₁⟫_ℂ = star ⟪ψ, e₀⟫_ℂ * ⟪ψ, e₁⟫_ℂ := by
      conv_lhs => rw [he₀_eq, he₁_eq]
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]; simp [RCLike.star_def]
    rw [he₀₁] at hin
    rcases mul_eq_zero.mp hin.symm with h | h
    · have : ⟪ψ, e₀⟫_ℂ = 0 := star_eq_zero.mp h; simp [this] at h0
    · simp [h] at h1
  rcases hnb with h | h
  · have hn := norm_pos_iff.mpr h
    exact ⟨((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀,
      by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_cancel₀ hn.ne'],
      by rw [inner_smul_right, hv₀, mul_zero]⟩
  · have hn := norm_pos_iff.mpr h
    exact ⟨((‖v₁‖⁻¹ : ℝ) : ℂ) • v₁,
      by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_cancel₀ hn.ne'],
      by rw [inner_smul_right, hv₁, mul_zero]⟩

private lemma re_dotProduct_depolarizedPureState {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d))
    (μ : ℝ) (u : Fin d → ℂ) :
    RCLike.re (star u ⬝ᵥ (depolarizedPureState ψ μ *ᵥ u)) =
      (μ / d) * ‖(WithLp.equiv 2 (Fin d → ℂ)).symm u‖ ^ 2 +
        (1 - μ) * ‖⟪ψ, (WithLp.equiv 2 (Fin d → ℂ)).symm u⟫_ℂ‖ ^ 2 := by
  let w : EuclideanSpace ℂ (Fin d) := (WithLp.equiv 2 (Fin d → ℂ)).symm u
  have hw : ∀ k, w.ofLp k = u k := fun _ ↦ rfl
  have h1 : star u ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ u) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.star_apply, Complex.ofReal_pow, mul_comm, RCLike.star_def,
      RCLike.mul_conj]; rfl
  have h2 : star u ⬝ᵥ (rankOneMat ψ *ᵥ u) = ((‖⟪ψ, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [norm_inner_symm]
    have hsum : star u ⬝ᵥ (rankOneMat ψ *ᵥ u) = ⟪w, ψ⟫_ℂ * star ⟪w, ψ⟫_ℂ := by
      simp only [dotProduct, Matrix.mulVec, rankOneMat_apply, Pi.star_apply,
        EuclideanSpace.inner_eq_star_dotProduct, hw, Finset.mul_sum, Finset.sum_mul,
        RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
  rw [depolarizedPureState_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, h1, h2,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  exact RCLike.ofReal_re _

/-- For `d ≥ 2` and a unit vector `ψ`, `depolarizedPureState ψ μ` is a density matrix if and only
if `0 ≤ μ ≤ d / (d - 1)`. -/
theorem isDensityMatrix_depolarizedPureState_iff {d : ℕ} (hd : 2 ≤ d)
    {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) (μ : ℝ) :
    (depolarizedPureState ψ μ).IsDensityMatrix ↔ 0 ≤ μ ∧ μ ≤ (d : ℝ) / (d - 1) := by
  refine ⟨fun hρ ↦ ?_, fun ⟨hμ0, hμ1⟩ ↦ isDensityMatrix_depolarizedPureState hd hψ hμ0 hμ1⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hψ_re : 0 ≤ RCLike.re (star ψ.ofLp ⬝ᵥ (depolarizedPureState ψ μ *ᵥ ψ.ofLp)) :=
    (Complex.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg ψ.ofLp)).1
  rw [re_dotProduct_depolarizedPureState,
    show (WithLp.equiv 2 (Fin d → ℂ)).symm ψ.ofLp = ψ from rfl,
    inner_self_eq_norm_sq_to_K, hψ] at hψ_re
  norm_num at hψ_re
  have hμ1 : μ ≤ (d : ℝ) / (d - 1) := by
    rw [le_div_iff₀ (by linarith)]
    have hmul := mul_nonneg hψ_re hd_pos.le
    have heq : (μ / d + (1 - μ)) * d = d - μ * ((d : ℝ) - 1) := by
      field_simp [hd_pos.ne']; ring
    linarith
  obtain ⟨φ, hφ, horth⟩ := exists_unit_orthogonal hd ψ hψ
  have hφ_re : 0 ≤ RCLike.re (star φ.ofLp ⬝ᵥ (depolarizedPureState ψ μ *ᵥ φ.ofLp)) :=
    (Complex.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg φ.ofLp)).1
  rw [re_dotProduct_depolarizedPureState,
    show (WithLp.equiv 2 (Fin d → ℂ)).symm φ.ofLp = φ from rfl, hφ, horth] at hφ_re
  norm_num at hφ_re
  have hμ0 : 0 ≤ μ := by
    have hmul := mul_nonneg hφ_re hd_pos.le
    rwa [div_mul_cancel₀ _ hd_pos.ne'] at hmul
  exact ⟨hμ0, hμ1⟩

/-- Depolarized pure-state mechanism `x ↦ (μ / d) I_d + (1 - μ) |ψ_x⟩⟨ψ_x|`. -/
def depolarizedPureMech {v d : ℕ} (ψ : Fin v → EuclideanSpace ℂ (Fin d)) (μ : ℝ) :
    Fin v → Matrix (Fin d) (Fin d) ℂ :=
  fun x ↦ depolarizedPureState (ψ x) μ

/-- Definitional unfolding of `depolarizedPureMech`. -/
theorem depolarizedPureMech_def {v d : ℕ} (ψ : Fin v → EuclideanSpace ℂ (Fin d)) (μ : ℝ) :
    depolarizedPureMech ψ μ = fun x ↦ depolarizedPureState (ψ x) μ := rfl

/-- Pointwise evaluation of `depolarizedPureMech`. -/
@[simp, grind =]
theorem depolarizedPureMech_apply {v d : ℕ} (ψ : Fin v → EuclideanSpace ℂ (Fin d)) (μ : ℝ)
    (x : Fin v) : depolarizedPureMech ψ μ x = depolarizedPureState (ψ x) μ := rfl

/-- For `d ≥ 2`, unit vectors `ψ`, and `μ ∈ [0, d / (d - 1)]`, `depolarizedPureMech ψ μ` is a
classical-quantum channel. -/
theorem isCQChannel_depolarizedPureMech {v d : ℕ} (hd : 2 ≤ d)
    {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (hψ : ∀ x, ‖ψ x‖ = 1) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ (d : ℝ) / (d - 1)) : IsCQChannel (depolarizedPureMech ψ μ) :=
  fun x ↦ isDensityMatrix_depolarizedPureState hd (hψ x) hμ0 hμ1

/-- For `v ≥ 1`, `d ≥ 2`, and unit vectors `ψ`, `depolarizedPureMech ψ μ` is a classical-quantum
channel if and only if `0 ≤ μ ≤ d / (d - 1)`. -/
theorem isCQChannel_depolarizedPureMech_iff {v d : ℕ} (hv : 1 ≤ v) (hd : 2 ≤ d)
    {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (hψ : ∀ x, ‖ψ x‖ = 1) (μ : ℝ) :
    IsCQChannel (depolarizedPureMech ψ μ) ↔ 0 ≤ μ ∧ μ ≤ (d : ℝ) / (d - 1) :=
  ⟨fun h ↦ (isDensityMatrix_depolarizedPureState_iff hd (hψ ⟨0, hv⟩) μ).mp (h ⟨0, hv⟩),
    fun ⟨hμ0, hμ1⟩ ↦ isCQChannel_depolarizedPureMech hd hψ hμ0 hμ1⟩

end DepolarizedPureMech

/-! ### Section 2: Pure-State Overlaps, Thresholds, and QLDP Characterization -/

section DepolarizedQLDP

/-- Squared inner-product overlap `|⟨ψ, φ⟩|^2` between two state vectors. -/
def pureOverlap {d : ℕ} (ψ φ : EuclideanSpace ℂ (Fin d)) : ℝ := ‖⟪ψ, φ⟫_ℂ‖ ^ 2

/-- Definitional unfolding of `pureOverlap`. -/
theorem pureOverlap_def {d : ℕ} (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureOverlap ψ φ = ‖⟪ψ, φ⟫_ℂ‖ ^ 2 := rfl

/-- `pureOverlap ψ φ` is nonnegative. -/
theorem pureOverlap_nonneg {d : ℕ} (ψ φ : EuclideanSpace ℂ (Fin d)) : 0 ≤ pureOverlap ψ φ :=
  sq_nonneg _

/-- `pureOverlap` is symmetric in its two vector arguments. -/
theorem pureOverlap_comm {d : ℕ} (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureOverlap ψ φ = pureOverlap φ ψ := by
  rw [pureOverlap_def, pureOverlap_def, norm_inner_symm]

/-- For unit vectors `ψ` and `φ`, `pureOverlap ψ φ ≤ 1`. -/
theorem pureOverlap_le_one {d : ℕ} {ψ φ : EuclideanSpace ℂ (Fin d)}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) : pureOverlap ψ φ ≤ 1 := by
  rw [pureOverlap_def]
  have hcs : ‖⟪ψ, φ⟫_ℂ‖ ≤ 1 := by simpa [hψ, hφ] using norm_inner_le_norm ψ φ
  nlinarith [norm_nonneg ⟪ψ, φ⟫_ℂ]

/-- For a unit vector `ψ`, `pureOverlap ψ ψ = 1`. -/
theorem pureOverlap_self {d : ℕ} {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    pureOverlap ψ ψ = 1 := by
  rw [pureOverlap_def, inner_self_eq_norm_sq_to_K, hψ]; norm_num

/-- Minimum off-diagonal pure-state overlap `c_* = min_{x ≠ x'} |⟨ψ_x, ψ_{x'}⟩|^2`. -/
def minPureOverlap {v d : ℕ} (ψ : Fin v → EuclideanSpace ℂ (Fin d)) : ℝ :=
  sInf ((fun p : Fin v × Fin v ↦ pureOverlap (ψ p.1) (ψ p.2)) ''
    {p : Fin v × Fin v | p.1 ≠ p.2})

/-- Definitional unfolding of `minPureOverlap`. -/
theorem minPureOverlap_def {v d : ℕ} (ψ : Fin v → EuclideanSpace ℂ (Fin d)) :
    minPureOverlap ψ = sInf ((fun p : Fin v × Fin v ↦ pureOverlap (ψ p.1) (ψ p.2)) ''
      {p : Fin v × Fin v | p.1 ≠ p.2}) := rfl

/-- Maximum off-diagonal pure-state overlap `c^* = max_{x ≠ x'} |⟨ψ_x, ψ_{x'}⟩|^2`. -/
def maxPureOverlap {v d : ℕ} (ψ : Fin v → EuclideanSpace ℂ (Fin d)) : ℝ :=
  sSup ((fun p : Fin v × Fin v ↦ pureOverlap (ψ p.1) (ψ p.2)) ''
    {p : Fin v × Fin v | p.1 ≠ p.2})

/-- Definitional unfolding of `maxPureOverlap`. -/
theorem maxPureOverlap_def {v d : ℕ} (ψ : Fin v → EuclideanSpace ℂ (Fin d)) :
    maxPureOverlap ψ = sSup ((fun p : Fin v × Fin v ↦ pureOverlap (ψ p.1) (ψ p.2)) ''
      {p : Fin v × Fin v | p.1 ≠ p.2}) := rfl

private lemma offDiag_pair_nonempty {v : ℕ} (hv : 2 ≤ v) :
    {p : Fin v × Fin v | p.1 ≠ p.2}.Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩

private lemma overlapImage_nonempty {v d : ℕ} (hv : 2 ≤ v)
    (ψ : Fin v → EuclideanSpace ℂ (Fin d)) :
    ((fun p : Fin v × Fin v ↦ pureOverlap (ψ p.1) (ψ p.2)) ''
      {p : Fin v × Fin v | p.1 ≠ p.2}).Nonempty := by
  obtain ⟨p, hp⟩ := offDiag_pair_nonempty hv; exact ⟨_, p, hp, rfl⟩

private lemma overlapImage_bddBelow {v d : ℕ} (ψ : Fin v → EuclideanSpace ℂ (Fin d)) :
    BddBelow ((fun p : Fin v × Fin v ↦ pureOverlap (ψ p.1) (ψ p.2)) ''
      {p : Fin v × Fin v | p.1 ≠ p.2}) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩; exact pureOverlap_nonneg _ _⟩

private lemma overlapImage_bddAbove {v d : ℕ} {ψ : Fin v → EuclideanSpace ℂ (Fin d)}
    (hψ : ∀ x, ‖ψ x‖ = 1) :
    BddAbove ((fun p : Fin v × Fin v ↦ pureOverlap (ψ p.1) (ψ p.2)) ''
      {p : Fin v × Fin v | p.1 ≠ p.2}) :=
  ⟨1, by rintro _ ⟨p, _, rfl⟩; exact pureOverlap_le_one (hψ p.1) (hψ p.2)⟩

/-- For `v ≥ 2`, `0 ≤ minPureOverlap ψ`. -/
theorem minPureOverlap_nonneg {v d : ℕ} (hv : 2 ≤ v)
    (ψ : Fin v → EuclideanSpace ℂ (Fin d)) : 0 ≤ minPureOverlap ψ :=
  le_csInf (overlapImage_nonempty hv ψ) (by rintro _ ⟨p, _, rfl⟩; exact pureOverlap_nonneg _ _)

/-- For `x ≠ x'`, `minPureOverlap ψ ≤ pureOverlap (ψ x) (ψ x')`. -/
theorem minPureOverlap_le_pureOverlap {v d : ℕ}
    (ψ : Fin v → EuclideanSpace ℂ (Fin d)) {x x' : Fin v} (hne : x ≠ x') :
    minPureOverlap ψ ≤ pureOverlap (ψ x) (ψ x') :=
  csInf_le (overlapImage_bddBelow ψ) ⟨(x, x'), hne, rfl⟩

/-- For `x ≠ x'` and unit vectors `ψ`, `pureOverlap (ψ x) (ψ x') ≤ maxPureOverlap ψ`. -/
theorem pureOverlap_le_maxPureOverlap {v d : ℕ}
    {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (hψ : ∀ x, ‖ψ x‖ = 1) {x x' : Fin v} (hne : x ≠ x') :
    pureOverlap (ψ x) (ψ x') ≤ maxPureOverlap ψ :=
  le_csSup (overlapImage_bddAbove hψ) ⟨(x, x'), hne, rfl⟩

/-- For `v ≥ 2` and unit vectors `ψ`, `minPureOverlap ψ ≤ maxPureOverlap ψ`. -/
theorem minPureOverlap_le_maxPureOverlap {v d : ℕ} (hv : 2 ≤ v)
    {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (hψ : ∀ x, ‖ψ x‖ = 1) :
    minPureOverlap ψ ≤ maxPureOverlap ψ := by
  obtain ⟨⟨x, x'⟩, hne⟩ := offDiag_pair_nonempty hv
  exact (minPureOverlap_le_pureOverlap ψ hne).trans (pureOverlap_le_maxPureOverlap hψ hne)

/-- For `v ≥ 2` and unit vectors `ψ`, `maxPureOverlap ψ ≤ 1`. -/
theorem maxPureOverlap_le_one {v d : ℕ} (hv : 2 ≤ v)
    {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (hψ : ∀ x, ‖ψ x‖ = 1) :
    maxPureOverlap ψ ≤ 1 :=
  csSup_le (overlapImage_nonempty hv ψ)
    (by rintro _ ⟨p, _, rfl⟩; exact pureOverlap_le_one (hψ p.1) (hψ p.2))

/-- For `v ≥ 2` and unit vectors `ψ`, `minPureOverlap ψ ≤ 1`. -/
theorem minPureOverlap_le_one {v d : ℕ} (hv : 2 ≤ v)
    {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (hψ : ∀ x, ‖ψ x‖ = 1) :
    minPureOverlap ψ ≤ 1 :=
  (minPureOverlap_le_maxPureOverlap hv hψ).trans (maxPureOverlap_le_one hv hψ)

/-- For `v ≥ 2`, there exists a distinct pair `(x, x')` attaining `minPureOverlap ψ`. -/
theorem exists_pair_pureOverlap_eq_minPureOverlap {v d : ℕ} (hv : 2 ≤ v)
    (ψ : Fin v → EuclideanSpace ℂ (Fin d)) :
    ∃ x x' : Fin v, x ≠ x' ∧ pureOverlap (ψ x) (ψ x') = minPureOverlap ψ := by
  classical
  let s : Finset (Fin v × Fin v) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hs_ne : s.Nonempty := by
    obtain ⟨p, hp⟩ := offDiag_pair_nonempty hv
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  obtain ⟨⟨x, x'⟩, hmem, hmin⟩ :=
    Finset.exists_min_image s (fun p ↦ pureOverlap (ψ p.1) (ψ p.2)) hs_ne
  have hne : x ≠ x' := (Finset.mem_filter.mp hmem).2
  refine ⟨x, x', hne, le_antisymm ?_ (minPureOverlap_le_pureOverlap ψ hne)⟩
  exact le_csInf (overlapImage_nonempty hv ψ) fun _ ⟨p, hp, h⟩ ↦
    h ▸ hmin p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)

/-- For `v ≥ 2`, there exists a distinct pair `(x, x')` attaining `maxPureOverlap ψ`. -/
theorem exists_pair_pureOverlap_eq_maxPureOverlap {v d : ℕ} (hv : 2 ≤ v)
    (ψ : Fin v → EuclideanSpace ℂ (Fin d)) :
    ∃ x x' : Fin v, x ≠ x' ∧ pureOverlap (ψ x) (ψ x') = maxPureOverlap ψ := by
  classical
  let s : Finset (Fin v × Fin v) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hs_ne : s.Nonempty := by
    obtain ⟨p, hp⟩ := offDiag_pair_nonempty hv
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  obtain ⟨⟨x, x'⟩, hmem, hmax⟩ :=
    Finset.exists_max_image s (fun p ↦ pureOverlap (ψ p.1) (ψ p.2)) hs_ne
  have hne : x ≠ x' := (Finset.mem_filter.mp hmem).2
  have hbdd : BddAbove ((fun p : Fin v × Fin v ↦ pureOverlap (ψ p.1) (ψ p.2)) ''
      {p : Fin v × Fin v | p.1 ≠ p.2}) :=
    ⟨pureOverlap (ψ x) (ψ x'), by
      rintro _ ⟨p, hp, rfl⟩; exact hmax p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)⟩
  refine ⟨x, x', hne, le_antisymm (le_csSup hbdd ⟨(x, x'), hne, rfl⟩) ?_⟩
  rw [maxPureOverlap_def]
  exact csSup_le (overlapImage_nonempty hv ψ) fun _ ⟨p, hp, h⟩ ↦ by
    rw [← h]; exact hmax p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)

/-- Smaller eigenvalue root `g^- = (1 - √(1 + (1 - c) / sinh^2(ε / 2))) / 2`. -/
def qldpRootMinus (c ε : ℝ) : ℝ :=
  (1 - Real.sqrt (1 + (1 - c) / Real.sinh (ε / 2) ^ 2)) / 2

/-- Definitional unfolding of `qldpRootMinus`. -/
theorem qldpRootMinus_def (c ε : ℝ) :
    qldpRootMinus c ε = (1 - Real.sqrt (1 + (1 - c) / Real.sinh (ε / 2) ^ 2)) / 2 := rfl

/-- Larger eigenvalue root `g^+ = (1 + √(1 + (1 - c) / sinh^2(ε / 2))) / 2`. -/
def qldpRootPlus (c ε : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + (1 - c) / Real.sinh (ε / 2) ^ 2)) / 2

/-- Definitional unfolding of `qldpRootPlus`. -/
theorem qldpRootPlus_def (c ε : ℝ) :
    qldpRootPlus c ε = (1 + Real.sqrt (1 + (1 - c) / Real.sinh (ε / 2) ^ 2)) / 2 := rfl

/-- Minimum depolarizing parameter `μ_- = d g^- / (d g^- - 1)` for `ε`-QLDP. -/
def minDepolarizingParam (d : ℕ) (c ε : ℝ) : ℝ :=
  d * qldpRootMinus c ε / (d * qldpRootMinus c ε - 1)

/-- Definitional unfolding of `minDepolarizingParam`. -/
theorem minDepolarizingParam_def (d : ℕ) (c ε : ℝ) :
    minDepolarizingParam d c ε = d * qldpRootMinus c ε / (d * qldpRootMinus c ε - 1) := rfl

/-- Maximum depolarizing parameter `μ_+ = d g^+ / (d g^+ - 1)` for `ε`-QLDP. -/
def maxDepolarizingParam (d : ℕ) (c ε : ℝ) : ℝ :=
  d * qldpRootPlus c ε / (d * qldpRootPlus c ε - 1)

/-- Definitional unfolding of `maxDepolarizingParam`. -/
theorem maxDepolarizingParam_def (d : ℕ) (c ε : ℝ) :
    maxDepolarizingParam d c ε = d * qldpRootPlus c ε / (d * qldpRootPlus c ε - 1) := rfl

private lemma sinh_half_pos {ε : ℝ} (hε : 0 < ε) : 0 < Real.sinh (ε / 2) := by
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (by linarith : -(ε / 2) < ε / 2)]

private lemma qldpRoot_sum (c ε : ℝ) : qldpRootMinus c ε + qldpRootPlus c ε = 1 := by
  rw [qldpRootMinus_def, qldpRootPlus_def]; ring

private lemma qldpRoot_mul {c ε : ℝ} (hc : c ≤ 1) (hε : 0 < ε) :
    qldpRootMinus c ε * qldpRootPlus c ε = Real.exp ε * (c - 1) / (Real.exp ε - 1) ^ 2 := by
  have hs_ne : Real.sinh (ε / 2) ≠ 0 := (sinh_half_pos hε).ne'
  have hrad_nn : 0 ≤ 1 + (1 - c) / Real.sinh (ε / 2) ^ 2 :=
    add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hc) (sq_nonneg _))
  rw [qldpRootMinus_def, qldpRootPlus_def]
  have hdiff : (1 - Real.sqrt (1 + (1 - c) / Real.sinh (ε / 2) ^ 2)) / 2 *
      ((1 + Real.sqrt (1 + (1 - c) / Real.sinh (ε / 2) ^ 2)) / 2) =
      (1 - Real.sqrt (1 + (1 - c) / Real.sinh (ε / 2) ^ 2) ^ 2) / 4 := by ring
  rw [hdiff, Real.sq_sqrt hrad_nn]
  have h1 : (1 - (1 + (1 - c) / Real.sinh (ε / 2) ^ 2)) / 4 =
      (c - 1) / (4 * Real.sinh (ε / 2) ^ 2) := by field_simp [hs_ne]; ring
  have hsinh : 4 * Real.sinh (ε / 2) ^ 2 = (Real.exp ε - 1) ^ 2 / Real.exp ε := by
    have hhalf : Real.exp (ε / 2) * Real.exp (ε / 2) = Real.exp ε := by
      rw [← Real.exp_add, add_halves]
    have hneg : Real.exp (-(ε / 2)) * Real.exp (-(ε / 2)) = (Real.exp ε)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    have hprod : Real.exp (ε / 2) * Real.exp (-(ε / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.sinh_eq]
    have hsq : 4 * ((Real.exp (ε / 2) - Real.exp (-(ε / 2))) / 2) ^ 2 =
        Real.exp (ε / 2) * Real.exp (ε / 2) - 2 * (Real.exp (ε / 2) * Real.exp (-(ε / 2))) +
          Real.exp (-(ε / 2)) * Real.exp (-(ε / 2)) := by ring
    rw [hsq, hhalf, hprod, hneg]; field_simp [(Real.exp_pos ε).ne']; ring
  rw [h1, hsinh]
  field_simp [(Real.exp_pos ε).ne', (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hε).ne')]

private lemma qldpRootMinus_nonpos {c ε : ℝ} (hc : c ≤ 1) : qldpRootMinus c ε ≤ 0 := by
  rw [qldpRootMinus_def]
  have hdiv : 0 ≤ (1 - c) / Real.sinh (ε / 2) ^ 2 := div_nonneg (sub_nonneg.mpr hc) (sq_nonneg _)
  have h1 : 1 ≤ Real.sqrt (1 + (1 - c) / Real.sinh (ε / 2) ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (1 - c) / Real.sinh (ε / 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  linarith

private lemma qldpRootMinus_neg {c ε : ℝ} (hc : c < 1) (hε : 0 < ε) : qldpRootMinus c ε < 0 := by
  rw [qldpRootMinus_def]
  have hpos : 0 < (1 - c) / Real.sinh (ε / 2) ^ 2 :=
    div_pos (sub_pos.mpr hc) (sq_pos_of_ne_zero (sinh_half_pos hε).ne')
  have h1 : 1 < Real.sqrt (1 + (1 - c) / Real.sinh (ε / 2) ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + (1 - c) / Real.sinh (ε / 2) ^ 2) :=
        Real.sqrt_lt_sqrt zero_le_one (by linarith)
  linarith

private lemma qldpRootMinus_mono {c₁ c₂ : ℝ} (hc12 : c₁ ≤ c₂) (ε : ℝ) :
    qldpRootMinus c₁ ε ≤ qldpRootMinus c₂ ε := by
  rw [qldpRootMinus_def, qldpRootMinus_def]
  have hdiv : (1 - c₂) / Real.sinh (ε / 2) ^ 2 ≤ (1 - c₁) / Real.sinh (ε / 2) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith [Real.sqrt_le_sqrt (by linarith :
    1 + (1 - c₂) / Real.sinh (ε / 2) ^ 2 ≤ 1 + (1 - c₁) / Real.sinh (ε / 2) ^ 2)]

private lemma minParam_eq_pos (d : ℕ) (c ε : ℝ) :
    let u := -qldpRootMinus c ε
    minDepolarizingParam d c ε = d * u / (d * u + 1) := by
  intro u; rw [minDepolarizingParam_def]
  have hu : qldpRootMinus c ε = -u := by dsimp only [u]; ring
  rw [hu]; have h1 : (d : ℝ) * -u - 1 = -(d * u + 1) := by ring
  rw [h1, mul_neg, div_neg, neg_div, neg_neg]

private lemma maxParam_eq_pos (d : ℕ) (c ε : ℝ) :
    let u := -qldpRootMinus c ε
    maxDepolarizingParam d c ε = d * (u + 1) / (d * u + d - 1) := by
  intro u; rw [maxDepolarizingParam_def]
  have hp : qldpRootPlus c ε = u + 1 := by
    linarith [qldpRoot_sum c ε, show qldpRootMinus c ε = -u by dsimp only [u]; ring]
  rw [hp]; ring

/-- For `c ≤ 1`, `0 ≤ minDepolarizingParam d c ε`. -/
theorem minDepolarizingParam_nonneg (d : ℕ) {c : ℝ} (hc : c ≤ 1) (ε : ℝ) :
    0 ≤ minDepolarizingParam d c ε := by
  rw [minParam_eq_pos]; have hu : 0 ≤ -qldpRootMinus c ε := neg_nonneg.mpr (qldpRootMinus_nonpos hc)
  positivity

/-- For `d ≥ 1`, `c < 1`, and `ε > 0`, `0 < minDepolarizingParam d c ε`. -/
theorem minDepolarizingParam_pos {d : ℕ} (hd : 1 ≤ d) {c ε : ℝ} (hc : c < 1) (hε : 0 < ε) :
    0 < minDepolarizingParam d c ε := by
  rw [minParam_eq_pos]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hu : 0 < -qldpRootMinus c ε := neg_pos.mpr (qldpRootMinus_neg hc hε)
  positivity

/-- For `c ≤ 1`, `minDepolarizingParam d c ε < 1`. -/
theorem minDepolarizingParam_lt_one (d : ℕ) {c : ℝ} (hc : c ≤ 1) (ε : ℝ) :
    minDepolarizingParam d c ε < 1 := by
  rw [minParam_eq_pos]; have hu : 0 ≤ -qldpRootMinus c ε := neg_nonneg.mpr (qldpRootMinus_nonpos hc)
  rw [div_lt_one (by positivity)]; linarith

/-- For `d ≥ 2` and `c ≤ 1`, `1 < maxDepolarizingParam d c ε`. -/
theorem one_lt_maxDepolarizingParam {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : c ≤ 1) (ε : ℝ) :
    1 < maxDepolarizingParam d c ε := by
  rw [maxParam_eq_pos]; have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hu : 0 ≤ -qldpRootMinus c ε := neg_nonneg.mpr (qldpRootMinus_nonpos hc)
  rw [one_lt_div (by nlinarith)]; nlinarith

/-- For `d ≥ 2` and `c ≤ 1`, `maxDepolarizingParam d c ε ≤ d / (d - 1)`. -/
theorem maxDepolarizingParam_le_div {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : c ≤ 1) (ε : ℝ) :
    maxDepolarizingParam d c ε ≤ (d : ℝ) / (d - 1) := by
  rw [maxParam_eq_pos]; have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hu : 0 ≤ -qldpRootMinus c ε := neg_nonneg.mpr (qldpRootMinus_nonpos hc)
  rw [div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith

/-- For `d ≥ 2`, `c < 1`, and `ε > 0`, `maxDepolarizingParam d c ε < d / (d - 1)`. -/
theorem maxDepolarizingParam_lt_div {d : ℕ} (hd : 2 ≤ d) {c ε : ℝ} (hc : c < 1) (hε : 0 < ε) :
    maxDepolarizingParam d c ε < (d : ℝ) / (d - 1) := by
  rw [maxParam_eq_pos]; have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hu : 0 < -qldpRootMinus c ε := neg_pos.mpr (qldpRootMinus_neg hc hε)
  rw [div_lt_div_iff₀ (by nlinarith) (by linarith)]; nlinarith

/-- For `d ≥ 2` and `c ≤ 1`, `minDepolarizingParam d c ε < maxDepolarizingParam d c ε`. -/
theorem minDepolarizingParam_lt_maxDepolarizingParam {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : c ≤ 1)
    (ε : ℝ) : minDepolarizingParam d c ε < maxDepolarizingParam d c ε :=
  (minDepolarizingParam_lt_one d hc ε).trans (one_lt_maxDepolarizingParam hd hc ε)

/-- `minDepolarizingParam d c ε` is antitone in `c ≤ 1`. -/
theorem minDepolarizingParam_anti (d : ℕ) {c₁ c₂ : ℝ} (hc12 : c₁ ≤ c₂) (hc2 : c₂ ≤ 1)
    (ε : ℝ) : minDepolarizingParam d c₂ ε ≤ minDepolarizingParam d c₁ ε := by
  rw [minParam_eq_pos, minParam_eq_pos]
  have hu2 : 0 ≤ -qldpRootMinus c₂ ε := neg_nonneg.mpr (qldpRootMinus_nonpos hc2)
  have hu12 : -qldpRootMinus c₂ ε ≤ -qldpRootMinus c₁ ε := neg_le_neg (qldpRootMinus_mono hc12 ε)
  have hu1 : 0 ≤ -qldpRootMinus c₁ ε := hu2.trans hu12
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- `maxDepolarizingParam d c ε` is monotone in `c ≤ 1`. -/
theorem maxDepolarizingParam_mono {d : ℕ} (hd : 2 ≤ d) {c₁ c₂ : ℝ} (hc12 : c₁ ≤ c₂)
    (hc2 : c₂ ≤ 1) (ε : ℝ) : maxDepolarizingParam d c₁ ε ≤ maxDepolarizingParam d c₂ ε := by
  rw [maxParam_eq_pos, maxParam_eq_pos]; have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hu2 : 0 ≤ -qldpRootMinus c₂ ε := neg_nonneg.mpr (qldpRootMinus_nonpos hc2)
  have hu12 : -qldpRootMinus c₂ ε ≤ -qldpRootMinus c₁ ε := neg_le_neg (qldpRootMinus_mono hc12 ε)
  have hu1 : 0 ≤ -qldpRootMinus c₁ ε := hu2.trans hu12
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith

private lemma quadForm2_nonneg_iff (A B C : ℝ) :
    (∀ x y : ℝ, 0 ≤ A * x ^ 2 + 2 * B * x * y + C * y ^ 2) ↔
      0 ≤ A + C ∧ 0 ≤ A * C - B ^ 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨htr, hdet⟩ x y ↦ ?_⟩
  · have hA : 0 ≤ A := by simpa using h 1 0
    have hC : 0 ≤ C := by simpa using h 0 1
    refine ⟨add_nonneg hA hC, ?_⟩
    rcases hA.eq_or_lt with hA0 | hA_pos
    · subst hA0
      have hB : B = 0 := by
        have hval := h (-C - 1) (2 * B)
        have heq : 0 * (-C - 1) ^ 2 + 2 * B * (-C - 1) * (2 * B) + C * (2 * B) ^ 2 =
            -4 * B ^ 2 := by ring
        rw [heq] at hval; nlinarith [sq_nonneg B]
      subst hB; norm_num
    · have hval := h (-B) A
      have heq : A * (-B) ^ 2 + 2 * B * (-B) * A + C * A ^ 2 = A * (A * C - B ^ 2) := by ring
      rw [heq] at hval; exact nonneg_of_mul_nonneg_right hval hA_pos
  · have hAC : 0 ≤ A * C := by nlinarith [sq_nonneg B]
    have hA : 0 ≤ A := by
      by_contra hlt; push Not at hlt
      have hC_nonpos : C ≤ 0 := by by_contra hgt; push Not at hgt; nlinarith
      linarith
    rcases hA.eq_or_lt with hA0 | hA_pos
    · subst hA0; have hB0 : B = 0 := by nlinarith [sq_nonneg B]
      subst hB0; nlinarith [sq_nonneg y]
    · have hident : A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) =
          (A * x + B * y) ^ 2 + (A * C - B ^ 2) * y ^ 2 := by ring
      have hmul_nn : 0 ≤ A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) := by
        rw [hident]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg y))
      exact nonneg_of_mul_nonneg_right hmul_nn hA_pos

private lemma two_nonneg_iff_add_and_mul_nonneg (p q : ℝ) :
    (0 ≤ p ∧ 0 ≤ q) ↔ 0 ≤ p + q ∧ 0 ≤ p * q := by
  refine ⟨fun ⟨hp, hq⟩ ↦ ⟨add_nonneg hp hq, mul_nonneg hp hq⟩, fun ⟨hadd, hmul⟩ ↦ ?_⟩
  by_cases hp : 0 ≤ p
  · rcases hp.eq_or_lt with rfl | hp_pos
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨hp_pos.le, nonneg_of_mul_nonneg_right hmul hp_pos⟩
  · push Not at hp
    have hq : q ≤ 0 := by by_contra hgt; push Not at hgt; nlinarith
    linarith

private lemma quadForm2_depolarized_iff {d : ℕ} (hd : 2 ≤ d) {c ε : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hε : 0 < ε) (μ : ℝ) :
    (∀ x y : ℝ, 0 ≤ (μ * (Real.exp ε - 1) / d) * (x ^ 2 + y ^ 2) +
        (1 - μ) * (Real.exp ε * x ^ 2 - (Real.sqrt c * x + Real.sqrt (1 - c) * y) ^ 2)) ↔
      minDepolarizingParam d c ε ≤ μ ∧ μ ≤ maxDepolarizingParam d c ε := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have heps1_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  set A := μ * (Real.exp ε - 1) / d + (1 - μ) * (Real.exp ε - c)
  set B := -(1 - μ) * (Real.sqrt c * Real.sqrt (1 - c))
  set C := μ * (Real.exp ε - 1) / d + (1 - μ) * (c - 1)
  have hsc := Real.sq_sqrt hc0; have hsr := Real.sq_sqrt (sub_nonneg.mpr hc1)
  have hpoly : ∀ x y : ℝ, (μ * (Real.exp ε - 1) / d) * (x ^ 2 + y ^ 2) +
      (1 - μ) * (Real.exp ε * x ^ 2 - (Real.sqrt c * x + Real.sqrt (1 - c) * y) ^ 2) =
      A * x ^ 2 + 2 * B * x * y + C * y ^ 2 := fun x y ↦ by
    dsimp only [A, B, C]
    calc (μ * (Real.exp ε - 1) / d) * (x ^ 2 + y ^ 2) +
          (1 - μ) * (Real.exp ε * x ^ 2 - (Real.sqrt c * x + Real.sqrt (1 - c) * y) ^ 2)
        = (μ * (Real.exp ε - 1) / d) * (x ^ 2 + y ^ 2) +
            (1 - μ) * ((Real.exp ε - Real.sqrt c ^ 2) * x ^ 2 -
              2 * (Real.sqrt c * Real.sqrt (1 - c)) * x * y -
              Real.sqrt (1 - c) ^ 2 * y ^ 2) := by ring
      _ = _ := by rw [hsc, hsr]; ring
  simp_rw [hpoly]; rw [quadForm2_nonneg_iff]
  set p := μ / d + (1 - μ) * qldpRootMinus c ε
  set q := μ / d + (1 - μ) * qldpRootPlus c ε
  have hroots_sum := qldpRoot_sum c ε; have hroots_mul := qldpRoot_mul hc1 hε
  have hsum : A + C = (Real.exp ε - 1) * (p + q) := by
    dsimp only [A, C, p, q]
    have hpq : μ / d + (1 - μ) * qldpRootMinus c ε + (μ / d + (1 - μ) * qldpRootPlus c ε) =
        2 * (μ / d) + (1 - μ) * (qldpRootMinus c ε + qldpRootPlus c ε) := by ring
    rw [hpq, hroots_sum]; ring
  have hdet : A * C - B ^ 2 = (Real.exp ε - 1) ^ 2 * (p * q) := by
    dsimp only [A, B, C, p, q]
    have hB2 : (-(1 - μ) * (Real.sqrt c * Real.sqrt (1 - c))) ^ 2 =
        (1 - μ) ^ 2 * (Real.sqrt c ^ 2 * Real.sqrt (1 - c) ^ 2) := by ring
    rw [hB2, hsc, hsr]
    have hAC : (μ * (Real.exp ε - 1) / d + (1 - μ) * (Real.exp ε - c)) *
        (μ * (Real.exp ε - 1) / d + (1 - μ) * (c - 1)) - (1 - μ) ^ 2 * (c * (1 - c)) =
        (Real.exp ε - 1) ^ 2 * ((μ / d) ^ 2 + (μ / d) * (1 - μ) * 1 +
          (1 - μ) ^ 2 * (Real.exp ε * (c - 1) / (Real.exp ε - 1) ^ 2)) := by
      field_simp [hd_pos.ne', heps1_pos.ne']; ring
    have hprod_eq : (μ / d) ^ 2 + (μ / d) * (1 - μ) * (qldpRootMinus c ε + qldpRootPlus c ε) +
        (1 - μ) ^ 2 * (qldpRootMinus c ε * qldpRootPlus c ε) =
        (μ / d + (1 - μ) * qldpRootMinus c ε) * (μ / d + (1 - μ) * qldpRootPlus c ε) := by ring
    rw [hAC, ← hroots_mul, ← hprod_eq, hroots_sum]
  have hequiv : (0 ≤ A + C ∧ 0 ≤ A * C - B ^ 2) ↔ (0 ≤ p ∧ 0 ≤ q) := by
    rw [hsum, hdet]
    exact ⟨fun ⟨h1, h2⟩ ↦ (two_nonneg_iff_add_and_mul_nonneg p q).mpr
      ⟨nonneg_of_mul_nonneg_right h1 heps1_pos,
        nonneg_of_mul_nonneg_right h2 (sq_pos_of_pos heps1_pos)⟩,
      fun ⟨hp, hq⟩ ↦ ⟨mul_nonneg heps1_pos.le (add_nonneg hp hq),
        mul_nonneg (sq_nonneg _) (mul_nonneg hp hq)⟩⟩
  rw [hequiv]; refine and_congr ?_ ?_
  · dsimp only [p]; rw [minDepolarizingParam_def]
    have hg := qldpRootMinus_nonpos (ε := ε) hc1
    rw [div_le_iff_of_neg (by nlinarith)]
    have hmul : (μ / d + (1 - μ) * qldpRootMinus c ε) * d =
        μ * (1 - d * qldpRootMinus c ε) + d * qldpRootMinus c ε := by
      field_simp [hd_pos.ne']; ring
    exact ⟨fun h ↦ by have h' := mul_nonneg h hd_pos.le; rw [hmul] at h'; linarith,
      fun h ↦ nonneg_of_mul_nonneg_left (by rw [hmul]; linarith) hd_pos⟩
  · dsimp only [q]; rw [maxDepolarizingParam_def]
    have hg : 1 ≤ qldpRootPlus c ε := by
      linarith [qldpRootMinus_nonpos (ε := ε) hc1, qldpRoot_sum c ε]
    rw [le_div_iff₀ (by nlinarith)]
    have hmul : (μ / d + (1 - μ) * qldpRootPlus c ε) * d =
        d * qldpRootPlus c ε - μ * (d * qldpRootPlus c ε - 1) := by
      field_simp [hd_pos.ne']; ring
    exact ⟨fun h ↦ by have h' := mul_nonneg h hd_pos.le; rw [hmul] at h'; linarith,
      fun h ↦ nonneg_of_mul_nonneg_left (by rw [hmul]; linarith) hd_pos⟩

private lemma exists_orth_decomp {d : ℕ} (hd : 2 ≤ d)
    {ψ φ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    ∃ ψ_perp : EuclideanSpace ℂ (Fin d),
      ‖ψ_perp‖ = 1 ∧ ⟪ψ, ψ_perp⟫_ℂ = 0 ∧
        φ = ⟪ψ, φ⟫_ℂ • ψ + ((Real.sqrt (1 - pureOverlap ψ φ) : ℝ) : ℂ) • ψ_perp := by
  have hdiff_sq : ‖φ - ⟪ψ, φ⟫_ℂ • ψ‖ ^ 2 = 1 - pureOverlap ψ φ := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hφ, hψ, mul_one, inner_smul_right,
      ← inner_conj_symm φ ψ]
    have hre : RCLike.re (⟪ψ, φ⟫_ℂ * starRingEnd ℂ ⟪ψ, φ⟫_ℂ) = ‖⟪ψ, φ⟫_ℂ‖ ^ 2 := by
      rw [RCLike.mul_conj (K := ℂ), ← RCLike.ofReal_pow, RCLike.ofReal_re]
    change (1 : ℝ) ^ 2 - 2 * RCLike.re (⟪ψ, φ⟫_ℂ * starRingEnd ℂ ⟪ψ, φ⟫_ℂ) +
      ‖⟪ψ, φ⟫_ℂ‖ ^ 2 = 1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2
    rw [hre]; ring
  rcases (pureOverlap_le_one hψ hφ).eq_or_lt with hc1 | hc_lt1
  · obtain ⟨ψ_perp, h1, h2⟩ := exists_unit_orthogonal hd ψ hψ
    have h0 : φ = ⟪ψ, φ⟫_ℂ • ψ :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hdiff_sq, hc1, sub_self])))
    refine ⟨ψ_perp, h1, h2, ?_⟩
    rw [hc1, sub_self, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, add_zero]
    exact h0
  · set r := Real.sqrt (1 - pureOverlap ψ φ)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hc_lt1)
    have hr_sq : r ^ 2 = 1 - pureOverlap ψ φ := Real.sq_sqrt (sub_nonneg.mpr hc_lt1.le)
    let ψ_perp := ((r⁻¹ : ℝ) : ℂ) • (φ - ⟪ψ, φ⟫_ℂ • ψ)
    have hdiff_norm : ‖φ - ⟪ψ, φ⟫_ℂ • ψ‖ = r := by nlinarith [norm_nonneg (φ - ⟪ψ, φ⟫_ℂ • ψ)]
    refine ⟨ψ_perp,
      by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        hdiff_norm, inv_mul_cancel₀ hr_pos.ne'],
      by dsimp only [ψ_perp]; rw [inner_smul_right, inner_sub_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hψ]; simp,
      by dsimp only [ψ_perp]; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
        Complex.ofReal_one, one_smul, add_sub_cancel]⟩

private lemma norm_sq_orth_decomp {d : ℕ} {ψ φ : EuclideanSpace ℂ (Fin d)}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (horth : ⟪ψ, φ⟫_ℂ = 0) (w : EuclideanSpace ℂ (Fin d)) :
    ‖w‖ ^ 2 = ‖⟪ψ, w⟫_ℂ‖ ^ 2 + ‖⟪φ, w⟫_ℂ‖ ^ 2 +
      ‖w - ⟪ψ, w⟫_ℂ • ψ - ⟪φ, w⟫_ℂ • φ‖ ^ 2 := by
  let wp := w - ⟪ψ, w⟫_ℂ • ψ - ⟪φ, w⟫_ℂ • φ
  have hsymm : ⟪φ, ψ⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have ho1 : ⟪ψ, wp⟫_ℂ = 0 := by
    simp [wp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ, horth]
  have ho2 : ⟪φ, wp⟫_ℂ = 0 := by
    simp [wp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ, hsymm]
  have h1 : ⟪⟪ψ, w⟫_ℂ • ψ + ⟪φ, w⟫_ℂ • φ, wp⟫_ℂ = 0 := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, ho1, ho2]; simp
  have h2 : ⟪⟪ψ, w⟫_ℂ • ψ, ⟪φ, w⟫_ℂ • φ⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, horth]; simp
  have hn1 : ‖w‖ ^ 2 = ‖⟪ψ, w⟫_ℂ • ψ + ⟪φ, w⟫_ℂ • φ‖ ^ 2 + ‖wp‖ ^ 2 := by
    conv_lhs => rw [show w = (⟪ψ, w⟫_ℂ • ψ + ⟪φ, w⟫_ℂ • φ) + wp by dsimp only [wp]; abel]
    rw [norm_add_sq (𝕜 := ℂ), h1]; simp
  have hn2 : ‖⟪ψ, w⟫_ℂ • ψ + ⟪φ, w⟫_ℂ • φ‖ ^ 2 = ‖⟪ψ, w⟫_ℂ‖ ^ 2 + ‖⟪φ, w⟫_ℂ‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), h2, norm_smul, norm_smul, hψ, hφ]; simp
  linarith

private lemma posSemidef_loewner_depolarizedPureState_iff {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε : 0 < ε) {ψ φ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (μ : ℝ) :
    ((Real.exp ε : ℂ) • depolarizedPureState ψ μ - depolarizedPureState φ μ).PosSemidef ↔
      minDepolarizingParam d (pureOverlap ψ φ) ε ≤ μ ∧
        μ ≤ maxDepolarizingParam d (pureOverlap ψ φ) ε := by
  let H := (Real.exp ε : ℂ) • depolarizedPureState ψ μ - depolarizedPureState φ μ
  have hHerm : H.IsHermitian := by
    dsimp only [H]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      (depolarizedPureState_isHermitian ψ μ).eq, (depolarizedPureState_isHermitian φ μ).eq,
      RCLike.star_def, Complex.conj_ofReal]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have heps1_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hquad_eq : ∀ u : Fin d → ℂ,
      RCLike.re (star u ⬝ᵥ (H *ᵥ u)) =
        (μ * (Real.exp ε - 1) / d) * ‖(WithLp.equiv 2 (Fin d → ℂ)).symm u‖ ^ 2 +
          (1 - μ) * (Real.exp ε * ‖⟪ψ, (WithLp.equiv 2 (Fin d → ℂ)).symm u⟫_ℂ‖ ^ 2 -
            ‖⟪φ, (WithLp.equiv 2 (Fin d → ℂ)).symm u⟫_ℂ‖ ^ 2) := fun u ↦ by
    dsimp only [H]
    have hre_mul : RCLike.re ((Real.exp ε : ℂ) * (star u ⬝ᵥ (depolarizedPureState ψ μ *ᵥ u))) =
        Real.exp ε * RCLike.re (star u ⬝ᵥ (depolarizedPureState ψ μ *ᵥ u)) := by
      simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      map_sub, hre_mul, re_dotProduct_depolarizedPureState ψ μ u,
      re_dotProduct_depolarizedPureState φ μ u]; ring
  set c := pureOverlap ψ φ; set α := ⟪ψ, φ⟫_ℂ; set r := Real.sqrt (1 - c)
  obtain ⟨ψ_perp, hψ_perp_norm, hψ_perp_orth, hφ_decomp⟩ := exists_orth_decomp hd hψ hφ
  let ω : ℂ := if α = 0 then 1 else α / (‖α‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]; split_ifs with hα0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg α),
        div_self (norm_ne_zero_iff.mpr hα0)]
  have hω_mul : star α * ω = ((Real.sqrt c : ℝ) : ℂ) := by
    dsimp only [ω]; split_ifs with hα0
    · simp [c, pureOverlap_def, α, hα0]
    · have hα_ne : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα0)
      have haa : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
      calc star α * (α / (‖α‖ : ℂ)) = (α * star α) / (‖α‖ : ℂ) := by ring
        _ = ((‖α‖ ^ 2 : ℝ) : ℂ) / (‖α‖ : ℂ) := by rw [haa]
        _ = (‖α‖ : ℂ) := by rw [Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hα_ne]
        _ = ((Real.sqrt c : ℝ) : ℂ) := by
          rw [show ‖α‖ = Real.sqrt c from (Real.sqrt_sq (norm_nonneg _)).symm]
  have hω_star_mul : ω * star ω = 1 := by rw [RCLike.star_def, RCLike.mul_conj, hω_norm]; norm_num
  have hdecomp_quad : ∀ w : EuclideanSpace ℂ (Fin d),
      let z₁' := star ω * ⟪ψ, w⟫_ℂ; let z₂ := ⟪ψ_perp, w⟫_ℂ
      let wp := w - ⟪ψ, w⟫_ℂ • ψ - ⟪ψ_perp, w⟫_ℂ • ψ_perp
      (μ * (Real.exp ε - 1) / d) * ‖w‖ ^ 2 +
        (1 - μ) * (Real.exp ε * ‖⟪ψ, w⟫_ℂ‖ ^ 2 - ‖⟪φ, w⟫_ℂ‖ ^ 2) =
        (μ * (Real.exp ε - 1) / d) * ‖wp‖ ^ 2 +
          ((μ * (Real.exp ε - 1) / d) * (z₁'.re ^ 2 + z₂.re ^ 2) +
            (1 - μ) * (Real.exp ε * z₁'.re ^ 2 - (Real.sqrt c * z₁'.re + r * z₂.re) ^ 2)) +
          ((μ * (Real.exp ε - 1) / d) * (z₁'.im ^ 2 + z₂.im ^ 2) +
            (1 - μ) * (Real.exp ε * z₁'.im ^ 2 - (Real.sqrt c * z₁'.im + r * z₂.im) ^ 2)) := by
    intro w z₁' z₂ wp
    have hφ_w : ⟪φ, w⟫_ℂ = ((Real.sqrt c : ℝ) : ℂ) * z₁' + (r : ℂ) * z₂ := by
      rw [hφ_decomp, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
        ← RCLike.star_def]
      have h1 : star α * ⟪ψ, w⟫_ℂ = ((Real.sqrt c : ℝ) : ℂ) * z₁' := by
        dsimp only [z₁']
        calc star α * ⟪ψ, w⟫_ℂ = star α * (ω * star ω) * ⟪ψ, w⟫_ℂ := by rw [hω_star_mul, mul_one]
          _ = (star α * ω) * (star ω * ⟪ψ, w⟫_ℂ) := by ring
          _ = ((Real.sqrt c : ℝ) : ℂ) * (star ω * ⟪ψ, w⟫_ℂ) := by rw [hω_mul]
      rw [h1]
    have hz1_norm : ‖⟪ψ, w⟫_ℂ‖ ^ 2 = z₁'.re ^ 2 + z₁'.im ^ 2 := by
      rw [show ‖⟪ψ, w⟫_ℂ‖ = ‖z₁'‖ by dsimp only [z₁']; rw [norm_mul, norm_star, hω_norm, one_mul],
        Complex.sq_norm, Complex.normSq_apply]; ring
    have hz2_norm : ‖⟪ψ_perp, w⟫_ℂ‖ ^ 2 = z₂.re ^ 2 + z₂.im ^ 2 := by
      change ‖z₂‖ ^ 2 = _; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hφ_norm : ‖⟪φ, w⟫_ℂ‖ ^ 2 =
        (Real.sqrt c * z₁'.re + r * z₂.re) ^ 2 + (Real.sqrt c * z₁'.im + r * z₂.im) ^ 2 := by
      rw [hφ_w, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    rw [norm_sq_orth_decomp hψ hψ_perp_norm hψ_perp_orth w, hz1_norm, hz2_norm, hφ_norm]; ring
  rw [← quadForm2_depolarized_iff hd (pureOverlap_nonneg ψ φ) (pureOverlap_le_one hψ hφ) hε μ]
  refine ⟨fun hpsd x y ↦ ?_, fun hq2 ↦ ?_⟩
  · let w : EuclideanSpace ℂ (Fin d) := (ω * (x : ℂ)) • ψ + (y : ℂ) • ψ_perp
    have hsymm : ⟪ψ_perp, ψ⟫_ℂ = 0 := by rw [← inner_conj_symm, hψ_perp_orth, map_zero]
    have h1 : ⟪ψ, w⟫_ℂ = ω * (x : ℂ) := by
      dsimp only [w]; rw [inner_add_right, inner_smul_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hψ, hψ_perp_orth]; simp
    have h2 : ⟪ψ_perp, w⟫_ℂ = (y : ℂ) := by
      dsimp only [w]; rw [inner_add_right, inner_smul_right, inner_smul_right, hsymm,
        inner_self_eq_norm_sq_to_K, hψ_perp_norm]; simp
    have hz1' : star ω * ⟪ψ, w⟫_ℂ = (x : ℂ) := by
      rw [h1]; calc star ω * (ω * (x : ℂ)) = (ω * star ω) * (x : ℂ) := by ring
        _ = (x : ℂ) := by rw [hω_star_mul, one_mul]
    have hw_perp : w - ⟪ψ, w⟫_ℂ • ψ - ⟪ψ_perp, w⟫_ℂ • ψ_perp = 0 := by
      rw [h1, h2]; dsimp only [w]; abel
    have hq : 0 ≤ RCLike.re (star w.ofLp ⬝ᵥ (H *ᵥ w.ofLp)) :=
      (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg w.ofLp)).1
    rw [hquad_eq, show (WithLp.equiv 2 (Fin d → ℂ)).symm w.ofLp = w from rfl,
      hdecomp_quad w, hw_perp, hz1', h2] at hq
    simpa using hq
  · refine posSemidef_of_re_dotProduct_nonneg hHerm fun u ↦ ?_
    rw [hquad_eq]; let w : EuclideanSpace ℂ (Fin d) := (WithLp.equiv 2 (Fin d → ℂ)).symm u
    change 0 ≤ (μ * (Real.exp ε - 1) / d) * ‖w‖ ^ 2 +
      (1 - μ) * (Real.exp ε * ‖⟪ψ, w⟫_ℂ‖ ^ 2 - ‖⟪φ, w⟫_ℂ‖ ^ 2)
    rw [hdecomp_quad w]
    have hμ_ge := (quadForm2_depolarized_iff hd (pureOverlap_nonneg ψ φ)
      (pureOverlap_le_one hψ hφ) hε μ).mp hq2 |>.1
    have hμ_nn : 0 ≤ μ := (minDepolarizingParam_nonneg d (pureOverlap_le_one hψ hφ) ε).trans hμ_ge
    exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg (mul_nonneg hμ_nn heps1_pos.le) hd_pos.le)
      (sq_nonneg _)) (hq2 _ _)) (hq2 _ _)

/-- For `v ≥ 2`, `d ≥ 2`, `ε > 0`, and unit vectors `ψ`, `depolarizedPureMech ψ μ` is `ε`-QLDP if
and only if `μ` lies between `minDepolarizingParam d (minPureOverlap ψ) ε` and
`maxDepolarizingParam d (minPureOverlap ψ) ε`. -/
theorem isQLDP_depolarizedPureMech_iff {v d : ℕ} (hv : 2 ≤ v) (hd : 2 ≤ d) {ε : ℝ}
    (hε : 0 < ε) {ψ : Fin v → EuclideanSpace ℂ (Fin d)} (hψ : ∀ x, ‖ψ x‖ = 1) (μ : ℝ) :
    IsQLDP ε (depolarizedPureMech ψ μ) ↔
      minDepolarizingParam d (minPureOverlap ψ) ε ≤ μ ∧
        μ ≤ maxDepolarizingParam d (minPureOverlap ψ) ε := by
  rw [isQLDP_iff_loewner]
  refine ⟨fun ⟨_, hloew⟩ ↦ ?_, fun ⟨hμ_lo, hμ_hi⟩ ↦ ?_⟩
  · obtain ⟨x₀, x₁, _, hc_eq⟩ := exists_pair_pureOverlap_eq_minPureOverlap hv ψ
    have hpair := (posSemidef_loewner_depolarizedPureState_iff hd hε (hψ x₁) (hψ x₀) μ).mp
      (hloew x₀ x₁)
    rwa [pureOverlap_comm, hc_eq] at hpair
  · have hc_le1 := minPureOverlap_le_one hv hψ
    have hμ0 : 0 ≤ μ := (minDepolarizingParam_nonneg d hc_le1 ε).trans hμ_lo
    have hμ1 : μ ≤ (d : ℝ) / (d - 1) := hμ_hi.trans (maxDepolarizingParam_le_div hd hc_le1 ε)
    refine ⟨isCQChannel_depolarizedPureMech hd hψ hμ0 hμ1, fun x x' ↦ ?_⟩
    by_cases hxx' : x = x'
    · subst hxx'
      have heq : (Real.exp ε : ℂ) • depolarizedPureMech ψ μ x - depolarizedPureMech ψ μ x =
          (Real.exp ε - 1) • depolarizedPureMech ψ μ x := by
        ext i j; simp [Complex.real_smul]; ring
      rw [heq]; exact (isDensityMatrix_depolarizedPureState hd (hψ x) hμ0 hμ1).posSemidef.smul
        (sub_nonneg.mpr (Real.one_le_exp hε.le))
    · have hne : x' ≠ x := Ne.symm hxx'
      have hc_ge := minPureOverlap_le_pureOverlap ψ hne
      have hc_le := pureOverlap_le_one (hψ x') (hψ x)
      exact (posSemidef_loewner_depolarizedPureState_iff hd hε (hψ x') (hψ x) μ).mpr
        ⟨(minDepolarizingParam_anti d hc_ge hc_le ε).trans hμ_lo,
          hμ_hi.trans (maxDepolarizingParam_mono hd hc_ge hc_le ε)⟩

end DepolarizedQLDP

end Papers.arxiv_2501_10152
