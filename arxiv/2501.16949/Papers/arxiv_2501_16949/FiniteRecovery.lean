module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruchi and Lalit Kumar Vashisht, "Frames for source recovery from non-uniform dynamical samples",
arXiv:2501.16949v1 (2025), https://arxiv.org/abs/2501.16949, DOI 10.1142/S0219691325500456.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2501_16949.DynamicalSystem

import Papers.arxiv_2501_16949.Frames

/-!
# Source Recovery in Finitely Many Non-Uniform Iterations

Formalization of the main finite-time recovery theorems in Subsection 3.3 of
Ruchi and Lalit Kumar Vashisht, *Frames for source recovery from non-uniform dynamical samples*
(`arXiv:2501.16949v1`):

1. **Proposition 3.13**: Closedness of the range of `finiteDataCLM` in
   `FiniteRowSpace (NonuniformIdx N r) (finWindow N r K)` when `{g_j}` is a frame for `H` and
   `1 ≤ |[2K]| < ∞`.
2. **Theorem 3.14**: Characterization of stable finite-time recovery of
   unconstrained sources `w ∈ H` (`W = ⊤`): `IsStablyRecoverableFinite h A ⊤ hg K` (and `∃ K, ...`)
   holds iff `{g_j}` is a frame for `H`.
3. **Theorem 3.16**: Necessary condition for stable finite-time recovery of
   sources `w ∈ W` in a closed subspace `W ⊆ H` when `1 ∉ σ(A)`: `{P_W (I - A^*)^{-1} g_j}` is a
   frame for `W`.

## Main declarations

- Row-projection helpers: `finiteRowProjCLM`, `finiteRowProjCLM_apply`, `norm_finiteRowProjCLM_le`,
  `card_finWindow_pos`.
- Closed range of data operator (Proposition 3.13): `isClosed_range_finiteDataCLM`.
- Unconstrained finite-time recovery characterization (Theorem 3.14):
  `isStablyRecoverableFinite_iff_exists_isHilbertFrame`,
  `exists_isStablyRecoverableFinite_iff_exists_isHilbertFrame`.
- Closed-subspace necessary condition (Theorem 3.16):
  `isHilbertFrame_starProjection_one_sub_adjoint_inv_of_finite`,
  `isHilbertFrame_starProjection_one_sub_adjoint_inv`.

## Source correspondence

From `main.tex` (`arXiv:2501.16949v1`, Subsection 3.3):

- Proposition 3.13 (ll. 537–659): `isClosed_range_finiteDataCLM`.
- Theorem 3.14 (ll. 663–926):
  `isStablyRecoverableFinite_iff_exists_isHilbertFrame`,
  `exists_isStablyRecoverableFinite_iff_exists_isHilbertFrame`.
- Theorem 3.16 (ll. 964–1034):
  `isHilbertFrame_starProjection_one_sub_adjoint_inv_of_finite`,
  `isHilbertFrame_starProjection_one_sub_adjoint_inv`.

## Formalization Notes

See `README.md#formalization-notes` and `FiniteExamples.lean` for Theorem 3.14
(`w ∈ W` vs unconstrained `w ∈ H`).
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_16949

/-! ### 1. Shared finite-row projection helpers -/

section FiniteRowHelpers

/-- Coordinate row projection `T ↦ T l` from `FiniteRowSpace ι κ` to `ℓ²(ι, ℂ)`. -/
@[nolint defsWithUnderscore]
def finiteRowProjCLM {ι κ : Type*} [Fintype κ] (l : κ) :
    FiniteRowSpace ι κ →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T l
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun T ↦ by
      change ‖T l‖ ≤ 1 * ‖T‖
      rw [one_mul]
      exact norm_row_le_finiteRowSpace T l)

/-- Pointwise evaluation `finiteRowProjCLM l T = T l`. -/
@[simp, grind =] theorem finiteRowProjCLM_apply {ι κ : Type*} [Fintype κ] (l : κ)
    (T : FiniteRowSpace ι κ) : finiteRowProjCLM l T = T l := by
  rw [finiteRowProjCLM]
  exact LinearMap.mkContinuous_apply _ _ _ T

/-- Operator norm bound `‖finiteRowProjCLM l‖ ≤ 1`. -/
theorem norm_finiteRowProjCLM_le {ι κ : Type*} [Fintype κ] (l : κ) :
    ‖(finiteRowProjCLM (ι := ι) l :
      FiniteRowSpace ι κ →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Nonemptiness of `finWindow N r K` implies `1 ≤ K`. -/
lemma card_finWindow_pos {N r K : ℕ} (h : IsNonuniformParam N r)
    (hK : 1 ≤ (finWindow N r K).card) : 1 ≤ K := by
  rw [card_finWindow h K] at hK
  omega

private lemma isHilbertFrame_analysisCLM_eq {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {g : ι → H} {β₁ β₂ : ℝ}
    (hg₁ : IsBesselFamily ℂ g β₁) (hg₂ : IsBesselFamily ℂ g β₂) :
    hg₁.analysisCLM = hg₂.analysisCLM := by
  ext x j
  simp [IsBesselFamily.analysisCLM_apply]

end FiniteRowHelpers

/-! ### 2. Proposition 3.13: Closed range of `finiteDataCLM` -/

section Proposition311

/-- **Closed range of the finite-time data operator**:
if `{g_j}` is a Hilbert frame for `H` and `1 ≤ (finWindow N r K).card`, then
`Set.range (finiteDataCLM h A hf.isBesselFamily K)` is a closed subspace of
`FiniteRowSpace (NonuniformIdx N r) (finWindow N r K)`. -/
theorem isClosed_range_finiteDataCLM {N r : ℕ} (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) {g : NonuniformIdx N r → H} {α β : ℝ} (hf : IsHilbertFrame ℂ g α β)
    {K : ℕ} (hK : 1 ≤ (finWindow N r K).card) :
    IsClosed (Set.range (finiteDataCLM h A hf.isBesselFamily K)) := by
  have hK1 : 1 ≤ K := card_finWindow_pos h hK
  let l0 : finWindow N r K := ⟨evenPt N r 0, evenPt_zero_mem_finWindow hK1⟩
  let lNeg2 : finWindow N r K := ⟨evenPt N r (-1), evenPt_neg_one_mem_finWindow hK1⟩
  let lShift0 : finWindow N r K := ⟨shiftedPt N r 0, shiftedPt_zero_mem_finWindow hK1⟩
  let L : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ] H :=
    hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM
  let D := finiteDataCLM h A hf.isBesselFamily K
  let R0 : FiniteRowSpace (NonuniformIdx N r) (finWindow N r K) →L[ℂ] H :=
    L.comp (finiteRowProjCLM l0)
  let RNeg2 : FiniteRowSpace (NonuniformIdx N r) (finWindow N r K) →L[ℂ] H :=
    L.comp (finiteRowProjCLM lNeg2)
  let RShift0 : FiniteRowSpace (NonuniformIdx N r) (finWindow N r K) →L[ℂ] H :=
    L.comp (finiteRowProjCLM lShift0) - A.comp R0
  let leftInv : FiniteRowSpace (NonuniformIdx N r) (finWindow N r K) →L[ℂ] H × H × H :=
    R0.prod (RNeg2.prod RShift0)
  have hleft : ∀ p : H × H × H, leftInv (D p) = p := by
    rintro ⟨x0, xNeg2, w⟩
    have hp0 : R0 (D (x0, xNeg2, w)) = x0 := by
      dsimp only [R0, L, D]
      rw [ContinuousLinearMap.comp_apply, finiteRowProjCLM_apply, finiteDataCLM_apply_row]
      change hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM
        (hf.isBesselFamily.analysisCLM (nonuniformState A x0 xNeg2 w (evenPt N r 0))) = x0
      rw [nonuniformState_evenPt_zero h, hf.dualFamily_synthesisCLM_analysisCLM]
    have hpNeg2 : RNeg2 (D (x0, xNeg2, w)) = xNeg2 := by
      dsimp only [RNeg2, L, D]
      rw [ContinuousLinearMap.comp_apply, finiteRowProjCLM_apply, finiteDataCLM_apply_row]
      change hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM
        (hf.isBesselFamily.analysisCLM (nonuniformState A x0 xNeg2 w (evenPt N r (-1)))) = xNeg2
      rw [nonuniformState_evenPt_neg_one h, hf.dualFamily_synthesisCLM_analysisCLM]
    have hpShift0 : RShift0 (D (x0, xNeg2, w)) = w := by
      dsimp only [RShift0, L, D]
      rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        finiteRowProjCLM_apply, finiteDataCLM_apply_row]
      change hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM
        (hf.isBesselFamily.analysisCLM (nonuniformState A x0 xNeg2 w (shiftedPt N r 0))) -
          A (R0 (D (x0, xNeg2, w))) = w
      rw [nonuniformState_evenPt_step h A x0 xNeg2 w 0, nonuniformState_evenPt_zero h,
        hf.dualFamily_synthesisCLM_analysisCLM, hp0]
      abel
    exact Prod.ext hp0 (Prod.ext hpNeg2 hpShift0)
  let C : ℝ≥0 := ‖leftInv‖₊
  have hanti : AntilipschitzWith C D :=
    D.antilipschitz_of_bound fun p ↦ by
      calc ‖p‖ = ‖leftInv (D p)‖ := by rw [hleft p]
        _ ≤ (C : ℝ) * ‖D p‖ := leftInv.le_opNorm (D p)
  exact hanti.isClosed_range D.uniformContinuous

end Proposition311

/-! ### 3. Theorem 3.14: Unconstrained finite-time recovery (`w ∈ H`) -/

section Theorem312

private lemma analysisCLM_one_sub_pow_bound {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) {g : ι → H} {β : ℝ} (hg : IsBesselFamily ℂ g β)
    {M : ℝ} (hM : 0 ≤ M) (h1A : ∀ u : H, ‖(1 - A) u‖ ≤ M * ‖hg.analysisCLM u‖) :
    ∀ k : ℕ, ∃ Ck ≥ 0, ∀ u : H, ‖hg.analysisCLM (((1 - A) ^ k) u)‖ ≤ Ck * ‖hg.analysisCLM u‖ := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun u ↦ ?_⟩
    simp
  | succ k ih =>
    obtain ⟨Ck, hCk_nn, hCk⟩ := ih
    refine ⟨Ck * (√β * M), mul_nonneg hCk_nn (mul_nonneg (Real.sqrt_nonneg β) hM), fun u ↦ ?_⟩
    have hpow : (((1 - A) ^ (k + 1)) u) = ((1 - A) ^ k) ((1 - A) u) := by
      rw [pow_succ, mul_apply_eq_comp]
    rw [hpow]
    calc ‖hg.analysisCLM (((1 - A) ^ k) ((1 - A) u))‖
        ≤ Ck * ‖hg.analysisCLM ((1 - A) u)‖ := hCk ((1 - A) u)
      _ ≤ Ck * (√β * ‖(1 - A) u‖) := by
          gcongr
          exact (hg.analysisCLM.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hg.norm_analysisCLM_le (norm_nonneg _))
      _ ≤ Ck * (√β * (M * ‖hg.analysisCLM u‖)) := by gcongr; exact h1A u
      _ = Ck * (√β * M) * ‖hg.analysisCLM u‖ := by ring

private lemma pow_eq_sum_one_sub {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →L[ℂ] H) (m : ℕ) :
    A ^ m = ∑ k ∈ Finset.range (m + 1),
      ((m.choose k : ℂ) * (-1 : ℂ) ^ k) • (1 - A) ^ k := by
  have hcomm : Commute (-(1 - A)) (1 : H →L[ℂ] H) := Commute.one_right _
  have hA : A = -(1 - A) + 1 := by abel
  conv_lhs => rw [hA]
  rw [hcomm.add_pow m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, show -(1 - A) = (-1 : ℂ) • (1 - A) by rw [neg_one_smul], smul_pow,
    smul_mul_assoc, ← map_natCast (algebraMap ℂ (H →L[ℂ] H)), ← Algebra.commutes (m.choose k : ℂ),
    ← Algebra.smul_def, smul_smul, mul_comm ((m.choose k : ℂ))]

private lemma analysisCLM_pow_bound {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) {g : ι → H} {β : ℝ} (hg : IsBesselFamily ℂ g β)
    {M : ℝ} (hM : 0 ≤ M) (h1A : ∀ u : H, ‖(1 - A) u‖ ≤ M * ‖hg.analysisCLM u‖) (m : ℕ) :
    ∃ Bm ≥ 0, ∀ w : H, ‖hg.analysisCLM ((A ^ m) w)‖ ≤ Bm * ‖hg.analysisCLM w‖ := by
  have hstep := analysisCLM_one_sub_pow_bound A hg hM h1A
  choose C hC_nn hC using hstep
  refine ⟨∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * C k,
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hC_nn k), fun w ↦ ?_⟩
  have hsum : (A ^ m) w = ∑ k ∈ Finset.range (m + 1),
      ((m.choose k : ℂ) * (-1 : ℂ) ^ k) • ((1 - A) ^ k) w := by
    rw [pow_eq_sum_one_sub A m, FunLike.coe_sum, Finset.sum_apply]
    rfl
  rw [hsum, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [map_smul, norm_smul, norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow,
    mul_one]
  exact (mul_le_mul_of_nonneg_left (hC k w) (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _).symm

private lemma analysisCLM_affineOrbit_zero_bound {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) {g : ι → H} {β : ℝ} (hg : IsBesselFamily ℂ g β)
    {M : ℝ} (hM : 0 ≤ M) (h1A : ∀ u : H, ‖(1 - A) u‖ ≤ M * ‖hg.analysisCLM u‖) (n : ℕ) :
    ∃ Dn ≥ 0, ∀ w : H, ‖hg.analysisCLM (affineOrbit A 0 w n)‖ ≤ Dn * ‖hg.analysisCLM w‖ := by
  choose B hB_nn hB using analysisCLM_pow_bound A hg hM h1A
  refine ⟨∑ i ∈ Finset.range n, B i, Finset.sum_nonneg fun i _ ↦ hB_nn i, fun w ↦ ?_⟩
  rw [affineOrbit_eq_pow_add_sum, map_zero, zero_add, map_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hB i w)

private lemma analysisCLM_nonuniformState_zero_bound {N r : ℕ} (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H)
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β)
    {M : ℝ} (hM : 0 ≤ M) (h1A : ∀ u : H, ‖(1 - A) u‖ ≤ M * ‖hg.analysisCLM u‖)
    (l : NonuniformIdx N r) :
    ∃ Dl ≥ 0, ∀ w : H,
      ‖hg.analysisCLM (nonuniformState A 0 0 w l)‖ ≤ Dl * ‖hg.analysisCLM w‖ := by
  rcases exists_posRay_or_negRay l with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · obtain ⟨Dn, hDn_nn, hDn⟩ := analysisCLM_affineOrbit_zero_bound A hg hM h1A n
    refine ⟨Dn, hDn_nn, fun w ↦ ?_⟩
    rw [nonuniformState_posRay h]
    exact hDn w
  · obtain ⟨Dn, hDn_nn, hDn⟩ := analysisCLM_affineOrbit_zero_bound A hg hM h1A n
    refine ⟨Dn, hDn_nn, fun w ↦ ?_⟩
    rw [nonuniformState_negRay h]
    exact hDn w

/-- **Characterization of stable finite-time source recovery for `w ∈ H`**:
for a `β`-Bessel family `g : NonuniformIdx N r → H` and `1 ≤ (finWindow N r K).card`,
the unconstrained source term `w ∈ H` (`⊤`) is stably recoverable from `finiteDataCLM h A hg K`
if and only if `{g_j}` is a Hilbert frame for `H`. -/
theorem isStablyRecoverableFinite_iff_exists_isHilbertFrame {N r : ℕ}
    (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β)
    {K : ℕ} (hK : 1 ≤ (finWindow N r K).card) :
    IsStablyRecoverableFinite h A ⊤ hg K ↔ ∃ α β' : ℝ, IsHilbertFrame ℂ g α β' := by
  constructor
  · rintro ⟨R, hR⟩
    let M : ℝ := ‖R‖ * ((finWindow N r K).card : ℝ) + 1
    have hM_nn : 0 ≤ M := by positivity
    have h1A : ∀ u : H, ‖(1 - A) u‖ ≤ M * ‖hg.analysisCLM u‖ := fun u ↦ by
      let w : (⊤ : Submodule ℂ H) := ⟨(1 - A) u, Submodule.mem_top⟩
      have hrec := hR u u w
      have hnorm_data : ‖finiteDataCLM h A hg K (u, u, (1 - A) u)‖ =
          ((finWindow N r K).card : ℝ) * ‖hg.analysisCLM u‖ := by
        rw [finiteRowSpace_norm_eq]
        simp_rw [finiteDataCLM_apply_row, nonuniformState_fixed h A u]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      calc ‖(1 - A) u‖ = ‖R (finiteDataCLM h A hg K (u, u, (1 - A) u))‖ := by rw [hrec]
        _ ≤ ‖R‖ * ‖finiteDataCLM h A hg K (u, u, (1 - A) u)‖ := R.le_opNorm _
        _ = (‖R‖ * ((finWindow N r K).card : ℝ)) * ‖hg.analysisCLM u‖ := by
            rw [hnorm_data, mul_assoc]
        _ ≤ M * ‖hg.analysisCLM u‖ := by gcongr; linarith
    choose D hD_nn hD using analysisCLM_nonuniformState_zero_bound h A hg hM_nn h1A
    let Ctot : ℝ := ‖R‖ * (∑ l : finWindow N r K, D l.1) + 1
    have hCtot_pos : 0 < Ctot := by
      have hsum_nn : 0 ≤ ∑ l : finWindow N r K, D l.1 := Finset.sum_nonneg fun l _ ↦ hD_nn l.1
      have hmul_nn : 0 ≤ ‖R‖ * (∑ l : finWindow N r K, D l.1) := mul_nonneg (norm_nonneg R) hsum_nn
      linarith
    have hlow : ∀ w : H, Ctot⁻¹ ^ 2 * ‖w‖ ^ 2 ≤ ∑' j : NonuniformIdx N r, ‖⟪g j, w⟫_ℂ‖ ^ 2 := by
      intro w
      let w' : (⊤ : Submodule ℂ H) := ⟨w, Submodule.mem_top⟩
      have hrec := hR 0 0 w'
      have hnorm_w : ‖w‖ ≤ Ctot * ‖hg.analysisCLM w‖ := by
        calc ‖w‖ = ‖R (finiteDataCLM h A hg K (0, 0, w))‖ := by rw [hrec]
          _ ≤ ‖R‖ * ‖finiteDataCLM h A hg K (0, 0, w)‖ := R.le_opNorm _
          _ = ‖R‖ * ∑ l : finWindow N r K, ‖hg.analysisCLM (nonuniformState A 0 0 w l.1)‖ := by
              rw [finiteRowSpace_norm_eq]
              simp_rw [finiteDataCLM_apply_row]
          _ ≤ ‖R‖ * ∑ l : finWindow N r K, D l.1 * ‖hg.analysisCLM w‖ := by
              gcongr with l
              exact hD l.1 w
          _ = (‖R‖ * ∑ l : finWindow N r K, D l.1) * ‖hg.analysisCLM w‖ := by
              rw [← Finset.sum_mul, mul_assoc]
          _ ≤ Ctot * ‖hg.analysisCLM w‖ := by
              gcongr
              linarith
      have hle_ana : Ctot⁻¹ * ‖w‖ ≤ ‖hg.analysisCLM w‖ := (inv_mul_le_iff₀ hCtot_pos).mpr hnorm_w
      rw [← hg.norm_analysisCLM_apply_sq]
      calc Ctot⁻¹ ^ 2 * ‖w‖ ^ 2 = (Ctot⁻¹ * ‖w‖) ^ 2 := by ring
        _ ≤ ‖hg.analysisCLM w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hle_ana 2
    refine ⟨Ctot⁻¹ ^ 2, max (Ctot⁻¹ ^ 2) β, isHilbertFrame_iff.mpr ?_⟩
    have hg' := hg.mono (le_max_right (Ctot⁻¹ ^ 2) β)
    exact ⟨by positivity, le_max_left _ _, fun w ↦ ⟨hg'.summable w, hlow w, hg'.tsum_le w⟩⟩
  · rintro ⟨α, β', hf⟩
    have hK1 : 1 ≤ K := card_finWindow_pos h hK
    let l0 : finWindow N r K := ⟨evenPt N r 0, evenPt_zero_mem_finWindow hK1⟩
    let lShift0 : finWindow N r K := ⟨shiftedPt N r 0, shiftedPt_zero_mem_finWindow hK1⟩
    let L : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ] H :=
      hf.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM
    refine ⟨L.comp (finiteRowProjCLM lShift0) - A.comp (L.comp (finiteRowProjCLM l0)), ?_⟩
    intro x0 xNeg2 w
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, finiteRowProjCLM_apply, finiteRowProjCLM_apply,
      finiteDataCLM_apply_row, finiteDataCLM_apply_row,
      isHilbertFrame_analysisCLM_eq hg hf.isBesselFamily,
      nonuniformState_evenPt_step h A x0 xNeg2 w.1 0, nonuniformState_evenPt_zero h,
      hf.dualFamily_synthesisCLM_analysisCLM, hf.dualFamily_synthesisCLM_analysisCLM]
    abel

/-- **Existential characterization of stable finite-time source recovery for `w ∈ H`**:
`w ∈ H` is stably recoverable in finitely many iterations for some `K` with
`1 ≤ (finWindow N r K).card` if and only if `{g_j}` is a Hilbert frame for `H`. -/
theorem exists_isStablyRecoverableFinite_iff_exists_isHilbertFrame {N r : ℕ}
    (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) :
    (∃ K : ℕ, 1 ≤ (finWindow N r K).card ∧ IsStablyRecoverableFinite h A ⊤ hg K) ↔
      ∃ α β' : ℝ, IsHilbertFrame ℂ g α β' := by
  refine ⟨fun ⟨K, hK, hrec⟩ ↦
      (isStablyRecoverableFinite_iff_exists_isHilbertFrame h A hg hK).mp hrec,
    fun hframe ↦ ?_⟩
  have hcard1 : 1 ≤ (finWindow N r 1).card := by rw [card_finWindow h 1]; omega
  exact ⟨1, hcard1, (isStablyRecoverableFinite_iff_exists_isHilbertFrame h A hg hcard1).mpr hframe⟩

end Theorem312

/-! ### 4. Theorem 3.16: Closed-subspace finite-time necessary condition -/

section Theorem314

/-- **Closed-subspace finite-time recovery necessary condition at fixed window size `K`**:
if `1 ∉ spectrum ℂ A`, `W` is a closed subspace of `H`, and `w ∈ W` is stably recoverable in `[2K]`
time steps, then `{P_W (I - A^*)⁻¹ g_j}` is a Hilbert frame for `W`. -/
theorem isHilbertFrame_starProjection_one_sub_adjoint_inv_of_finite {N r : ℕ}
    (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (h1 : (1 : ℂ) ∉ spectrum ℂ A) (W : Submodule ℂ H) [CompleteSpace W]
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) {K : ℕ}
    (hrec : IsStablyRecoverableFinite h A W hg K) :
    ∃ α' β' : ℝ, IsHilbertFrame ℂ
      (fun j : NonuniformIdx N r ↦
        W.orthogonalProjectionOnto
          ((spectrum.notMem_iff.mp h1).star.unit⁻¹.1 (g j)))
      α' β' := by
  obtain ⟨R, hR⟩ := hrec
  let hu := spectrum.notMem_iff.mp h1
  let hv := hu.star
  let u : (H →L[ℂ] H)ˣ := hu.unit
  let v : (H →L[ℂ] H)ˣ := hv.unit
  let invA : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ).1
  let invAdj : H →L[ℂ] H := (v⁻¹ : (H →L[ℂ] H)ˣ).1
  have hstar_u : star u = v := Units.ext (by rw [Units.coe_star, hu.unit_spec, hv.unit_spec])
  have hadj_inv : invA.adjoint = invAdj := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    change star (u⁻¹ : (H →L[ℂ] H)ˣ).1 = (v⁻¹ : (H →L[ℂ] H)ˣ).1
    rw [← Units.coe_star_inv, hstar_u]
  let f : NonuniformIdx N r → W := fun j ↦ W.orthogonalProjectionOnto (invAdj (g j))
  have hinner_eq : ∀ (j : NonuniformIdx N r) (w : W), ⟪f j, w⟫_ℂ = ⟪g j, invA w.1⟫_ℂ := by
    intro j w
    calc ⟪f j, w⟫_ℂ = ⟪invAdj (g j), w.1⟫_ℂ := W.inner_orthogonalProjectionOnto_eq_of_mem_right w _
      _ = ⟪invA.adjoint (g j), w.1⟫_ℂ := by rw [hadj_inv]
      _ = ⟪g j, invA w.1⟫_ℂ := invA.adjoint_inner_left w.1 (g j)
  have hBess : IsBesselFamily ℂ f (β * ‖invA‖ ^ 2) := by
    refine isBesselFamily_iff.mpr ⟨mul_nonneg hg.nonneg (sq_nonneg _), fun w ↦ ?_⟩
    simp_rw [hinner_eq]
    refine ⟨hg.summable (invA w.1), (hg.tsum_le (invA w.1)).trans ?_⟩
    have hnorm : ‖invA w.1‖ ^ 2 ≤ ‖invA‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((invA.le_opNorm w.1).trans_eq (by rw [Submodule.norm_coe])) 2
    calc β * ‖invA w.1‖ ^ 2 ≤ β * (‖invA‖ ^ 2 * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm hg.nonneg
      _ = β * ‖invA‖ ^ 2 * ‖w‖ ^ 2 := by ring
  let C : ℝ := ‖R‖ * ((finWindow N r K).card : ℝ) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ‖R‖ * ((finWindow N r K).card : ℝ) :=
      mul_nonneg (norm_nonneg R) (Nat.cast_nonneg _)
    linarith
  have hlow : ∀ w : W, C⁻¹ ^ 2 * ‖w‖ ^ 2 ≤ ∑' j : NonuniformIdx N r, ‖⟪f j, w⟫_ℂ‖ ^ 2 := by
    intro w
    let x0 : H := invA w.1
    have hx0 : (1 - A) x0 = w.1 := by
      have h1_u := congrArg (fun T : H →L[ℂ] H ↦ T x0) hu.unit_spec
      have h2_u : u.1 (invA w.1) = w.1 := by
        change (u.1 * (u⁻¹ : (H →L[ℂ] H)ˣ).1) w.1 = w.1
        simp
      have h3 : (algebraMap ℂ (H →L[ℂ] H) 1 - A) x0 = w.1 := h1_u.symm.trans h2_u
      simpa using h3
    have hrec_w := hR x0 x0 w
    have hnorm_data : ‖finiteDataCLM h A hg K (x0, x0, w.1)‖ =
        ((finWindow N r K).card : ℝ) * ‖hg.analysisCLM x0‖ := by
      rw [finiteRowSpace_norm_eq]
      have hrow : ∀ l : finWindow N r K,
          finiteDataCLM h A hg K (x0, x0, w.1) l = hg.analysisCLM x0 := fun l ↦ by
        rw [finiteDataCLM_apply_row, ← hx0, nonuniformState_fixed h A x0 l.1]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hnorm_w : ‖w‖ ≤ C * ‖hg.analysisCLM x0‖ := by
      calc ‖w‖ = ‖w.1‖ := (Submodule.norm_coe w).symm
        _ = ‖R (finiteDataCLM h A hg K (x0, x0, w.1))‖ := by rw [hrec_w]
        _ ≤ ‖R‖ * ‖finiteDataCLM h A hg K (x0, x0, w.1)‖ := R.le_opNorm _
        _ = (‖R‖ * ((finWindow N r K).card : ℝ)) * ‖hg.analysisCLM x0‖ := by
            rw [hnorm_data, mul_assoc]
        _ ≤ C * ‖hg.analysisCLM x0‖ := by gcongr; linarith
    have hinv_le : C⁻¹ * ‖w‖ ≤ ‖hg.analysisCLM x0‖ := (inv_mul_le_iff₀ hC_pos).mpr hnorm_w
    simp_rw [hinner_eq]
    rw [← hg.norm_analysisCLM_apply_sq x0]
    calc C⁻¹ ^ 2 * ‖w‖ ^ 2 = (C⁻¹ * ‖w‖) ^ 2 := by ring
      _ ≤ ‖hg.analysisCLM x0‖ ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
  have hBess' := hBess.mono (le_max_right (C⁻¹ ^ 2) (β * ‖invA‖ ^ 2))
  exact ⟨C⁻¹ ^ 2, max (C⁻¹ ^ 2) (β * ‖invA‖ ^ 2),
    isHilbertFrame_iff.mpr ⟨by positivity, le_max_left _ _,
      fun w ↦ ⟨hBess'.summable w, hlow w, hBess'.tsum_le w⟩⟩⟩

/-- **Closed-subspace finite-time recovery necessary condition**:
if `1 ∉ spectrum ℂ A`, `W` is a closed subspace of `H`, and `w ∈ W` is stably recoverable from
`finiteDataCLM h A hg K` for some `K` with `1 ≤ (finWindow N r K).card`, then
`{P_W (I - A^*)⁻¹ g_j}` is a Hilbert frame for `W`. -/
theorem isHilbertFrame_starProjection_one_sub_adjoint_inv {N r : ℕ}
    (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (h1 : (1 : ℂ) ∉ spectrum ℂ A) (W : Submodule ℂ H) [CompleteSpace W]
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β)
    (hrec : ∃ K : ℕ, 1 ≤ (finWindow N r K).card ∧ IsStablyRecoverableFinite h A W hg K) :
    ∃ α' β' : ℝ, IsHilbertFrame ℂ
      (fun j : NonuniformIdx N r ↦
        W.orthogonalProjectionOnto
          ((spectrum.notMem_iff.mp h1).star.unit⁻¹.1 (g j)))
      α' β' :=
  let ⟨_, _, hKrec⟩ := hrec
  isHilbertFrame_starProjection_one_sub_adjoint_inv_of_finite h A h1 W hg hKrec

end Theorem314

end Papers.arxiv_2501_16949
