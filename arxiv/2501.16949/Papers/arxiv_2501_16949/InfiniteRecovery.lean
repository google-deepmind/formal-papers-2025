module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruchi and Lalit Kumar Vashisht, "Frames for source recovery from non-uniform dynamical samples",
arXiv:2501.16949v1 (2025), https://arxiv.org/abs/2501.16949, DOI 10.1142/S0219691325500456.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2501_16949.GeneralizedSystem

/-!
# Source Recovery in Infinitely Many Non-Uniform Iterations

Formalization of the main infinite-time recovery theorems in Subsection 3.4 of
Ruchi and Lalit Kumar Vashisht, *Frames for source recovery from non-uniform dynamical samples*
(`arXiv:2501.16949v1`):

1. **Theorem 3.19**: Characterization of stable infinite-time source recovery
   for generalized non-uniform discrete dynamical systems `(H, W, F, S)`:
   `IsStablyRecoverableInfinite E hg` holds if and only if `{S^* g_j}` is a Hilbert frame for `W`.
2. **Theorem 3.21**: Characterization of stable infinite-time source recovery
   for linear non-uniform systems `nonuniformState A x0 xNeg2 w.1` under `spectralRadius ℂ A < 1`:
   recovery holds in `strongRowConvSubmodule` if and only if `{P_W (I - A^*)⁻¹ g_j}` is a Hilbert
   frame for `W`.

## Main declarations

- Generalized infinite-time recovery (Theorem 3.19):
  `isStablyRecoverableInfinite_iff_exists_isHilbertFrame_adjoint`.
- Contractive linear infinite-time recovery (Theorem 3.21):
  `bddAbove_norm_nonuniformState`, `nonuniformStateStrongData`,
  `nonuniformStateStrongData_eq_linearEvolution`, `IsStablyRecoverableLinearInfinite`,
  `isStablyRecoverableLinearInfinite_def`, `isStablyRecoverableLinearInfinite_iff`,
  `isStablyRecoverableLinearInfinite_iff_isStablyRecoverableInfinite`,
  `isStablyRecoverableInfinite_linearEvolution_iff`,
  `isStablyRecoverableLinearInfinite_iff_exists_isHilbertFrame`.

## Source correspondence

From `main.tex` (`arXiv:2501.16949v1`, Subsection 3.4):

- Theorem 3.19 (ll. 1301–1371):
  `isStablyRecoverableInfinite_iff_exists_isHilbertFrame_adjoint` (strictly generalizes the paper
  statement by omitting the unused linearity hypothesis on `F` and positivity `0 < β`).
- Theorem 3.21 (ll. 1412–1470): `IsStablyRecoverableLinearInfinite`,
  `isStablyRecoverableInfinite_linearEvolution_iff`,
  `isStablyRecoverableLinearInfinite_iff_exists_isHilbertFrame`.

## Formalization Notes

See `README.md#formalization-notes` and `InfiniteExamples.lean` for the intermediate
proof inequality at `main.tex:1464–1467` in Theorem 3.21 (repaired via
`isUnit_one_sub_of_spectralRadius_lt_one`).
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_16949

/-! ### 1. Theorem 3.19: Generalized infinite-time recovery -/

section Theorem317

private lemma isStablyRecoverableInfinite_analysisCLM_eq {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {g : ι → H} {β₁ β₂ : ℝ}
    (hg₁ : IsBesselFamily ℂ g β₁) (hg₂ : IsBesselFamily ℂ g β₂) :
    hg₁.analysisCLM = hg₂.analysisCLM := by
  ext x j
  simp [IsBesselFamily.analysisCLM_apply]

/-- **Characterization of stable infinite-time source recovery for generalized systems**:
for any `GeneralizedEvolution` `E = (H, W, F, S)` and Bessel family `{g_j}` in `H`, every source
`w ∈ W` is stably recoverable in infinitely many iterations (`IsStablyRecoverableInfinite E hg`)
if and only if `{S^* g_j}` is a Hilbert frame for `W`. -/
theorem isStablyRecoverableInfinite_iff_exists_isHilbertFrame_adjoint {N r : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {W : Submodule ℂ H} [CompleteSpace W] (E : GeneralizedEvolution N r H W)
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) :
    IsStablyRecoverableInfinite E hg ↔
      ∃ α β' : ℝ, IsHilbertFrame ℂ (fun j : NonuniformIdx N r ↦ E.stationaryOp.adjoint (g j))
        α β' := by
  have hBessAdj : IsBesselFamily ℂ (fun j : NonuniformIdx N r ↦ E.stationaryOp.adjoint (g j))
      (β * ‖E.stationaryOp‖ ^ 2) := adjoint_comp_isBesselFamily hg E.stationaryOp
  constructor
  · rintro ⟨R, hR⟩
    let C : ℝ := ‖R‖ + 1
    have hC_pos : 0 < C := by linarith [norm_nonneg R]
    have hlow : ∀ w : W, C⁻¹ ^ 2 * ‖w‖ ^ 2 ≤
        ∑' j : NonuniformIdx N r, ‖⟪E.stationaryOp.adjoint (g j), w⟫_ℂ‖ ^ 2 := by
      intro w
      obtain ⟨p, ⟨hconst, hstat⟩, _⟩ := E.stationary_unique w
      have hp_eq : (1 / 2 : ℂ) • (p.1 + p.2) = E.stationaryOp w := hstat.symm
      have hdata_const : E.strongData hg p.1 p.2 w =
          ⟨constRowOp (hg.analysisCLM (E.stationaryOp w)),
            constRowOp_mem_strongRowConvSubmodule _⟩ := by
        apply Subtype.ext
        ext x l
        change ((E.dataOp hg p.1 p.2 w) x) l =
          (constRowOp (hg.analysisCLM (E.stationaryOp w)) x) l
        rw [GeneralizedEvolution.dataOp_def, dataMatrixOfSeq_def, boundedRowOpOfRows_apply,
          constRowOp_apply]
        congr 1
        funext j
        congr 1
        have htraj : E.traj p.1 p.2 w l = E.stationaryOp w := (hconst l).trans hp_eq
        change (hg.analysisCLM (E.traj p.1 p.2 w l)) j = (hg.analysisCLM (E.stationaryOp w)) j
        rw [htraj]
      have hnorm_data : ‖E.strongData hg p.1 p.2 w‖ = ‖hg.analysisCLM (E.stationaryOp w)‖ := by
        change ‖(E.strongData hg p.1 p.2 w :
          lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ]
            lp (fun _ : NonuniformIdx N r ↦ ℂ) ⊤)‖ = _
        rw [hdata_const]
        exact norm_constRowOp _
      have hrec := hR p.1 p.2 w
      have hnorm_w : ‖w‖ ≤ C * ‖hg.analysisCLM (E.stationaryOp w)‖ := by
        calc ‖w‖ = ‖w.1‖ := (Submodule.norm_coe w).symm
          _ = ‖R (E.strongData hg p.1 p.2 w)‖ := by rw [hrec]
          _ ≤ ‖R‖ * ‖E.strongData hg p.1 p.2 w‖ := R.le_opNorm _
          _ = ‖R‖ * ‖hg.analysisCLM (E.stationaryOp w)‖ := by rw [hnorm_data]
          _ ≤ C * ‖hg.analysisCLM (E.stationaryOp w)‖ := by gcongr; linarith
      have hinv_le : C⁻¹ * ‖w‖ ≤ ‖hg.analysisCLM (E.stationaryOp w)‖ :=
        (inv_mul_le_iff₀ hC_pos).mpr hnorm_w
      have hinner : ∀ j : NonuniformIdx N r,
          ⟪E.stationaryOp.adjoint (g j), w⟫_ℂ = ⟪g j, E.stationaryOp w⟫_ℂ := fun j ↦
        E.stationaryOp.adjoint_inner_left w (g j)
      simp_rw [hinner]
      rw [← hg.norm_analysisCLM_apply_sq (E.stationaryOp w)]
      calc C⁻¹ ^ 2 * ‖w‖ ^ 2 = (C⁻¹ * ‖w‖) ^ 2 := by ring
        _ ≤ ‖hg.analysisCLM (E.stationaryOp w)‖ ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
    let B' := max (C⁻¹ ^ 2) (β * ‖E.stationaryOp‖ ^ 2)
    have hBess' := hBessAdj.mono (le_max_right (C⁻¹ ^ 2) (β * ‖E.stationaryOp‖ ^ 2))
    exact ⟨C⁻¹ ^ 2, B',
      isHilbertFrame_iff.mpr ⟨by positivity, le_max_left _ _,
        fun w ↦ ⟨hBess'.summable w, hlow w, hBess'.tsum_le w⟩⟩⟩
  · rintro ⟨α, β', hf⟩
    let hg_dual := hf.isHilbertFrame_dualFamily.isBesselFamily
    let R_W : ↥(strongRowConvSubmodule (NonuniformIdx N r)) →L[ℂ] W := limitSynthesisCLM hg_dual
    let R : ↥(strongRowConvSubmodule (NonuniformIdx N r)) →L[ℂ] H := W.subtypeL.comp R_W
    refine ⟨R, fun x0 xNeg2 w ↦ ?_⟩
    dsimp only [R]
    rw [ContinuousLinearMap.comp_apply]
    change (R_W (E.strongData hg x0 xNeg2 w) : H) = w.1
    congr 1
    dsimp only [R_W]
    rw [limitSynthesisCLM_apply, GeneralizedEvolution.rowLimitCLM_strongData]
    have hana : hg.analysisCLM (E.stationaryOp w) = hBessAdj.analysisCLM w := by
      ext j
      rw [IsBesselFamily.analysisCLM_apply, IsBesselFamily.analysisCLM_apply,
        E.stationaryOp.adjoint_inner_left w (g j)]
    rw [hana, isStablyRecoverableInfinite_analysisCLM_eq hBessAdj hf.isBesselFamily,
      hf.dualFamily_synthesisCLM_analysisCLM w]

end Theorem317

/-! ### 2. Theorem 3.21: Linear infinite-time recovery (`ρ(A) < 1`) -/

section Theorem319

/-- Norm boundedness of `nonuniformState A x0 xNeg2 w` when `spectralRadius ℂ A < 1`. -/
lemma bddAbove_norm_nonuniformState {N r : ℕ} (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hρ : spectralRadius ℂ A < 1) (x0 xNeg2 w : H) :
    BddAbove (Set.range fun l : NonuniformIdx N r ↦
      ‖nonuniformState (N := N) (r := r) A x0 xNeg2 w l‖) := by
  classical
  let s := ((isUnit_one_sub_of_spectralRadius_lt_one hρ).unit⁻¹ : (H →L[ℂ] H)ˣ).1 w
  have ht := tendsto_nonuniformState_of_spectralRadius_lt_one h hρ x0 xNeg2 w
  have hev : ∀ᶠ l in cofinite, ‖nonuniformState (N := N) (r := r) A x0 xNeg2 w l - s‖ < 1 := by
    have hb := ht (Metric.ball_mem_nhds s zero_lt_one)
    filter_upwards [hb] with l hl
    simpa [Metric.mem_ball, dist_eq_norm] using hl
  have hfin : {l : NonuniformIdx N r |
      ¬ ‖nonuniformState (N := N) (r := r) A x0 xNeg2 w l - s‖ < 1}.Finite := by
    simpa only [Filter.eventually_cofinite, Classical.not_not] using hev
  let F : Finset (NonuniformIdx N r) := hfin.toFinset
  refine ⟨‖s‖ + 1 + ∑ l ∈ F, ‖nonuniformState (N := N) (r := r) A x0 xNeg2 w l‖, ?_⟩
  rintro _ ⟨l, rfl⟩
  have hsum_nn : 0 ≤ ∑ j ∈ F, ‖nonuniformState (N := N) (r := r) A x0 xNeg2 w j‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  by_cases hl : l ∈ F
  · have hle : ‖nonuniformState (N := N) (r := r) A x0 xNeg2 w l‖ ≤
        ∑ j ∈ F, ‖nonuniformState (N := N) (r := r) A x0 xNeg2 w j‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hl
    linarith [norm_nonneg s]
  · have hlt : ‖nonuniformState (N := N) (r := r) A x0 xNeg2 w l - s‖ < 1 := by
      by_contra hnot
      exact hl (hfin.mem_toFinset.mpr hnot)
    have htri : ‖nonuniformState (N := N) (r := r) A x0 xNeg2 w l‖ ≤
        ‖nonuniformState (N := N) (r := r) A x0 xNeg2 w l - s‖ + ‖s‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (nonuniformState (N := N) (r := r) A x0 xNeg2 w l - s) s
    linarith

/-- Doubly infinite data matrix `D(x0, xNeg2, w)` for the linear system `nonuniformState A x0
xNeg2 w` when `spectralRadius ℂ A < 1`, packaged in `strongRowConvSubmodule (NonuniformIdx N r)`.
-/
@[expose, nolint defsWithUnderscore]
def nonuniformStateStrongData {N r : ℕ} (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hρ : spectralRadius ℂ A < 1) {g : NonuniformIdx N r → H} {β : ℝ}
    (hg : IsBesselFamily ℂ g β) (x0 xNeg2 w : H) :
    ↥(strongRowConvSubmodule (NonuniformIdx N r)) :=
  ⟨dataMatrixOfSeq hg (nonuniformState A x0 xNeg2 w)
      (bddAbove_norm_nonuniformState h hρ x0 xNeg2 w),
    dataMatrixOfSeq_mem_strongRowConvSubmodule hg (nonuniformState A x0 xNeg2 w)
      (bddAbove_norm_nonuniformState h hρ x0 xNeg2 w)
      (tendsto_nonuniformState_of_spectralRadius_lt_one h hρ x0 xNeg2 w)⟩

/-- Definitional coercion formula for `nonuniformStateStrongData`. -/
theorem nonuniformStateStrongData_def {N r : ℕ} (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hρ : spectralRadius ℂ A < 1) {g : NonuniformIdx N r → H} {β : ℝ}
    (hg : IsBesselFamily ℂ g β) (x0 xNeg2 w : H) :
    (nonuniformStateStrongData h hρ hg x0 xNeg2 w :
      lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ] lp (fun _ : NonuniformIdx N r ↦ ℂ) ⊤) =
      dataMatrixOfSeq hg (nonuniformState A x0 xNeg2 w)
        (bddAbove_norm_nonuniformState h hρ x0 xNeg2 w) := rfl

/-- Agreement between `nonuniformStateStrongData` and `(linearEvolution h hρ W).strongData`. -/
theorem nonuniformStateStrongData_eq_linearEvolution {N r : ℕ} (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hρ : spectralRadius ℂ A < 1) (W : Submodule ℂ H) [CompleteSpace W]
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) (x0 xNeg2 : H) (w : W) :
    nonuniformStateStrongData h hρ hg x0 xNeg2 w.1 =
      (linearEvolution h hρ W).strongData hg x0 xNeg2 w := by
  apply Subtype.ext
  ext x l
  change ((nonuniformStateStrongData h hρ hg x0 xNeg2 w.1 :
    lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ] lp (fun _ : NonuniformIdx N r ↦ ℂ) ⊤) x) l =
    (((linearEvolution h hρ W).strongData hg x0 xNeg2 w :
    lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ] lp (fun _ : NonuniformIdx N r ↦ ℂ) ⊤) x) l
  rw [nonuniformStateStrongData_def, GeneralizedEvolution.strongData_def,
    GeneralizedEvolution.dataOp_def, dataMatrixOfSeq_def, dataMatrixOfSeq_def,
    boundedRowOpOfRows_apply, boundedRowOpOfRows_apply]
  congr 1
  funext j
  congr 1
  change (hg.analysisCLM (nonuniformState A x0 xNeg2 w.1 l)) j =
    (hg.analysisCLM ((linearEvolution h hρ W).traj x0 xNeg2 w l)) j
  rw [linearEvolution_traj h]

/-- Stable infinite-time source recovery for the linear non-uniform discrete dynamical system
with `spectralRadius ℂ A < 1`. -/
@[expose, nolint defsWithUnderscore]
def IsStablyRecoverableLinearInfinite {N r : ℕ} (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hρ : spectralRadius ℂ A < 1) (W : Submodule ℂ H)
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) : Prop :=
  ∃ R : ↥(strongRowConvSubmodule (NonuniformIdx N r)) →L[ℂ] H,
    ∀ (x0 xNeg2 : H) (w : W), R (nonuniformStateStrongData h hρ hg x0 xNeg2 w.1) = w.1

/-- Definitional formula for `IsStablyRecoverableLinearInfinite`. -/
theorem isStablyRecoverableLinearInfinite_def {N r : ℕ} (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hρ : spectralRadius ℂ A < 1) (W : Submodule ℂ H)
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) :
    IsStablyRecoverableLinearInfinite h hρ W hg =
      (∃ R : ↥(strongRowConvSubmodule (NonuniformIdx N r)) →L[ℂ] H,
        ∀ (x0 xNeg2 : H) (w : W),
          R (nonuniformStateStrongData h hρ hg x0 xNeg2 w.1) = w.1) := rfl

/-- Characterization of `IsStablyRecoverableLinearInfinite`. -/
@[simp, grind =] theorem isStablyRecoverableLinearInfinite_iff {N r : ℕ}
    (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hρ : spectralRadius ℂ A < 1) (W : Submodule ℂ H)
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) :
    IsStablyRecoverableLinearInfinite h hρ W hg ↔
      ∃ R : ↥(strongRowConvSubmodule (NonuniformIdx N r)) →L[ℂ] H,
        ∀ (x0 xNeg2 : H) (w : W),
          R (nonuniformStateStrongData h hρ hg x0 xNeg2 w.1) = w.1 := Iff.rfl

/-- Equivalence between direct linear-system infinite-time recovery and
`IsStablyRecoverableInfinite (linearEvolution h hρ W) hg`. -/
theorem isStablyRecoverableLinearInfinite_iff_isStablyRecoverableInfinite {N r : ℕ}
    (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hρ : spectralRadius ℂ A < 1) (W : Submodule ℂ H) [CompleteSpace W]
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) :
    IsStablyRecoverableLinearInfinite h hρ W hg ↔
      IsStablyRecoverableInfinite (linearEvolution h hρ W) hg := by
  simp only [isStablyRecoverableLinearInfinite_iff, isStablyRecoverableInfinite_iff,
    nonuniformStateStrongData_eq_linearEvolution]

/-- **Characterization of stable infinite-time recovery for `linearEvolution h hρ W`**:
when `spectralRadius ℂ A < 1`, `IsStablyRecoverableInfinite (linearEvolution h hρ W) hg` holds
if and only if `{P_W (I - A^*)⁻¹ g_j}` is a Hilbert frame for `W`. -/
theorem isStablyRecoverableInfinite_linearEvolution_iff {N r : ℕ} (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hρ : spectralRadius ℂ A < 1) (W : Submodule ℂ H) [CompleteSpace W]
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) :
    IsStablyRecoverableInfinite (linearEvolution h hρ W) hg ↔
      ∃ α' β' : ℝ, IsHilbertFrame ℂ
        (fun j : NonuniformIdx N r ↦
          W.orthogonalProjectionOnto
            (((isUnit_one_sub_adjoint_of_spectralRadius_lt_one hρ).unit⁻¹ :
              (H →L[ℂ] H)ˣ).1 (g j)))
        α' β' := by
  rw [isStablyRecoverableInfinite_iff_exists_isHilbertFrame_adjoint (linearEvolution h hρ W) hg]
  have heq : (fun j : NonuniformIdx N r ↦ (linearEvolution h hρ W).stationaryOp.adjoint (g j)) =
      fun j : NonuniformIdx N r ↦
        W.orthogonalProjectionOnto
          (((isUnit_one_sub_adjoint_of_spectralRadius_lt_one hρ).unit⁻¹ :
            (H →L[ℂ] H)ˣ).1 (g j)) := by
    funext j
    apply Subtype.ext
    rw [linearEvolution_stationaryOp_adjoint_eq h hρ W (g j),
      Submodule.coe_orthogonalProjectionOnto_apply]
  rw [heq]

/-- **Characterization of stable infinite-time recovery for linear systems with `ρ(A) < 1`**:
directly in terms of `nonuniformStateStrongData`, `w ∈ W` is stably recoverable in infinitely many
iterations if and only if `{P_W (I - A^*)⁻¹ g_j}` is a Hilbert frame for `W`. -/
theorem isStablyRecoverableLinearInfinite_iff_exists_isHilbertFrame {N r : ℕ}
    (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hρ : spectralRadius ℂ A < 1) (W : Submodule ℂ H) [CompleteSpace W]
    {g : NonuniformIdx N r → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) :
    IsStablyRecoverableLinearInfinite h hρ W hg ↔
      ∃ α' β' : ℝ, IsHilbertFrame ℂ
        (fun j : NonuniformIdx N r ↦
          W.orthogonalProjectionOnto
            (((isUnit_one_sub_adjoint_of_spectralRadius_lt_one hρ).unit⁻¹ :
              (H →L[ℂ] H)ˣ).1 (g j)))
        α' β' :=
  (isStablyRecoverableLinearInfinite_iff_isStablyRecoverableInfinite h hρ W hg).trans
    (isStablyRecoverableInfinite_linearEvolution_iff h hρ W hg)

end Theorem319

end Papers.arxiv_2501_16949
