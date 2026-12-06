module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruchi and Lalit Kumar Vashisht, "Frames for source recovery from non-uniform dynamical samples",
arXiv:2501.16949v1 (2025), https://arxiv.org/abs/2501.16949, DOI 10.1142/S0219691325500456.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2501_16949.Frames
public import Papers.arxiv_2501_16949.MeasurementSpace
public import Papers.arxiv_2501_16949.Spectrum

/-!
# Strong Row-Convergent Measurement Space and Limit Synthesis

Formalization of `\mathcal{B}^s(\ell^2(\iota), \ell^\infty(\iota))` (`strongRowConvSubmodule`,
Definition 3.4), the continuous row-limit operator `rowLimitCLM`, fixed-`H` and universal
Bessel-sequence characterizations of strong row convergence (Remark 3.7 and
Lemma 3.8), closedness and completeness (Corollary 3.9), sharp
operator norm of the limit-synthesis operator (Theorem 3.10), and the canonical
orthonormal basis example on `ℓ²` (Example 3.11, `main.tex:484–514`).

## Main declarations

- `Papers.arxiv_2501_16949.strongRowConvSubmodule`,
  `Papers.arxiv_2501_16949.mem_strongRowConvSubmodule_iff_tendsto_abs`,
  `Papers.arxiv_2501_16949.constRowOp_mem_strongRowConvSubmodule`,
  `Papers.arxiv_2501_16949.rowLimitCLM`, `Papers.arxiv_2501_16949.opNorm_rowLimitCLM_eq_one`.
- `Papers.arxiv_2501_16949.tsum_opMatrixEntry_smul_eq_synthesisCLM`,
  `Papers.arxiv_2501_16949.mem_strongRowConvSubmodule_iff_forall_bessel_of_not_finiteDimensional`,
  `Papers.arxiv_2501_16949.mem_strongRowConvSubmodule_iff_forall_bessel_abs`,
  `Papers.arxiv_2501_16949.mem_strongRowConvSubmodule_iff_forall_bessel`,
  `Papers.arxiv_2501_16949.isClosed_strongRowConvSubmodule`,
  `Papers.arxiv_2501_16949.instCompleteSpaceStrongRowConvSubmodule`.
- `Papers.arxiv_2501_16949.limitSynthesisCLM`,
  `Papers.arxiv_2501_16949.tendsto_tsum_opMatrixEntry_smul_limitSynthesisCLM`,
  `Papers.arxiv_2501_16949.tendsto_tsum_opMatrixEntry_smul_limitSynthesisCLM_abs`,
  `Papers.arxiv_2501_16949.norm_limitSynthesisCLM_eq_sqrt`,
  `Papers.arxiv_2501_16949.IsOptimalBesselBound.norm_limitSynthesisCLM_eq_sqrt`.
- `Papers.arxiv_2501_16949.stdBasis_orthonormal`,
  `Papers.arxiv_2501_16949.stdBasis_isBesselFamily`,
  `Papers.arxiv_2501_16949.stdBasis_isParsevalFrame`,
  `Papers.arxiv_2501_16949.stdBasis_optimal_bessel`,
  `Papers.arxiv_2501_16949.limitSynthesisCLM_stdBasis_eq_rowLimitCLM`,
  `Papers.arxiv_2501_16949.norm_limitSynthesisCLM_stdBasis`.

## Source correspondence

From `main.tex` (`arXiv:2501.16949v1`, Section 3):

- Definition 3.4 (`\mathcal{B}^s`, Section 3, ll. 201–205): `strongRowConvSubmodule`,
  `mem_strongRowConvSubmodule_iff_tendsto_abs`.
- Remark 3.7 & Lemma 3.8 (Subsection 3.2, ll. 325–378):
  `tsum_opMatrixEntry_smul_eq_synthesisCLM`,
  `mem_strongRowConvSubmodule_iff_forall_bessel_of_not_finiteDimensional`,
  `mem_strongRowConvSubmodule_iff_forall_bessel_abs`,
  `mem_strongRowConvSubmodule_iff_forall_bessel`.
- Corollary 3.9 (Subsection 3.2, ll. 381–420): `isClosed_strongRowConvSubmodule`,
  `instCompleteSpaceStrongRowConvSubmodule`.
- Theorem 3.10 (Subsection 3.2, ll. 426–481): `limitSynthesisCLM`,
  `tendsto_tsum_opMatrixEntry_smul_limitSynthesisCLM`,
  `tendsto_tsum_opMatrixEntry_smul_limitSynthesisCLM_abs`, `norm_limitSynthesisCLM_le`,
  `norm_limitSynthesisCLM_eq_sqrt`, `IsOptimalBesselBound.norm_limitSynthesisCLM_eq_sqrt`.
- Example 3.11 (unlabelled, Subsection 3.2, ll. 484–514): `stdBasis_orthonormal`,
  `stdBasis_isBesselFamily`, `stdBasis_isParsevalFrame`, `stdBasis_optimal_bessel`,
  `limitSynthesisCLM_stdBasis_eq_rowLimitCLM`, `norm_limitSynthesisCLM_stdBasis`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2501_16949

/-! ### Strong row-convergent space `\mathcal{B}^s(\ell^2(\iota), \ell^\infty(\iota))` -/

section StrongRowConvSpace

variable {ι : Type*}

private lemma summable_norm_sq_lp {α : Type*} (c : lp (fun _ : α ↦ ℂ) 2) :
    Summable (fun i : α ↦ ‖c i‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  simpa [h2, Real.rpow_two] using (lp.memℓp c).summable (by rw [h2]; positivity)

private lemma tsum_norm_sq_lp {α : Type*} (c : lp (fun _ : α ↦ ℂ) 2) :
    (∑' i : α, ‖c i‖ ^ 2) = ‖c‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
  rw [h2] at hn
  simpa [Real.rpow_two] using hn.symm

private lemma norm_le_of_forall_sum_sq_le_local {α : Type*} (c : lp (fun _ : α ↦ ℂ) 2) {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ s : Finset α, ∑ i ∈ s, ‖c i‖ ^ 2 ≤ C ^ 2) : ‖c‖ ≤ C := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine lp.norm_le_of_forall_sum_le (by rw [h2]; positivity) hC fun s ↦ ?_
  rw [h2]; simp_rw [Real.rpow_two]
  exact hc s

variable (ι) in
/-- Submodule `\mathcal{B}^s(\ell^2(\iota), \ell^\infty(\iota))` of operators whose rows
converge in `ℓ²(ι, ℂ)` along `Filter.cofinite`. -/
@[nolint defsWithUnderscore]
def strongRowConvSubmodule :
    Submodule ℂ (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) where
  carrier := {T | ∃ z : lp (fun _ : ι ↦ ℂ) 2, Tendsto (opRow T) cofinite (𝓝 z)}
  zero_mem' := ⟨0, by
    rw [show (opRow (0 : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤)) = fun _ ↦ 0 from
      funext opRow_zero]
    exact tendsto_const_nhds⟩
  add_mem' := fun ⟨zT, hzT⟩ ⟨zS, hzS⟩ ↦
    ⟨zT + zS, (hzT.add hzS).congr fun i ↦ (opRow_add _ _ i).symm⟩
  smul_mem' := fun c _ ⟨zT, hzT⟩ ↦
    ⟨c • zT, (hzT.const_smul c).congr fun i ↦ (opRow_smul c _ i).symm⟩

/-- Definitional carrier formula for `strongRowConvSubmodule`. -/
theorem strongRowConvSubmodule_def :
    (strongRowConvSubmodule ι :
        Set (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤)) =
      {T | ∃ z : lp (fun _ : ι ↦ ℂ) 2, Tendsto (opRow T) cofinite (𝓝 z)} := by rfl

/-- Membership characterization for `strongRowConvSubmodule`. -/
@[simp, grind =]
theorem mem_strongRowConvSubmodule_iff
    {T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤} :
    T ∈ strongRowConvSubmodule ι ↔
      ∃ z : lp (fun _ : ι ↦ ℂ) 2, Tendsto (opRow T) cofinite (𝓝 z) := Iff.rfl

/-- Over `NonuniformIdx N r`, `T ∈ strongRowConvSubmodule` iff its rows converge in `ℓ²` along
`|λ| → ∞`. -/
theorem mem_strongRowConvSubmodule_iff_tendsto_abs {N r : ℕ} (h : IsNonuniformParam N r)
    {T : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ] lp (fun _ : NonuniformIdx N r ↦ ℂ) ⊤} :
    T ∈ strongRowConvSubmodule (NonuniformIdx N r) ↔
      ∃ z : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2,
        Tendsto (opRow T) (comap (fun x : NonuniformIdx N r ↦ |(x : ℝ)|) atTop) (𝓝 z) := by
  rw [comap_abs_eq_cofinite h, mem_strongRowConvSubmodule_iff]

/-- Every constant-row operator `constRowOp z` belongs to `strongRowConvSubmodule ι`. -/
theorem constRowOp_mem_strongRowConvSubmodule (z : lp (fun _ : ι ↦ ℂ) 2) :
    constRowOp z ∈ strongRowConvSubmodule ι :=
  ⟨z, by
    rw [show opRow (constRowOp z) = fun _ ↦ z from funext (opRow_constRowOp z)]
    exact tendsto_const_nhds⟩

section RowLimitCLM

variable (ι) [Infinite ι]

/-- Continuous linear map sending `T ∈ strongRowConvSubmodule ι` to its `cofinite` row limit in
`ℓ²(ι, ℂ)`. -/
@[nolint defsWithUnderscore]
def rowLimitCLM : ↥(strongRowConvSubmodule ι) →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ Classical.choose (mem_strongRowConvSubmodule_iff.mp T.2)
      map_add' := fun T S ↦ by
        have hT := Classical.choose_spec (mem_strongRowConvSubmodule_iff.mp T.2)
        have hS := Classical.choose_spec (mem_strongRowConvSubmodule_iff.mp S.2)
        have hTS := Classical.choose_spec (mem_strongRowConvSubmodule_iff.mp (T + S).2)
        exact tendsto_nhds_unique hTS
          ((hT.add hS).congr fun i ↦ (opRow_add T.1 S.1 i).symm)
      map_smul' := fun c T ↦ by
        have hT := Classical.choose_spec (mem_strongRowConvSubmodule_iff.mp T.2)
        have hcT := Classical.choose_spec (mem_strongRowConvSubmodule_iff.mp (c • T).2)
        exact tendsto_nhds_unique hcT
          ((hT.const_smul c).congr fun i ↦ (opRow_smul c T.1 i).symm) }
    1
    (fun T ↦ by
      rw [one_mul]
      have hT := Classical.choose_spec (mem_strongRowConvSubmodule_iff.mp T.2)
      exact le_of_tendsto hT.norm (Eventually.of_forall fun i ↦ norm_opRow_le T.1 i))

variable {ι}

/-- Definitional characterization of `rowLimitCLM`. -/
theorem rowLimitCLM_def (T : ↥(strongRowConvSubmodule ι)) :
    rowLimitCLM ι T = Classical.choose (mem_strongRowConvSubmodule_iff.mp T.2) := by rfl

/-- The rows of `T` converge in `ℓ²(ι, ℂ)` along `cofinite` to `rowLimitCLM ι T`. -/
theorem tendsto_opRow_rowLimitCLM (T : ↥(strongRowConvSubmodule ι)) :
    Tendsto (opRow T.1) cofinite (𝓝 (rowLimitCLM ι T)) :=
  Classical.choose_spec (mem_strongRowConvSubmodule_iff.mp T.2)

/-- Uniqueness characterization: any `cofinite` row limit of `T` equals `rowLimitCLM ι T`. -/
theorem rowLimitCLM_eq_of_tendsto {T : ↥(strongRowConvSubmodule ι)} {z : lp (fun _ : ι ↦ ℂ) 2}
    (hz : Tendsto (opRow T.1) cofinite (𝓝 z)) : rowLimitCLM ι T = z :=
  tendsto_nhds_unique (tendsto_opRow_rowLimitCLM T) hz

/-- Operator norm bound `‖rowLimitCLM ι‖ ≤ 1`. -/
theorem norm_rowLimitCLM_le : ‖rowLimitCLM ι‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise norm bound `‖rowLimitCLM ι T‖ ≤ ‖T‖`. -/
theorem norm_rowLimitCLM_apply_le (T : ↥(strongRowConvSubmodule ι)) : ‖rowLimitCLM ι T‖ ≤ ‖T‖ :=
  ((rowLimitCLM ι).le_opNorm T).trans (mul_le_of_le_one_left (norm_nonneg T) norm_rowLimitCLM_le)

/-- The row limit of `constRowOp z` equals `z`. -/
@[simp, grind =] theorem rowLimitCLM_constRowOp (z : lp (fun _ : ι ↦ ℂ) 2) :
    rowLimitCLM ι ⟨constRowOp z, constRowOp_mem_strongRowConvSubmodule z⟩ = z :=
  rowLimitCLM_eq_of_tendsto (by
    rw [show opRow (constRowOp z) = fun _ ↦ z from funext (opRow_constRowOp z)]
    exact tendsto_const_nhds)

/-- Exact operator norm identity `‖rowLimitCLM ι‖ = 1`. -/
theorem opNorm_rowLimitCLM_eq_one : ‖rowLimitCLM ι‖ = 1 := by
  refine le_antisymm norm_rowLimitCLM_le ?_
  classical
  let z : lp (fun _ : ι ↦ ℂ) 2 := lp.single 2 (Classical.arbitrary ι) (1 : ℂ)
  let Tz : ↥(strongRowConvSubmodule ι) := ⟨constRowOp z, constRowOp_mem_strongRowConvSubmodule z⟩
  have hz_norm : ‖z‖ = 1 := by simp [z, lp.norm_single]
  have hTz_norm : ‖Tz‖ = 1 := by change ‖constRowOp z‖ = 1; rw [norm_constRowOp, hz_norm]
  calc (1 : ℝ) = ‖rowLimitCLM ι Tz‖ := by rw [rowLimitCLM_constRowOp, hz_norm]
    _ ≤ ‖rowLimitCLM ι‖ * ‖Tz‖ := (rowLimitCLM ι).le_opNorm Tz
    _ = ‖rowLimitCLM ι‖ := by rw [hTz_norm, mul_one]

end RowLimitCLM

section BesselCharacterization

/-- Unconditional Bessel synthesis identity
`∑' j, opMatrixEntry T i j • g j = hg.synthesisCLM (opRow T i)`. -/
theorem tsum_opMatrixEntry_smul_eq_synthesisCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {g : ι → H} {β : ℝ} (hg : IsBesselFamily ℂ g β)
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) (i : ι) :
    ∑' j, opMatrixEntry T i j • g j = hg.synthesisCLM (opRow T i) := by
  simp_rw [← opRow_apply T i]
  exact (hg.hasSum_synthesisCLM (opRow T i)).tsum_eq

private lemma tendsto_tsum_opMatrixEntry_smul_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {g : ι → H} {β : ℝ} (hg : IsBesselFamily ℂ g β)
    {T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤}
    (hT : T ∈ strongRowConvSubmodule ι) :
    ∃ h : H, Tendsto (fun i ↦ ∑' j, opMatrixEntry T i j • g j) cofinite (𝓝 h) := by
  obtain ⟨z, hz⟩ := mem_strongRowConvSubmodule_iff.mp hT
  refine ⟨hg.synthesisCLM z, ?_⟩
  simp_rw [tsum_opMatrixEntry_smul_eq_synthesisCLM hg T]
  exact (hg.synthesisCLM.continuous.tendsto z).comp hz

private lemma countable_support_lp (c : lp (fun _ : ι ↦ ℂ) 2) :
    (Function.support (c : ι → ℂ)).Countable := by
  have hsupp : Function.support (c : ι → ℂ) = Function.support (fun j : ι ↦ ‖c j‖ ^ 2) := by
    ext j; simp
  rw [hsupp]
  exact (summable_norm_sq_lp c).countable_support

private lemma sum_norm_sq_filter_emb_le {α : Type*} (S : Set ι) (f : ι → ℝ)
    (F : Finset ι) (emb : S ↪ α) (x : α → ℂ)
    (hx : Summable (fun a ↦ ‖x a‖ ^ 2)) (hval : ∀ j : ι, (hj : j ∈ S) → f j = ‖x (emb ⟨j, hj⟩)‖ ^ 2)
    (hzero : ∀ j : ι, j ∉ S → f j = 0) :
    ∑ j ∈ F, f j ≤ ∑' a, ‖x a‖ ^ 2 := by
  classical
  let FS := F.filter (· ∈ S)
  have hF_eq : ∑ j ∈ F, f j = ∑ j ∈ FS, f j :=
    (Finset.sum_filter_of_ne (p := (· ∈ S)) fun j _ hjf ↦
      by_contra fun hjS ↦ hjf (hzero j hjS)).symm
  let embF : {j // j ∈ FS} ↪ α :=
    ⟨fun j ↦ emb ⟨j.1, (Finset.mem_filter.mp j.2).2⟩, fun a b hab ↦
      Subtype.ext (congrArg (Subtype.val : S → ι) (emb.injective hab))⟩
  have hFS_eq : ∑ j ∈ FS, f j = ∑ a ∈ FS.attach.map embF, ‖x a‖ ^ 2 := by
    rw [Finset.sum_map, ← Finset.sum_attach FS]
    exact Finset.sum_congr rfl fun j _ ↦ hval j.1 (Finset.mem_filter.mp j.2).2
  rw [hF_eq, hFS_eq]
  exact hx.sum_le_tsum _ fun _ _ ↦ sq_nonneg _

private lemma injective_of_avoiding {α : Type*} (u : ℕ → Finset α) (f : ℕ → α)
    (hmono : Monotone u) (hmem : ∀ n, f n ∈ u (n + 1)) (hnot : ∀ n, f n ∉ u n) :
    Function.Injective f := by
  intro m n hmn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hnot n (hmn ▸ hmono hlt (hmem m))
  · exact hnot m (hmn.symm ▸ hmono hlt (hmem n))

private lemma exists_orthonormal_nat_of_not_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) :
    ∃ u : ℕ → H, Orthonormal ℂ u := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let M : Submodule ℂ H := Submodule.span ℂ (Set.range b)
    have hfd_M : FiniteDimensional ℂ ↥M :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    have hclosed : IsClosed (M : Set H) := Submodule.isClosed_of_finiteDimensional M
    have hM_top : M = ⊤ := by
      rw [← hclosed.submodule_topologicalClosure_eq]
      exact b.dense_span
    have hfd_top : FiniteDimensional ℂ ↥(⊤ : Submodule ℂ H) := hM_top ▸ hfd_M
    exact hH Submodule.topEquiv.finiteDimensional
  exact ⟨b ∘ Infinite.natEmbedding w, b.orthonormal.comp _ (Infinite.natEmbedding w).injective⟩

/-- Fixed-Hilbert-space characterization of `strongRowConvSubmodule`: for any infinite-dimensional
complete complex Hilbert space `H` (`¬ FiniteDimensional ℂ H`), `T ∈ strongRowConvSubmodule ι` iff
`∑' j, opMatrixEntry T i j • g j` converges in `H` along `cofinite` for every Bessel family
`g : ι → H`. -/
theorem mem_strongRowConvSubmodule_iff_forall_bessel_of_not_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H)
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) :
    T ∈ strongRowConvSubmodule ι ↔
      ∀ (g : ι → H) (β : ℝ), IsBesselFamily ℂ g β →
        ∃ h : H, Tendsto (fun i ↦ ∑' j, opMatrixEntry T i j • g j) cofinite (𝓝 h) := by
  refine ⟨fun hT g β hg ↦ tendsto_tsum_opMatrixEntry_smul_of_mem hg hT, fun hall ↦ ?_⟩
  rcases finite_or_infinite ι with hfin | hinf
  · exact ⟨0, by simp [Filter.cofinite_eq_bot]⟩
  · classical
    by_contra hnot
    have hnot_cauchy : ¬ Cauchy (Filter.map (opRow T) cofinite) := fun hcauchy ↦
      hnot (mem_strongRowConvSubmodule_iff.mpr (CompleteSpace.complete hcauchy))
    rw [Metric.cauchy_iff, not_and] at hnot_cauchy
    have hne : (Filter.map (opRow T) cofinite).NeBot := Filter.NeBot.map inferInstance _
    have hε_ex := hnot_cauchy hne
    push Not at hε_ex
    obtain ⟨ε, hε, hstep⟩ := hε_ex
    have hpair : ∀ s : Finset ι, ∃ i ∉ s, ∃ i' ∉ s, ε ≤ dist (opRow T i) (opRow T i') := by
      intro s
      have hmem : (opRow T) '' (sᶜ : Set ι) ∈ Filter.map (opRow T) cofinite :=
        Filter.image_mem_map s.finite_toSet.compl_mem_cofinite
      obtain ⟨_, ⟨i, hi, rfl⟩, _, ⟨i', hi', rfl⟩, hdist⟩ := hstep _ hmem
      exact ⟨i, hi, i', hi', hdist⟩
    let choosePair : Finset ι → ι × ι := fun s ↦
      (Classical.choose (hpair s), Classical.choose (Classical.choose_spec (hpair s)).2)
    let step : Finset ι → Finset ι := fun s ↦ insert (choosePair s).1 (insert (choosePair s).2 s)
    let used : ℕ → Finset ι := fun n ↦ step^[n] ∅
    let i : ℕ → ι := fun n ↦ (choosePair (used n)).1
    let i' : ℕ → ι := fun n ↦ (choosePair (used n)).2
    have hused_succ : ∀ n, used (n + 1) = step (used n) := fun n ↦
      Function.iterate_succ_apply' step n ∅
    have hused_mono : Monotone used := monotone_nat_of_le_succ fun n ↦ by
      rw [hused_succ]; exact fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    have hi_inj : Function.Injective i := injective_of_avoiding used i hused_mono
      (fun n ↦ by rw [hused_succ]; exact Finset.mem_insert_self _ _)
      (fun n ↦ (Classical.choose_spec (hpair (used n))).1)
    have hi'_inj : Function.Injective i' := injective_of_avoiding used i' hused_mono
      (fun n ↦ by rw [hused_succ]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (fun n ↦ (Classical.choose_spec (Classical.choose_spec (hpair (used n))).2).1)
    let S : Set ι := (⋃ n, Function.support (opRow T (i n) : ι → ℂ)) ∪
      (⋃ n, Function.support (opRow T (i' n) : ι → ℂ))
    have : Countable S := ((Set.countable_iUnion fun n ↦ countable_support_lp (opRow T (i n))).union
      (Set.countable_iUnion fun n ↦ countable_support_lp (opRow T (i' n)))).to_subtype
    obtain ⟨φ, hφ_inj⟩ := Countable.exists_injective_nat S
    let emb : S ↪ ℕ := ⟨φ, hφ_inj⟩
    obtain ⟨u, hu⟩ := exists_orthonormal_nat_of_not_finiteDimensional hH
    have huB : IsBesselFamily ℂ u 1 := hu.isBesselFamily
    let g : ι → H := fun j ↦ if hj : j ∈ S then u (emb ⟨j, hj⟩) else 0
    have hg : IsBesselFamily ℂ g 1 := by
      refine isBesselFamily_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩
      have hfin : ∀ F : Finset ι, ∑ j ∈ F, ‖⟪g j, x⟫_ℂ‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 := fun F ↦ by
        refine (sum_norm_sq_filter_emb_le S (fun j ↦ ‖⟪g j, x⟫_ℂ‖ ^ 2) F emb
          (fun n ↦ ⟪u n, x⟫_ℂ) (huB.summable x) (fun j hj ↦ ?_)
          (fun j hj ↦ by simp [g, hj])).trans (huB.tsum_le x)
        dsimp only [g]
        rw [dite_eq_left hj]
      have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
      exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
    obtain ⟨h, hh⟩ := hall g 1 hg
    have hdist_le : ∀ n : ℕ, ε ≤ dist (∑' j, opMatrixEntry T (i n) j • g j)
        (∑' j, opMatrixEntry T (i' n) j • g j) := fun n ↦ by
      let v : lp (fun _ : ι ↦ ℂ) 2 := opRow T (i n) - opRow T (i' n)
      have hv_coord : ∀ j : ι, (hj : j ∈ S) →
          ⟪u (emb ⟨j, hj⟩), hg.synthesisCLM v⟫_ℂ = v j := fun j hj ↦ by
        have hsum_eval :=
          (innerSL ℂ (u (emb ⟨j, hj⟩))).hasSum (hg.hasSum_synthesisCLM v)
        have hterm : (fun k ↦ (innerSL ℂ (u (emb ⟨j, hj⟩))) (v k • g k)) =
            fun k ↦ if k = j then v j else 0 := by
          funext k
          rw [innerSL_apply_apply, inner_smul_right]
          by_cases hk : k ∈ S
          · dsimp only [g]
            rw [dite_eq_left hk, orthonormal_iff_ite.mp hu]
            by_cases hkj : k = j
            · subst hkj; simp
            · have hne : emb ⟨j, hj⟩ ≠ emb ⟨k, hk⟩ := fun e ↦
                hkj (congrArg Subtype.val (emb.injective e)).symm
              simp [hne, hkj]
          · have hkj : k ≠ j := fun e ↦ hk (e ▸ hj)
            simp [g, hk, hkj]
        rw [hterm] at hsum_eval
        simpa [innerSL_apply_apply] using hsum_eval.unique (hasSum_ite_eq j (v j))
      have hv_zero : ∀ j : ι, j ∉ S → v j = 0 := fun j hj ↦ by
        have h1 : opRow T (i n) j = 0 := by
          by_contra hnz; exact hj (Or.inl (Set.mem_iUnion.mpr ⟨n, hnz⟩))
        have h2' : opRow T (i' n) j = 0 := by
          by_contra hnz; exact hj (Or.inr (Set.mem_iUnion.mpr ⟨n, hnz⟩))
        change (opRow T (i n) - opRow T (i' n)) j = 0
        rw [lp.coeFn_sub, Pi.sub_apply, h1, h2', sub_zero]
      have hv_norm_le : ‖v‖ ≤ ‖hg.synthesisCLM v‖ := by
        refine norm_le_of_forall_sum_sq_le_local v (norm_nonneg _) fun F ↦ ?_
        have hle1 := sum_norm_sq_filter_emb_le S (fun j ↦ ‖v j‖ ^ 2) F emb
          (fun m ↦ ⟪u m, hg.synthesisCLM v⟫_ℂ) (huB.summable (hg.synthesisCLM v))
          (fun j hj ↦ by rw [← hv_coord j hj]) (fun j hj ↦ by simp [hv_zero j hj])
        exact hle1.trans (by simpa [one_mul] using huB.tsum_le (hg.synthesisCLM v))
      calc ε ≤ dist (opRow T (i n)) (opRow T (i' n)) :=
            (Classical.choose_spec (Classical.choose_spec (hpair (used n))).2).2
        _ = ‖v‖ := dist_eq_norm _ _
        _ ≤ ‖hg.synthesisCLM v‖ := hv_norm_le
        _ = dist (∑' j, opMatrixEntry T (i n) j • g j)
              (∑' j, opMatrixEntry T (i' n) j • g j) := by
          rw [dist_eq_norm, tsum_opMatrixEntry_smul_eq_synthesisCLM hg T,
            tsum_opMatrixEntry_smul_eq_synthesisCLM hg T, ← map_sub]
    have hdist_tend : Tendsto (fun n ↦ dist (∑' j, opMatrixEntry T (i n) j • g j)
        (∑' j, opMatrixEntry T (i' n) j • g j)) atTop (𝓝 0) := by
      simpa [dist_self] using (hh.comp (Nat.cofinite_eq_atTop ▸ hi_inj.tendsto_cofinite)).dist
        (hh.comp (Nat.cofinite_eq_atTop ▸ hi'_inj.tendsto_cofinite))
    linarith [ge_of_tendsto hdist_tend (Eventually.of_forall hdist_le)]

/-- Over `NonuniformIdx N r`, for any infinite-dimensional complete complex Hilbert space `H`
(`¬ FiniteDimensional ℂ H`), `T ∈ strongRowConvSubmodule (NonuniformIdx N r)` iff
`∑' j, opMatrixEntry T i j • g j` converges in `H` along `|λ| → ∞` for every Bessel family
`g : NonuniformIdx N r → H`. -/
theorem mem_strongRowConvSubmodule_iff_forall_bessel_abs {N r : ℕ} (h : IsNonuniformParam N r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H)
    (T : lp (fun _ : NonuniformIdx N r ↦ ℂ) 2 →L[ℂ] lp (fun _ : NonuniformIdx N r ↦ ℂ) ⊤) :
    T ∈ strongRowConvSubmodule (NonuniformIdx N r) ↔
      ∀ (g : NonuniformIdx N r → H) (β : ℝ), IsBesselFamily ℂ g β →
        ∃ h₀ : H, Tendsto (fun i : NonuniformIdx N r ↦ ∑' j, opMatrixEntry T i j • g j)
          (comap (fun x : NonuniformIdx N r ↦ |(x : ℝ)|) atTop) (𝓝 h₀) := by
  simp_rw [comap_abs_eq_cofinite h]
  exact mem_strongRowConvSubmodule_iff_forall_bessel_of_not_finiteDimensional hH T

/-- Characterization of `strongRowConvSubmodule` via row-series convergence along every Bessel
family in every Hilbert space. -/
theorem mem_strongRowConvSubmodule_iff_forall_bessel
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) :
    T ∈ strongRowConvSubmodule ι ↔
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (g : ι → H) (β : ℝ), IsBesselFamily ℂ g β →
          ∃ h : H, Tendsto (fun i ↦ ∑' j, opMatrixEntry T i j • g j) cofinite (𝓝 h) := by
  refine ⟨fun hT H _ _ _ g β hg ↦ tendsto_tsum_opMatrixEntry_smul_of_mem hg hT, fun hall ↦ ?_⟩
  let H₀ := lp (fun _ : ULift ℕ ↦ ℂ) 2
  have hH₀ : ¬ FiniteDimensional ℂ H₀ := fun hfd ↦ by
    have horth : Orthonormal ℂ (fun j : ULift ℕ ↦ (lp.single 2 j (1 : ℂ) : H₀)) := by
      rw [orthonormal_iff_ite]; intro i j
      rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
      simp [RCLike.inner_apply]
    have : Finite (ULift ℕ) := horth.linearIndependent.finite
    exact not_finite (ULift ℕ)
  exact (mem_strongRowConvSubmodule_iff_forall_bessel_of_not_finiteDimensional hH₀ T).mpr
    (hall H₀)

private lemma mem_strongRowConvSubmodule_iff_forall_bessel_of_orthonormal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : ι → H) (hu : Orthonormal ℂ u)
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤) :
    T ∈ strongRowConvSubmodule ι ↔
      ∀ (g : ι → H) (β : ℝ), IsBesselFamily ℂ g β →
        ∃ h : H, Tendsto (fun i ↦ ∑' j, opMatrixEntry T i j • g j) cofinite (𝓝 h) := by
  refine ⟨fun hT g β hg ↦ tendsto_tsum_opMatrixEntry_smul_of_mem hg hT, fun hall ↦ ?_⟩
  rcases finite_or_infinite ι with hfin | hinf
  · exact ⟨0, by simp [Filter.cofinite_eq_bot]⟩
  · have huB := hu.isBesselFamily
    obtain ⟨h, hh⟩ := hall u 1 huB
    simp_rw [tsum_opMatrixEntry_smul_eq_synthesisCLM huB T] at hh
    have hnorm : ∀ c : lp (fun _ : ι ↦ ℂ) 2, ‖huB.synthesisCLM c‖ = ‖c‖ := fun c ↦ by
      have heq : huB.synthesisCLM c = hu.orthogonalFamily.linearIsometry c :=
        (huB.hasSum_synthesisCLM c).unique (hu.orthogonalFamily.hasSum_linearIsometry c)
      rw [heq, hu.orthogonalFamily.linearIsometry.norm_map]
    have hcauchy_row : Cauchy (Filter.map (opRow T) cofinite) := by
      have hcauchy_syn := (Metric.cauchy_iff.mp (cauchy_nhds.mono hh)).2
      refine Metric.cauchy_iff.mpr ⟨Filter.NeBot.map inferInstance _, fun ε hε ↦ ?_⟩
      obtain ⟨t, ht, hdist⟩ := hcauchy_syn ε hε
      refine ⟨huB.synthesisCLM ⁻¹' t, ht, fun x hx y hy ↦ ?_⟩
      simpa [dist_eq_norm, ← map_sub, hnorm] using hdist _ hx _ hy
    exact mem_strongRowConvSubmodule_iff.mpr (CompleteSpace.complete hcauchy_row)

end BesselCharacterization

section ClosednessAndCompleteness

/-- `strongRowConvSubmodule ι` is a closed subspace of `ℓ²(ι, ℂ) →L[ℂ] ℓ^∞(ι, ℂ)`. -/
theorem isClosed_strongRowConvSubmodule (ι : Type*) :
    IsClosed (strongRowConvSubmodule ι :
      Set (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤)) := by
  rcases finite_or_infinite ι with hfin | hinf
  · have huniv : (strongRowConvSubmodule ι :
        Set (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) ⊤)) = Set.univ := by
      ext T; simp [Filter.cofinite_eq_bot]
    rw [huniv]; exact isClosed_univ
  · refine isSeqClosed_iff_isClosed.mp fun Tn T hTn_mem hTn_tend ↦ ?_
    have hcauchy : Cauchy (Filter.map (opRow T) cofinite) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.NeBot.map inferInstance _, fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hTn_tend (ε / 4) (by linarith)
      have hdist_N : ‖T - Tn N‖ < ε / 4 := by
        simpa [dist_comm, dist_eq_norm] using hN N le_rfl
      obtain ⟨z, hz⟩ := mem_strongRowConvSubmodule_iff.mp (hTn_mem N)
      have hev : ∀ᶠ i in cofinite, dist (opRow (Tn N) i) z < ε / 4 :=
        hz (Metric.ball_mem_nhds z (by linarith))
      refine ⟨(opRow T) '' {i | dist (opRow (Tn N) i) z < ε / 4}, Filter.image_mem_map hev, ?_⟩
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      have hi_diff : dist (opRow T i) (opRow (Tn N) i) < ε / 4 := by
        rw [dist_eq_norm, ← opRow_sub]; exact (norm_opRow_le (T - Tn N) i).trans_lt hdist_N
      have hj_diff : dist (opRow (Tn N) j) (opRow T j) < ε / 4 := by
        rw [dist_eq_norm, ← opRow_sub]
        simpa [norm_sub_rev] using (norm_opRow_le (T - Tn N) j).trans_lt hdist_N
      calc dist (opRow T i) (opRow T j)
          = ‖(opRow T i - opRow (Tn N) i) + (opRow (Tn N) i - z) +
              (z - opRow (Tn N) j) + (opRow (Tn N) j - opRow T j)‖ := by
            rw [dist_eq_norm]; congr 1; abel
        _ ≤ ‖opRow T i - opRow (Tn N) i‖ + ‖opRow (Tn N) i - z‖ +
              ‖z - opRow (Tn N) j‖ + ‖opRow (Tn N) j - opRow T j‖ := by
            grw [norm_add_le, norm_add_le, norm_add_le]
        _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by
            dsimp only [Set.mem_ofPred_eq] at hi hj
            simp_rw [← dist_eq_norm]; rw [dist_comm z (opRow (Tn N) j)]; linarith
        _ = ε := by ring
    exact mem_strongRowConvSubmodule_iff.mpr (CompleteSpace.complete hcauchy)

/-- Completeness of the strong row-convergent measurement space `strongRowConvSubmodule ι`. -/
scoped instance instCompleteSpaceStrongRowConvSubmodule (ι : Type*) :
    CompleteSpace ↥(strongRowConvSubmodule ι) :=
  (isClosed_strongRowConvSubmodule ι).completeSpace_coe

end ClosednessAndCompleteness

end StrongRowConvSpace

/-! ### Limit-synthesis operator and canonical basis example -/

section LimitSynthesis

variable {ι H : Type*} [Infinite ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Bounded linear limit-synthesis operator `T ↦ lim_i ∑' j, a_{ij} g_j` from
`strongRowConvSubmodule ι` to `H`, factored as `hg.synthesisCLM.comp (rowLimitCLM ι)`. -/
@[nolint defsWithUnderscore]
def limitSynthesisCLM {g : ι → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) :
    ↥(strongRowConvSubmodule ι) →L[ℂ] H :=
  hg.synthesisCLM.comp (rowLimitCLM ι)

/-- Definitional factorization of `limitSynthesisCLM`. -/
theorem limitSynthesisCLM_def {g : ι → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) :
    limitSynthesisCLM hg = hg.synthesisCLM.comp (rowLimitCLM ι) := by rfl

/-- Pointwise evaluation of `limitSynthesisCLM`. -/
@[simp, grind =] theorem limitSynthesisCLM_apply {g : ι → H} {β : ℝ} (hg : IsBesselFamily ℂ g β)
    (T : ↥(strongRowConvSubmodule ι)) :
    limitSynthesisCLM hg T = hg.synthesisCLM (rowLimitCLM ι T) := by rfl

/-- For `T ∈ strongRowConvSubmodule ι`, `∑' j, opMatrixEntry T.1 i j • g j` converges in `H`
along `cofinite` to `limitSynthesisCLM hg T`. -/
theorem tendsto_tsum_opMatrixEntry_smul_limitSynthesisCLM {g : ι → H} {β : ℝ}
    (hg : IsBesselFamily ℂ g β) (T : ↥(strongRowConvSubmodule ι)) :
    Tendsto (fun i ↦ ∑' j, opMatrixEntry T.1 i j • g j) cofinite
      (𝓝 (limitSynthesisCLM hg T)) := by
  simp_rw [tsum_opMatrixEntry_smul_eq_synthesisCLM hg T.1, limitSynthesisCLM_apply]
  exact (hg.synthesisCLM.continuous.tendsto (rowLimitCLM ι T)).comp (tendsto_opRow_rowLimitCLM T)

/-- Over `NonuniformIdx N r`, for `T ∈ strongRowConvSubmodule (NonuniformIdx N r)`,
`∑' j, opMatrixEntry T.1 i j • g j` converges in `H` along `|λ| → ∞` to
`limitSynthesisCLM hg T`. -/
theorem tendsto_tsum_opMatrixEntry_smul_limitSynthesisCLM_abs {N r : ℕ}
    (h : IsNonuniformParam N r) {g : NonuniformIdx N r → H} {β : ℝ}
    (hg : IsBesselFamily ℂ g β) (T : ↥(strongRowConvSubmodule (NonuniformIdx N r))) :
    Tendsto (fun i : NonuniformIdx N r ↦ ∑' j, opMatrixEntry T.1 i j • g j)
      (comap (fun x : NonuniformIdx N r ↦ |(x : ℝ)|) atTop)
      (𝓝 (limitSynthesisCLM hg T)) := by
  rw [comap_abs_eq_cofinite h]
  exact tendsto_tsum_opMatrixEntry_smul_limitSynthesisCLM hg T

/-- Upper operator norm bound `‖limitSynthesisCLM hg‖ ≤ √β`. -/
theorem norm_limitSynthesisCLM_le {g : ι → H} {β : ℝ} (hg : IsBesselFamily ℂ g β) :
    ‖limitSynthesisCLM hg‖ ≤ √β := by
  have hcomp : ‖limitSynthesisCLM hg‖ ≤ ‖hg.synthesisCLM‖ * ‖rowLimitCLM ι‖ :=
    opNorm_comp_le hg.synthesisCLM (rowLimitCLM ι)
  exact hcomp.trans ((mul_le_mul hg.norm_synthesisCLM_le (norm_rowLimitCLM_le (ι := ι))
    (norm_nonneg _) (Real.sqrt_nonneg β)).trans_eq (mul_one _))

/-- Exact operator norm identity `‖limitSynthesisCLM hg‖ = √β` when `β` is the optimal Bessel
bound of `g`. -/
theorem norm_limitSynthesisCLM_eq_sqrt {g : ι → H} {β : ℝ} (hg : IsBesselFamily ℂ g β)
    (hopt : ∀ β' : ℝ, IsBesselFamily ℂ g β' → β ≤ β') :
    ‖limitSynthesisCLM hg‖ = √β := by
  refine le_antisymm (norm_limitSynthesisCLM_le hg) ?_
  set C : ℝ := ‖limitSynthesisCLM hg‖
  have hC_nonneg : 0 ≤ C := norm_nonneg _
  have hana_le : ‖hg.analysisCLM‖ ≤ C := by
    rw [← hg.adjoint_synthesisCLM, LinearIsometryEquiv.norm_map]
    refine opNorm_le_bound _ hC_nonneg fun z ↦ ?_
    let Tz : ↥(strongRowConvSubmodule ι) := ⟨constRowOp z, constRowOp_mem_strongRowConvSubmodule z⟩
    have hval : hg.synthesisCLM z = limitSynthesisCLM hg Tz := by simp [Tz]
    rw [hval, ← norm_constRowOp z]; exact (limitSynthesisCLM hg).le_opNorm Tz
  have hbessel_C2 : IsBesselFamily ℂ g (C ^ 2) := by
    refine isBesselFamily_iff.mpr ⟨sq_nonneg C, fun x ↦ ⟨hg.summable x, ?_⟩⟩
    rw [← hg.norm_analysisCLM_apply_sq]
    calc ‖hg.analysisCLM x‖ ^ 2
        ≤ (‖hg.analysisCLM‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hg.analysisCLM.le_opNorm x) 2
      _ ≤ (C * ‖x‖) ^ 2 := by gcongr
      _ = C ^ 2 * ‖x‖ ^ 2 := by ring
  calc √β ≤ √(C ^ 2) := Real.sqrt_le_sqrt (hopt (C ^ 2) hbessel_C2)
    _ = C := Real.sqrt_sq hC_nonneg

/-- Exact operator norm identity `‖limitSynthesisCLM hv.isBesselFamily‖ = √β` stated via
`IsOptimalBesselBound`. -/
theorem IsOptimalBesselBound.norm_limitSynthesisCLM_eq_sqrt {g : ι → H} {β : ℝ}
    (hv : IsOptimalBesselBound ℂ g β) :
    ‖limitSynthesisCLM hv.isBesselFamily‖ = √β :=
  Papers.arxiv_2501_16949.norm_limitSynthesisCLM_eq_sqrt hv.isBesselFamily
    fun _ hβ' ↦ hv.le_of_isBesselFamily hβ'

end LimitSynthesis

section ExampleStdBasis

variable {ι : Type*}

/-- The canonical standard basis vectors `j ↦ lp.single 2 j (1 : ℂ)` form an orthonormal family
in `ℓ²(ι, ℂ)`. -/
theorem stdBasis_orthonormal [DecidableEq ι] :
    Orthonormal ℂ (fun j : ι ↦ lp.single 2 j (1 : ℂ)) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]; simp [RCLike.inner_apply]

/-- The canonical standard basis in `ℓ²(ι, ℂ)` is a `1`-Bessel family. -/
theorem stdBasis_isBesselFamily [DecidableEq ι] :
    IsBesselFamily ℂ (fun j : ι ↦ lp.single 2 j (1 : ℂ)) 1 :=
  stdBasis_orthonormal.isBesselFamily

/-- The canonical standard basis in `ℓ²(ι, ℂ)` is a Parseval frame for `ℓ²(ι, ℂ)`. -/
theorem stdBasis_isParsevalFrame [DecidableEq ι] :
    IsParsevalFrame ℂ (fun j : ι ↦ lp.single 2 j (1 : ℂ)) := by
  refine isParsevalFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩)
  have hterm : ∀ j : ι, ‖⟪lp.single (E := fun _ : ι ↦ ℂ) 2 j (1 : ℂ), x⟫_ℂ‖ ^ 2 = ‖x j‖ ^ 2 :=
    fun j ↦ by simp [lp.inner_single_left, RCLike.inner_apply]
  simp_rw [hterm, one_mul]
  exact ⟨summable_norm_sq_lp x, (tsum_norm_sq_lp x).ge, (tsum_norm_sq_lp x).le⟩

/-- For nonempty `ι`, `1` is the optimal Bessel bound for the canonical standard basis in
`ℓ²(ι, ℂ)`. -/
theorem stdBasis_optimal_bessel [Nonempty ι] [DecidableEq ι] (β' : ℝ)
    (hβ' : IsBesselFamily ℂ (fun j : ι ↦ lp.single 2 j (1 : ℂ)) β') : 1 ≤ β' := by
  let j₀ : ι := Classical.arbitrary ι
  let x : lp (fun _ : ι ↦ ℂ) 2 := lp.single 2 j₀ (1 : ℂ)
  have hle := hβ'.tsum_le x
  have hsupp : ∀ j : ι, j ≠ j₀ → ‖⟪lp.single (E := fun _ : ι ↦ ℂ) 2 j (1 : ℂ), x⟫_ℂ‖ ^ 2 = 0 :=
    fun j hj ↦ by simp [x, lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hj]
  have htsum : (∑' j : ι, ‖⟪lp.single (E := fun _ : ι ↦ ℂ) 2 j (1 : ℂ), x⟫_ℂ‖ ^ 2) = 1 := by
    rw [tsum_eq_single j₀ hsupp]; simp [x]
  have hx_norm : ‖x‖ = 1 := by simp [x, lp.norm_single]
  rw [htsum, hx_norm, one_pow, mul_one] at hle; exact hle

/-- On `ℓ²(ι, ℂ)` (`[Infinite ι]`), `limitSynthesisCLM` for the canonical standard basis equals
`rowLimitCLM ι`. -/
theorem limitSynthesisCLM_stdBasis_eq_rowLimitCLM [Infinite ι] [DecidableEq ι] :
    limitSynthesisCLM (stdBasis_isBesselFamily (ι := ι)) = rowLimitCLM ι := by
  ext T j; rw [limitSynthesisCLM_apply]
  have hana : (stdBasis_isBesselFamily (ι := ι)).analysisCLM =
      ContinuousLinearMap.id ℂ (lp (fun _ : ι ↦ ℂ) 2) := by
    ext x k; simp [IsBesselFamily.analysisCLM_apply, lp.inner_single_left]
  rw [IsBesselFamily.synthesisCLM_def, hana, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]

/-- On `ℓ²(ι, ℂ)` (`[Infinite ι]`), the canonical standard-basis limit-synthesis operator has
operator norm `1`. -/
theorem norm_limitSynthesisCLM_stdBasis [Infinite ι] [DecidableEq ι] :
    ‖limitSynthesisCLM (stdBasis_isBesselFamily (ι := ι))‖ = 1 := by
  simpa using norm_limitSynthesisCLM_eq_sqrt (stdBasis_isBesselFamily (ι := ι))
    stdBasis_optimal_bessel

end ExampleStdBasis

end Papers.arxiv_2501_16949
