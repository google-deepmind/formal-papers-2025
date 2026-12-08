module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangyu Lin, Toshiyuki Ohtsuka, "A Gap
   Penalty Reformulation for Mathematical Programming with Complementarity Constraints:
   Convergence Analysis", arXiv:2503.05181, https://arxiv.org/abs/2503.05181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05181.DGapProperties
public import Papers.arxiv_2503_05181.DGapSecondOrder
public import Papers.arxiv_2503_05181.LC1Optimality

/-!
# Asymptotic Convergence of the D-Gap Penalty Method

Formalization of Section IV (*Convergence Analysis*) of Kangyu Lin and Toshiyuki Ohtsuka,
*"A Gap Penalty Reformulation for Mathematical Programming with Complementarity Constraints:
Convergence Analysis"* (`arXiv:2503.05181`), proved under standard Lean axioms:

- `limitPoint_isFeasible` (`Lemma 1`, Section IV.A): feasibility of limit points `z̄` of
  stationary points `{z^k}` of `P_{gap}(μ^k)` as `μ^k → +∞`.
- `gapMultLam`, `gapMultEta`, `limitPoint_clarke_multipliers`, `limitPoint_isClarkeStationary`
  (`Theorem 2`, Section IV.B): boundedness of the induced multiplier sequence
  `(u^{φ(m)}, v^{φ(m)}, w^{φ(m)})` along the convergent subsequence `φ` and Clarke stationarity
  of `z̄` under `MPCC-LICQ`.
- `limitPoint_isStronglyStationary`, `limitPoint_isStronglyStationary_lagrangian`, and
  `limitPoint_isStronglyStationary_of_localMin` (`Theorem 3`, Section IV.C): strong stationarity
  of `z̄` under `MPCC-LICQ`, `ULSC`, and the second-order condition (or local optimality) of
  `P_{gap}(μ^k)`.

## Main declarations

- `Papers.arxiv_2503_05181.limitPoint_isFeasible`
- `Papers.arxiv_2503_05181.limitPoint_clarke_multipliers`
- `Papers.arxiv_2503_05181.limitPoint_isClarkeStationary`
- `Papers.arxiv_2503_05181.limitPoint_isStronglyStationary`
- `Papers.arxiv_2503_05181.limitPoint_isStronglyStationary_lagrangian`
- `Papers.arxiv_2503_05181.limitPoint_isStronglyStationary_of_localMin`

## Source correspondence

- `root.tex`, Lemma 1 (`root.tex:392-397`, eq. `(21)`): `limitPoint_isFeasible`.
- `root.tex`, Theorem 2 (`root.tex:414-566`, eqs. `(22)`–`(37)`):
  `gapMultLam`, `gapMultEta`, `limitPoint_clarke_multipliers`, `limitPoint_isClarkeStationary`.
- `root.tex`, Theorem 3 (`root.tex:572-693`, eqs. `(38)`–`(43)`):
  `limitPoint_isStronglyStationary`, `limitPoint_isStronglyStationary_lagrangian`,
  `limitPoint_isStronglyStationary_of_localMin`.
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace Papers.arxiv_2503_05181

/-! ### 1. Feasibility of Limit Points (Lemma 1) -/

section FeasibilityLimit

/-- **Feasibility of limit points** (`Lemma 1`, `root.tex:392-397`, eq. `(21)`):
if `0 < a < b`, `μ^k → +∞`, `z^k` satisfies `h(z^k) = 0` and the boundedness assumption
`|J(z^k) + μ^k φ^{ab}(z^k)| ≤ M`, and `zBar` is a limit point of `{z^k}` at which `J` and `h`
are continuous, then `zBar` is feasible for `P`. -/
theorem limitPoint_isFeasible {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_tend : Tendsto μ atTop atTop)
    {z : ℕ → MPCCPoint nx nLam} (hfeas_gap : ∀ k, P.h (z k) = 0)
    (hbdd : ∃ M : ℝ, ∀ k, |P.J (z k) + μ k * dGap a b (z k).2.1 (z k).2.2| ≤ M)
    {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    (hJ_cont : ContinuousAt P.J zBar)
    (hh_cont : ContinuousAt P.h zBar) :
    P.IsFeasible zBar := by
  have hb : 0 < b := lt_trans ha hab
  refine ⟨?_, ?_⟩
  · have hlim1 : Tendsto (fun k ↦ P.h (z (φ k))) atTop (𝓝 (P.h zBar)) :=
      hh_cont.tendsto.comp hz_sub
    have hlim2 : Tendsto (fun k ↦ P.h (z (φ k))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ (hfeas_gap (φ k)).symm
    exact tendsto_nhds_unique hlim1 hlim2
  · obtain ⟨M, hM⟩ := hbdd
    have hgap_tend0 : Tendsto (fun k ↦ dGap a b (z (φ k)).2.1 (z (φ k)).2.2) atTop (𝓝 0) := by
      have hμ_sub : Tendsto (fun k ↦ μ (φ k)) atTop atTop :=
        hμ_tend.comp hφ.tendsto_atTop
      have hJ_sub : Tendsto (fun k ↦ P.J (z (φ k))) atTop (𝓝 (P.J zBar)) :=
        hJ_cont.tendsto.comp hz_sub
      have hev_J : ∀ᶠ k in atTop, P.J zBar - 1 < P.J (z (φ k)) :=
        hJ_sub.eventually (Ioi_mem_nhds (sub_one_lt _))
      have hupper : Tendsto (fun k ↦ (M + (1 - P.J zBar)) / μ (φ k)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hμ_sub
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun k ↦ dGap_nonneg ha hab _ _) ?_
      filter_upwards [hev_J] with k hkJ
      rw [le_div_iff₀ (hμ_pos (φ k))]
      have h1 := (abs_le.mp (hM (φ k))).2
      linarith
    have hgap_cont : Continuous
        (fun p : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦ dGap a b p.1 p.2) :=
      continuous_iff_continuousAt.mpr fun p ↦
        (hasFDerivAt_dGap ha.ne' hb.ne' p).differentiableAt.continuousAt
    have hpair_tend : Tendsto (fun k ↦ ((z (φ k)).2.1, (z (φ k)).2.2)) atTop
        (𝓝 (zBar.2.1, zBar.2.2)) :=
      continuous_snd.continuousAt.tendsto.comp hz_sub
    have hgap_lim := hgap_cont.continuousAt.tendsto.comp hpair_tend
    have hzero : dGap a b zBar.2.1 zBar.2.2 = 0 := tendsto_nhds_unique hgap_lim hgap_tend0
    exact (dGap_eq_zero_iff_isComplementarity ha hab _ _).mp hzero

end FeasibilityLimit

/-! ### 2. Induced Multiplier Sequences and Clarke Stationarity (Theorem 2) -/

section ClarkeLimit

/-- Induced `λ`-multiplier `v^k_i = -μ^k ∂_{λ_i} δ^{ab}(λ^k_i, η^k_i)` (`root.tex`, eq. `(29)`). -/
noncomputable def gapMultLam {nx nLam : ℕ} (a b μ : ℝ) (z : MPCCPoint nx nLam) :
    EuclideanSpace ℝ (Fin nLam) :=
  WithLp.toLp 2 fun i : Fin nLam ↦ -μ * scalarDGapGradLam a b (z.2.1 i) (z.2.2 i)

/-- Induced `η`-multiplier `w^k_i = -μ^k ∂_{η_i} δ^{ab}(λ^k_i, η^k_i)` (`root.tex`, eq. `(29)`). -/
noncomputable def gapMultEta {nx nLam : ℕ} (a b μ : ℝ) (z : MPCCPoint nx nLam) :
    EuclideanSpace ℝ (Fin nLam) :=
  WithLp.toLp 2 fun i : Fin nLam ↦ -μ * scalarDGapGradEta a b (z.2.1 i) (z.2.2 i)

@[simp] theorem gapMultLam_apply {nx nLam : ℕ} (a b μ : ℝ) (z : MPCCPoint nx nLam) (i : Fin nLam) :
    gapMultLam a b μ z i = -μ * scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) := by
  unfold gapMultLam; rfl

@[simp] theorem gapMultEta_apply {nx nLam : ℕ} (a b μ : ℝ) (z : MPCCPoint nx nLam) (i : Fin nLam) :
    gapMultEta a b μ z i = -μ * scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) := by
  unfold gapMultEta; rfl

private lemma fderiv_dGap_mpcc {nx nLam : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (z : MPCCPoint nx nLam) :
    fderiv ℝ (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2) z =
      ∑ i : Fin nLam,
        (scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • projLamCoord i +
          scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • projEtaCoord i) := by
  let projLamEta : MPCCPoint nx nLam →L[ℝ]
      EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nx))
      (EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam))
  have hd_comp : HasFDerivAt (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2)
      ((∑ i : Fin nLam,
        (scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (coordPairCLM i)).comp projLamEta) z :=
    (hasFDerivAt_dGap ha hb z.2).comp z projLamEta.hasFDerivAt
  rw [hd_comp.fderiv]
  refine ContinuousLinearMap.ext fun d ↦ ?_
  simp [projLamEta, projLamCoord_apply, projEtaCoord_apply, coordPairCLM_apply]

private lemma gap_stationarity_eq_weak_form {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {a b μ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {z : MPCCPoint nx nLam}
    {u : EuclideanSpace ℝ (Fin nh)}
    (hstat : fderiv ℝ (fun y ↦ P.J y + μ * dGap a b y.2.1 y.2.2) z +
      (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) = 0)
    (hJ : DifferentiableAt ℝ P.J z) :
    fderiv ℝ P.J z + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) -
      (∑ i : Fin nLam, gapMultLam a b μ z i • projLamCoord i) -
      (∑ i : Fin nLam, gapMultEta a b μ z i • projEtaCoord i) = 0 := by
  have hpen_diff : DifferentiableAt ℝ (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2) z := by
    let projLamEta : MPCCPoint nx nLam →L[ℝ]
        EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) :=
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nx))
        (EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam))
    exact ((hasFDerivAt_dGap ha hb z.2).differentiableAt).comp z projLamEta.differentiableAt
  have hfd_add : fderiv ℝ (fun y ↦ P.J y + μ * dGap a b y.2.1 y.2.2) z =
      fderiv ℝ P.J z + μ • fderiv ℝ (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2) z := by
    rw [fderiv_fun_add hJ (hpen_diff.const_mul μ), fderiv_const_mul hpen_diff]
  rw [hfd_add, fderiv_dGap_mpcc ha hb z] at hstat
  have hsum_v : (∑ i : Fin nLam, gapMultLam a b μ z i • projLamCoord (nx := nx) i) =
      -(μ • ∑ i : Fin nLam,
        scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • projLamCoord (nx := nx) i) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gapMultLam_apply, neg_mul,
      neg_smul (μ * scalarDGapGradLam a b (z.2.1 i) (z.2.2 i)) (projLamCoord i),
      mul_smul μ (scalarDGapGradLam a b (z.2.1 i) (z.2.2 i)) (projLamCoord i)]
  have hsum_w : (∑ i : Fin nLam, gapMultEta a b μ z i • projEtaCoord (nx := nx) i) =
      -(μ • ∑ i : Fin nLam,
        scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • projEtaCoord (nx := nx) i) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gapMultEta_apply, neg_mul,
      neg_smul (μ * scalarDGapGradEta a b (z.2.1 i) (z.2.2 i)) (projEtaCoord i),
      mul_smul μ (scalarDGapGradEta a b (z.2.1 i) (z.2.2 i)) (projEtaCoord i)]
  rw [hsum_v, hsum_w, sub_neg_eq_add, sub_neg_eq_add]
  have hdist : μ • ∑ i : Fin nLam,
      (scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • projLamCoord (nx := nx) i +
        scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • projEtaCoord (nx := nx) i) =
      (μ • ∑ i : Fin nLam,
        scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • projLamCoord (nx := nx) i) +
      (μ • ∑ i : Fin nLam,
        scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • projEtaCoord (nx := nx) i) := by
    rw [Finset.sum_add_distrib, smul_add]
  rw [hdist] at hstat
  calc fderiv ℝ P.J z + (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) +
        (μ • ∑ i : Fin nLam, scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • projLamCoord i) +
        (μ • ∑ i : Fin nLam, scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • projEtaCoord i)
      = fderiv ℝ P.J z +
          ((μ • ∑ i : Fin nLam, scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • projLamCoord i) +
            (μ • ∑ i : Fin nLam, scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • projEtaCoord i)) +
          (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) z) := by abel
    _ = 0 := hstat

private lemma eventually_gapMultEta_eq_zero_of_mem_activeLambda {nx nLam : ℕ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (μ : ℕ → ℝ)
    {z : ℕ → MPCCPoint nx nLam} {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ}
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    {i : Fin nLam} (hi : i ∈ activeLambda zBar) :
    ∀ᶠ m in atTop, gapMultEta a b (μ (φ m)) (z (φ m)) i = 0 := by
  obtain ⟨hlam0, heta_pos⟩ := (mem_activeLambda_iff zBar i).mp hi
  have hb : 0 < b := lt_trans ha hab
  have hlam_tend : Tendsto (fun m ↦ (z (φ m)).2.1 i) atTop (𝓝 0) := by
    rw [← hlam0]
    exact (projLamCoord i).continuous.continuousAt.tendsto.comp hz_sub
  have heta_tend : Tendsto (fun m ↦ (z (φ m)).2.2 i) atTop (𝓝 (zBar.2.2 i)) :=
    (projEtaCoord i).continuous.continuousAt.tendsto.comp hz_sub
  have hba_tend : Tendsto (fun m ↦ (z (φ m)).2.2 i - b * (z (φ m)).2.1 i) atTop
      (𝓝 (zBar.2.2 i - b * 0)) :=
    heta_tend.sub (tendsto_const_nhds.mul hlam_tend)
  have haa_tend : Tendsto (fun m ↦ (z (φ m)).2.2 i - a * (z (φ m)).2.1 i) atTop
      (𝓝 (zBar.2.2 i - a * 0)) :=
    heta_tend.sub (tendsto_const_nhds.mul hlam_tend)
  simp only [mul_zero, sub_zero] at hba_tend haa_tend
  filter_upwards [hba_tend.eventually (Ioi_mem_nhds heta_pos),
    haa_tend.eventually (Ioi_mem_nhds heta_pos)] with m hbm ham
  simp only [gapMultEta_apply]
  exact neg_mul_scalarDGapGradEta_eq_zero_of_gt ha hab (sub_pos.mp hbm) (sub_pos.mp ham)

private lemma eventually_gapMultLam_eq_zero_of_mem_activeEta {nx nLam : ℕ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (μ : ℕ → ℝ)
    {z : ℕ → MPCCPoint nx nLam} {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ}
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    {i : Fin nLam} (hi : i ∈ activeEta zBar) :
    ∀ᶠ m in atTop, gapMultLam a b (μ (φ m)) (z (φ m)) i = 0 := by
  obtain ⟨hlam_pos, heta0⟩ := (mem_activeEta_iff zBar i).mp hi
  have hb : 0 < b := lt_trans ha hab
  have hlam_tend : Tendsto (fun m ↦ (z (φ m)).2.1 i) atTop (𝓝 (zBar.2.1 i)) :=
    (projLamCoord i).continuous.continuousAt.tendsto.comp hz_sub
  have heta_tend : Tendsto (fun m ↦ (z (φ m)).2.2 i) atTop (𝓝 0) := by
    rw [← heta0]
    exact (projEtaCoord i).continuous.continuousAt.tendsto.comp hz_sub
  have hba_tend : Tendsto (fun m ↦ b * (z (φ m)).2.1 i - (z (φ m)).2.2 i) atTop
      (𝓝 (b * zBar.2.1 i - 0)) :=
    (tendsto_const_nhds.mul hlam_tend).sub heta_tend
  have haa_tend : Tendsto (fun m ↦ a * (z (φ m)).2.1 i - (z (φ m)).2.2 i) atTop
      (𝓝 (a * zBar.2.1 i - 0)) :=
    (tendsto_const_nhds.mul hlam_tend).sub heta_tend
  simp only [sub_zero] at hba_tend haa_tend
  filter_upwards [hba_tend.eventually (Ioi_mem_nhds (mul_pos hb hlam_pos)),
    haa_tend.eventually (Ioi_mem_nhds (mul_pos ha hlam_pos))] with m hbm ham
  simp only [gapMultLam_apply]
  exact neg_mul_scalarDGapGradLam_eq_zero_of_lt (sub_pos.mp hbm) (sub_pos.mp ham)

private lemma exists_subseq_norm_tendsto_atTop {V : Type*} [NormedAddCommGroup V]
    (f : ℕ → V) (hunbdd : ¬ Bornology.IsBounded (Set.range f)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ n, 0 < ‖f (ψ n)‖) ∧
      Tendsto (fun n ↦ ‖f (ψ n)‖) atTop atTop := by
  have hex : ∀ R : ℝ, ∃ m : ℕ, R < ‖f m‖ := by
    intro R
    by_contra h
    push Not at h
    apply hunbdd
    rw [Metric.isBounded_iff_subset_ball (0 : V)]
    refine ⟨max R 0 + 1, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith [h m, le_max_left R 0, le_max_right R 0]
  have hex_after : ∀ (k₀ : ℕ) (R : ℝ), ∃ m : ℕ, k₀ < m ∧ R < ‖f m‖ := by
    intro k₀ R
    by_contra h
    push Not at h
    let S : Finset ℕ := Finset.range (k₀ + 1)
    have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k₀)⟩
    let R' : ℝ := max R (S.sup' hSne fun m ↦ ‖f m‖)
    obtain ⟨m, hm⟩ := hex R'
    rcases lt_or_ge k₀ m with hgt | hle
    · have := h m hgt
      linarith [le_max_left R (S.sup' hSne fun m ↦ ‖f m‖)]
    · have hmS : m ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      have hle_sup := Finset.le_sup' (fun m ↦ ‖f m‖) hmS
      linarith [le_max_right R (S.sup' hSne fun m ↦ ‖f m‖)]
  let ψ : ℕ → ℕ := Nat.rec
    (Classical.choose (hex 0))
    (fun n prev ↦ Classical.choose (hex_after prev (n + 1 : ℝ)))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
    (Classical.choose_spec (hex_after (ψ n) (n + 1 : ℝ))).1
  have hψ_bound : ∀ n : ℕ, (n : ℝ) < ‖f (ψ n)‖ := by
    intro n
    cases n with
    | zero => simpa [ψ] using Classical.choose_spec (hex 0)
    | succ n =>
      have hspec := (Classical.choose_spec (hex_after (ψ n) (n + 1 : ℝ))).2
      push_cast
      exact hspec
  refine ⟨ψ, hψ_mono, fun n ↦ lt_of_le_of_lt (Nat.cast_nonneg n) (hψ_bound n), ?_⟩
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine ⟨N, fun n hn ↦ ?_⟩
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  linarith [hψ_bound n]

private lemma eq_zero_of_licq_limit {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {zBar : MPCCPoint nx nLam} (hf : P.IsFeasible zBar) (hlicq : P.HasMPCCLICQ zBar)
    {u : EuclideanSpace ℝ (Fin nh)} {v w : EuclideanSpace ℝ (Fin nLam)}
    (hstat : (∑ j : Fin nh, u j • fderiv ℝ (fun y ↦ P.h y j) zBar) -
      (∑ i : Fin nLam, v i • projLamCoord i) -
      (∑ i : Fin nLam, w i • projEtaCoord i) = 0)
    (hw : ∀ i ∈ activeLambda zBar, w i = 0)
    (hv : ∀ i ∈ activeEta zBar, v i = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  classical
  have hv_act : ∀ i : Fin nLam, i ∉ activeLambda zBar ∪ biactiveSet zBar → v i = 0 := by
    intro i hi
    rcases hf.2.mem_active_or_biactive i with h1 | h2 | h3
    · exact absurd (Finset.mem_union_left _ h1) hi
    · exact hv i h2
    · exact absurd (Finset.mem_union_right _ h3) hi
  have hw_act : ∀ i : Fin nLam, i ∉ activeEta zBar ∪ biactiveSet zBar → w i = 0 := by
    intro i hi
    rcases hf.2.mem_active_or_biactive i with h1 | h2 | h3
    · exact hw i h1
    · exact absurd (Finset.mem_union_left _ h2) hi
    · exact absurd (Finset.mem_union_right _ h3) hi
  let c : Fin nh ⊕
      ({i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar} ⊕
        {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar}) → ℝ :=
    Sum.elim (fun j ↦ u j) (Sum.elim (fun i ↦ -v i.1) (fun i ↦ -w i.1))
  have hsum_zero : ∑ k, c k •
      (Sum.elim (fun j : Fin nh ↦ fderiv ℝ (fun y ↦ P.h y j) zBar)
        (Sum.elim
          (fun i : {i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar} ↦
            (projLamCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam)))
          (fun i : {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar} ↦
            (projEtaCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam))))) k = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr]
    have hv_sub : (∑ i : {i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar},
        (-v i.1) • (projLamCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam))) =
        -(∑ i : Fin nLam, v i • projLamCoord i) := by
      rw [Finset.sum_coe_sort (activeLambda zBar ∪ biactiveSet zBar)
        (fun i ↦ (-v i) • projLamCoord i)]
      have hsub := Finset.sum_subset (f := fun i ↦ (-v i) • projLamCoord (nx := nx) i)
        (Finset.subset_univ (activeLambda zBar ∪ biactiveSet zBar))
        fun i _ hi ↦ by rw [hv_act i hi, neg_zero, zero_smul]
      rw [hsub, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ neg_smul (v i) (projLamCoord i)
    have hw_sub : (∑ i : {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar},
        (-w i.1) • (projEtaCoord i.1 : StrongDual ℝ (MPCCPoint nx nLam))) =
        -(∑ i : Fin nLam, w i • projEtaCoord i) := by
      rw [Finset.sum_coe_sort (activeEta zBar ∪ biactiveSet zBar)
        (fun i ↦ (-w i) • projEtaCoord i)]
      have hsub := Finset.sum_subset (f := fun i ↦ (-w i) • projEtaCoord (nx := nx) i)
        (Finset.subset_univ (activeEta zBar ∪ biactiveSet zBar))
        fun i _ hi ↦ by rw [hw_act i hi, neg_zero, zero_smul]
      rw [hsub, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ neg_smul (w i) (projEtaCoord i)
    rw [hv_sub, hw_sub, ← sub_eq_add_neg, ← add_sub_assoc]
    exact hstat
  have hc_zero := Fintype.linearIndependent_iff.mp hlicq c hsum_zero
  refine ⟨?_, ?_, ?_⟩
  · ext j; exact hc_zero (Sum.inl j)
  · ext i
    by_cases hi : i ∈ activeLambda zBar ∪ biactiveSet zBar
    · exact neg_eq_zero.mp (hc_zero (Sum.inr (Sum.inl ⟨i, hi⟩)))
    · exact hv_act i hi
  · ext i
    by_cases hi : i ∈ activeEta zBar ∪ biactiveSet zBar
    · exact neg_eq_zero.mp (hc_zero (Sum.inr (Sum.inr ⟨i, hi⟩)))
    · exact hw_act i hi

private lemma tendsto_finset_sum_of_add {ι V : Type*} [AddCommMonoid V] [TopologicalSpace V]
    [ContinuousAdd V] (s : Finset ι) {f : ι → ℕ → V} {g : ι → V}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Boundedness and subsequential convergence of multipliers to Clarke stationarity**
(`Theorem 2`, `root.tex`, eqs. `(22)`–`(37)`): under `MPCC-LICQ` at `zBar` and the assumptions of
`Lemma 1`, there exist per-iterate KKT multipliers `u^k` for `P_{gap}(μ^k)` such that the induced
multiplier sequence `(u^{φ(m)}, v^{φ(m)}, w^{φ(m)})` along the convergent subsequence `φ` is
bounded and admits a convergent subsequence `(uBar, vBar, wBar)` satisfying the Clarke stationarity
conditions at `zBar`. -/
theorem limitPoint_clarke_multipliers {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_tend : Tendsto μ atTop atTop)
    {z : ℕ → MPCCPoint nx nLam} (hstat : ∀ k, P.IsGapStationary a b (μ k) (z k))
    (hbdd : ∃ M : ℝ, ∀ k, |P.J (z k) + μ k * dGap a b (z k).2.1 (z k).2.2| ≤ M)
    {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    (hJ : ContDiff ℝ 1 P.J)
    (hh : ∀ j : Fin nh, ContDiff ℝ 1 (fun y ↦ P.h y j))
    (hlicq : P.HasMPCCLICQ zBar) :
    ∃ (u : ℕ → EuclideanSpace ℝ (Fin nh)) (ψ : ℕ → ℕ)
      (uBar : EuclideanSpace ℝ (Fin nh)) (vBar wBar : EuclideanSpace ℝ (Fin nLam)),
      (∀ k : ℕ, IsLC1NLPKKT P.J (fun y : MPCCPoint nx nLam ↦ μ k * dGap a b y.2.1 y.2.2)
        P.h (z k) (u k)) ∧
      Bornology.IsBounded (Set.range fun m : ℕ ↦
        (u (φ m), gapMultLam a b (μ (φ m)) (z (φ m)), gapMultEta a b (μ (φ m)) (z (φ m)))) ∧
      StrictMono ψ ∧
      Tendsto (fun m ↦ u (φ (ψ m))) atTop (𝓝 uBar) ∧
      Tendsto (fun m ↦ gapMultLam a b (μ (φ (ψ m))) (z (φ (ψ m)))) atTop (𝓝 vBar) ∧
      Tendsto (fun m ↦ gapMultEta a b (μ (φ (ψ m))) (z (φ (ψ m)))) atTop (𝓝 wBar) ∧
      P.IsFeasible zBar ∧
      fderiv ℝ P.J zBar + (∑ j : Fin nh, uBar j • fderiv ℝ (fun y ↦ P.h y j) zBar) -
        (∑ i : Fin nLam, vBar i • projLamCoord i) -
        (∑ i : Fin nLam, wBar i • projEtaCoord i) = 0 ∧
      (∀ i ∈ activeLambda zBar, wBar i = 0) ∧
      (∀ i ∈ activeEta zBar, vBar i = 0) ∧
      (∀ i ∈ biactiveSet zBar, 0 ≤ vBar i * wBar i) := by
  have hb : 0 < b := lt_trans ha hab
  have hh_cont : ContinuousAt P.h zBar := by
    have hdiff_pi : Differentiable ℝ (fun x ↦ (P.h x).ofLp) :=
      (contDiff_pi.mpr fun j ↦ hh j).differentiable one_ne_zero
    have heq : P.h = (WithLp.linearEquiv 2 ℝ (Fin nh → ℝ)).symm.toContinuousLinearMap ∘
        (fun x ↦ (P.h x).ofLp) := rfl
    rw [heq]
    exact ((WithLp.linearEquiv 2 ℝ (Fin nh → ℝ)).symm.toContinuousLinearMap.differentiable.comp
      hdiff_pi).continuous.continuousAt
  have hfeas : P.IsFeasible zBar :=
    limitPoint_isFeasible ha hab hμ_pos hμ_tend
      (fun k ↦ ((P.isGapStationary_iff_fderiv a b (μ k) (z k)).mp (hstat k)).1)
      hbdd hφ hz_sub hJ.continuous.continuousAt hh_cont
  choose u hu_eq using fun k ↦ ((P.isGapStationary_iff_fderiv a b (μ k) (z k)).mp (hstat k)).2.2.2
  have hu_kkt : ∀ k : ℕ, IsLC1NLPKKT P.J
      (fun y : MPCCPoint nx nLam ↦ μ k * dGap a b y.2.1 y.2.2) P.h (z k) (u k) := fun k ↦ by
    have hk := (P.isGapStationary_iff_fderiv a b (μ k) (z k)).mp (hstat k)
    have hJ_d : DifferentiableAt ℝ P.J (z k) := (hJ.differentiable one_ne_zero) (z k)
    have hpen_d : DifferentiableAt ℝ
        (fun y : MPCCPoint nx nLam ↦ μ k * dGap a b y.2.1 y.2.2) (z k) :=
      (((hasFDerivAt_dGap ha.ne' hb.ne' (z k).2).differentiableAt).comp (z k)
        differentiableAt_snd).const_mul (μ k)
    rw [isLC1NLPKKT_iff]
    refine ⟨hk.1, hJ_d, hpen_d, hk.2.2.1, ?_⟩
    simpa only [fderiv_fun_add hJ_d hpen_d] using hu_eq k
  have hweak_k : ∀ k : ℕ,
      fderiv ℝ P.J (z k) + (∑ j : Fin nh, u k j • fderiv ℝ (fun y ↦ P.h y j) (z k)) -
        (∑ i : Fin nLam, gapMultLam a b (μ k) (z k) i • projLamCoord i) -
        (∑ i : Fin nLam, gapMultEta a b (μ k) (z k) i • projEtaCoord i) = 0 := fun k ↦
    gap_stationarity_eq_weak_form ha.ne' hb.ne' (hu_eq k)
      ((hJ.differentiable one_ne_zero) (z k))
  have hw_ev : ∀ i ∈ activeLambda zBar,
      ∀ᶠ m in atTop, gapMultEta a b (μ (φ m)) (z (φ m)) i = 0 := fun i hi ↦
    eventually_gapMultEta_eq_zero_of_mem_activeLambda ha hab μ hz_sub hi
  have hv_ev : ∀ i ∈ activeEta zBar,
      ∀ᶠ m in atTop, gapMultLam a b (μ (φ m)) (z (φ m)) i = 0 := fun i hi ↦
    eventually_gapMultLam_eq_zero_of_mem_activeEta ha hab μ hz_sub hi
  let seq : ℕ → EuclideanSpace ℝ (Fin nh) × EuclideanSpace ℝ (Fin nLam) ×
      EuclideanSpace ℝ (Fin nLam) :=
    fun m ↦ (u (φ m), gapMultLam a b (μ (φ m)) (z (φ m)), gapMultEta a b (μ (φ m)) (z (φ m)))
  have hseq_bdd : Bornology.IsBounded (Set.range seq) := by
    by_contra hunbdd
    obtain ⟨ψ₁, hψ₁, hτ_pos, hτ_top⟩ := exists_subseq_norm_tendsto_atTop seq hunbdd
    let normSeq : ℕ → EuclideanSpace ℝ (Fin nh) × EuclideanSpace ℝ (Fin nLam) ×
        EuclideanSpace ℝ (Fin nLam) :=
      fun n ↦ (‖seq (ψ₁ n)‖)⁻¹ • seq (ψ₁ n)
    have hnormSeq_mem : ∀ n : ℕ, normSeq n ∈ Metric.sphere 0 1 := fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hτ_pos n)), inv_mul_cancel₀ (hτ_pos n).ne']
    obtain ⟨⟨uHat, vHat, wHat⟩, hunit_mem, χ, hχ, hunit_tend⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin nh) × EuclideanSpace ℝ (Fin nLam) ×
        EuclideanSpace ℝ (Fin nLam)) 1).tendsto_subseq hnormSeq_mem
    let idx : ℕ → ℕ := fun r ↦ φ (ψ₁ (χ r))
    have hidx_sub : Tendsto (z ∘ idx) atTop (𝓝 zBar) :=
      hz_sub.comp (hψ₁.tendsto_atTop.comp hχ.tendsto_atTop)
    have hτ_inv0 : Tendsto (fun r ↦ (‖seq (ψ₁ (χ r))‖)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hτ_top.comp hχ.tendsto_atTop)
    have hu_tend : Tendsto (fun r ↦ (‖seq (ψ₁ (χ r))‖)⁻¹ • u (idx r)) atTop (𝓝 uHat) :=
      continuous_fst.continuousAt.tendsto.comp hunit_tend
    have hv_tend : Tendsto (fun r ↦ (‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultLam a b (μ (idx r)) (z (idx r)))
        atTop (𝓝 vHat) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hunit_tend
    have hw_tend : Tendsto (fun r ↦ (‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultEta a b (μ (idx r)) (z (idx r)))
        atTop (𝓝 wHat) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hunit_tend
    have hJ_tend : Tendsto (fun r ↦ (‖seq (ψ₁ (χ r))‖)⁻¹ • fderiv ℝ P.J (z (idx r)))
        atTop (𝓝 0) := by
      have hfdJ := ((hJ.continuous_fderiv one_ne_zero).continuousAt.tendsto).comp hidx_sub
      simpa using hτ_inv0.smul hfdJ
    have hlim_stat : (∑ j : Fin nh, uHat j • fderiv ℝ (fun y ↦ P.h y j) zBar) -
        (∑ i : Fin nLam, vHat i • projLamCoord i) -
        (∑ i : Fin nLam, wHat i • projEtaCoord i) = 0 := by
      have hterm_h : Tendsto
          (fun r ↦ ∑ j : Fin nh,
            ((‖seq (ψ₁ (χ r))‖)⁻¹ • u (idx r)) j • fderiv ℝ (fun y ↦ P.h y j) (z (idx r)))
          atTop (𝓝 (∑ j : Fin nh, uHat j • fderiv ℝ (fun y ↦ P.h y j) zBar)) :=
        tendsto_finset_sum_of_add Finset.univ fun j _ ↦
          ((EuclideanSpace.proj j).continuous.continuousAt.tendsto.comp hu_tend).smul
            ((((hh j).continuous_fderiv one_ne_zero).continuousAt.tendsto).comp hidx_sub)
      have hterm_v : Tendsto
          (fun r ↦ ∑ i : Fin nLam,
            ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultLam a b (μ (idx r)) (z (idx r))) i •
              projLamCoord (nx := nx) i)
          atTop (𝓝 (∑ i : Fin nLam, vHat i • projLamCoord i)) :=
        tendsto_finset_sum_of_add Finset.univ fun i _ ↦
          ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hv_tend).smul
            tendsto_const_nhds
      have hterm_w : Tendsto
          (fun r ↦ ∑ i : Fin nLam,
            ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultEta a b (μ (idx r)) (z (idx r))) i •
              projEtaCoord (nx := nx) i)
          atTop (𝓝 (∑ i : Fin nLam, wHat i • projEtaCoord i)) :=
        tendsto_finset_sum_of_add Finset.univ fun i _ ↦
          ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hw_tend).smul
            tendsto_const_nhds
      have htot := ((hJ_tend.add hterm_h).sub hterm_v).sub hterm_w
      rw [zero_add] at htot
      have hzero_seq : ∀ r : ℕ,
          (‖seq (ψ₁ (χ r))‖)⁻¹ • fderiv ℝ P.J (z (idx r)) +
            (∑ j : Fin nh,
              ((‖seq (ψ₁ (χ r))‖)⁻¹ • u (idx r)) j • fderiv ℝ (fun y ↦ P.h y j) (z (idx r))) -
            (∑ i : Fin nLam,
              ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultLam a b (μ (idx r)) (z (idx r))) i •
                projLamCoord i) -
            (∑ i : Fin nLam,
              ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultEta a b (μ (idx r)) (z (idx r))) i •
                projEtaCoord i) = 0 := fun r ↦ by
        have hscaled := congrArg (fun L : StrongDual ℝ (MPCCPoint nx nLam) ↦
          (‖seq (ψ₁ (χ r))‖)⁻¹ • L) (hweak_k (idx r))
        simp only [smul_zero, smul_add, smul_sub, Finset.smul_sum, smul_smul] at hscaled ⊢
        exact hscaled
      exact tendsto_nhds_unique htot (tendsto_const_nhds.congr fun r ↦ (hzero_seq r).symm)
    have hwHat_zero : ∀ i ∈ activeLambda zBar, wHat i = 0 := fun i hi ↦ by
      have hev0 : ∀ᶠ r in atTop,
          ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultEta a b (μ (idx r)) (z (idx r))) i = 0 := by
        filter_upwards [(hψ₁.tendsto_atTop.comp hχ.tendsto_atTop).eventually (hw_ev i hi)] with r hr
        change ‖seq (ψ₁ (χ r))‖⁻¹ *
          (gapMultEta a b (μ (φ ((ψ₁ ∘ χ) r))) (z (φ ((ψ₁ ∘ χ) r)))).ofLp i = 0
        rw [hr, mul_zero]
      exact tendsto_nhds_unique
        ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hw_tend)
        (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
    have hvHat_zero : ∀ i ∈ activeEta zBar, vHat i = 0 := fun i hi ↦ by
      have hev0 : ∀ᶠ r in atTop,
          ((‖seq (ψ₁ (χ r))‖)⁻¹ • gapMultLam a b (μ (idx r)) (z (idx r))) i = 0 := by
        filter_upwards [(hψ₁.tendsto_atTop.comp hχ.tendsto_atTop).eventually (hv_ev i hi)] with r hr
        change ‖seq (ψ₁ (χ r))‖⁻¹ *
          (gapMultLam a b (μ (φ ((ψ₁ ∘ χ) r))) (z (φ ((ψ₁ ∘ χ) r)))).ofLp i = 0
        rw [hr, mul_zero]
      exact tendsto_nhds_unique
        ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hv_tend)
        (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
    obtain ⟨hu0, hv0, hw0⟩ := eq_zero_of_licq_limit hfeas hlicq hlim_stat hwHat_zero hvHat_zero
    rw [Metric.mem_sphere, dist_zero_right, hu0, hv0, hw0] at hunit_mem
    simp at hunit_mem
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin nh) ×
    EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam))).mp hseq_bdd
  obtain ⟨⟨uBar, vBar, wBar⟩, _, ψ, hψ, hlim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin nh) × EuclideanSpace ℝ (Fin nLam) ×
      EuclideanSpace ℝ (Fin nLam)) R).tendsto_subseq (fun m ↦ hR ⟨m, rfl⟩)
  have huBar_tend : Tendsto (fun m ↦ u (φ (ψ m))) atTop (𝓝 uBar) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hvBar_tend : Tendsto (fun m ↦ gapMultLam a b (μ (φ (ψ m))) (z (φ (ψ m)))) atTop (𝓝 vBar) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hwBar_tend : Tendsto (fun m ↦ gapMultEta a b (μ (φ (ψ m))) (z (φ (ψ m)))) atTop (𝓝 wBar) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hz_sub2 : Tendsto (fun m ↦ z (φ (ψ m))) atTop (𝓝 zBar) :=
    hz_sub.comp hψ.tendsto_atTop
  refine ⟨u, ψ, uBar, vBar, wBar, hu_kkt, hseq_bdd, hψ, huBar_tend, hvBar_tend, hwBar_tend,
    hfeas, ?_, ?_, ?_, ?_⟩
  · have hJ_fd := ((hJ.continuous_fderiv one_ne_zero).continuousAt.tendsto).comp hz_sub2
    have hh_fd : Tendsto
        (fun m ↦ ∑ j : Fin nh, u (φ (ψ m)) j • fderiv ℝ (fun y ↦ P.h y j) (z (φ (ψ m))))
        atTop (𝓝 (∑ j : Fin nh, uBar j • fderiv ℝ (fun y ↦ P.h y j) zBar)) :=
      tendsto_finset_sum_of_add Finset.univ fun j _ ↦
        ((EuclideanSpace.proj j).continuous.continuousAt.tendsto.comp huBar_tend).smul
          ((((hh j).continuous_fderiv one_ne_zero).continuousAt.tendsto).comp hz_sub2)
    have hv_fd : Tendsto
        (fun m ↦ ∑ i : Fin nLam,
          gapMultLam a b (μ (φ (ψ m))) (z (φ (ψ m))) i • projLamCoord (nx := nx) i)
        atTop (𝓝 (∑ i : Fin nLam, vBar i • projLamCoord i)) :=
      tendsto_finset_sum_of_add Finset.univ fun i _ ↦
        ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hvBar_tend).smul
          tendsto_const_nhds
    have hw_fd : Tendsto
        (fun m ↦ ∑ i : Fin nLam,
          gapMultEta a b (μ (φ (ψ m))) (z (φ (ψ m))) i • projEtaCoord (nx := nx) i)
        atTop (𝓝 (∑ i : Fin nLam, wBar i • projEtaCoord i)) :=
      tendsto_finset_sum_of_add Finset.univ fun i _ ↦
        ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hwBar_tend).smul
          tendsto_const_nhds
    exact tendsto_nhds_unique (((hJ_fd.add hh_fd).sub hv_fd).sub hw_fd)
      (tendsto_const_nhds.congr fun m ↦ (hweak_k (φ (ψ m))).symm)
  · intro i hi
    exact tendsto_nhds_unique
      ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hwBar_tend)
      (tendsto_const_nhds.congr' ((hψ.tendsto_atTop.eventually (hw_ev i hi)).mono fun _ h ↦ h.symm))
  · intro i hi
    exact tendsto_nhds_unique
      ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hvBar_tend)
      (tendsto_const_nhds.congr' ((hψ.tendsto_atTop.eventually (hv_ev i hi)).mono fun _ h ↦ h.symm))
  · intro i _
    refine ge_of_tendsto'
      (((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hvBar_tend).mul
        ((EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hwBar_tend)) fun m ↦ ?_
    change 0 ≤ (-μ (φ (ψ m)) * scalarDGapGradLam a b ((z (φ (ψ m))).2.1 i) ((z (φ (ψ m))).2.2 i)) *
      (-μ (φ (ψ m)) * scalarDGapGradEta a b ((z (φ (ψ m))).2.1 i) ((z (φ (ψ m))).2.2 i))
    have hprod := scalarDGapGradLam_mul_gradEta_nonneg ha hab
      (x := (z (φ (ψ m))).2.1 i) (y := (z (φ (ψ m))).2.2 i)
    nlinarith [mul_nonneg (mul_self_nonneg (μ (φ (ψ m)))) hprod]

/-- **Clarke stationarity of limit points** (`Theorem 2`, `root.tex`, eqs. `(22)`–`(37)`):
for `0 < a < b` and `μ^k → +∞`, any limit point `zBar` of stationary points `{z^k}` of
`P_{gap}(μ^k)` satisfying the boundedness condition of `Lemma 1` and `MPCC-LICQ` at `zBar` is a
Clarke stationary point of `P`. -/
theorem limitPoint_isClarkeStationary {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_tend : Tendsto μ atTop atTop)
    {z : ℕ → MPCCPoint nx nLam} (hstat : ∀ k, P.IsGapStationary a b (μ k) (z k))
    (hbdd : ∃ M : ℝ, ∀ k, |P.J (z k) + μ k * dGap a b (z k).2.1 (z k).2.2| ≤ M)
    {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    (hJ : ContDiff ℝ 1 P.J)
    (hh : ∀ j : Fin nh, ContDiff ℝ 1 (fun y ↦ P.h y j))
    (hlicq : P.HasMPCCLICQ zBar) :
    P.IsClarkeStationary zBar := by
  obtain ⟨_, _, uBar, vBar, wBar, _, _, _, _, _, _, hfeas, hstat_bar, hw_bar, hv_bar, hbi_bar⟩ :=
    limitPoint_clarke_multipliers ha hab hμ_pos hμ_tend hstat hbdd hφ hz_sub hJ hh hlicq
  exact ⟨hfeas, (hJ.differentiable one_ne_zero) zBar,
    fun j ↦ ((hh j).differentiable one_ne_zero) zBar,
    uBar, vBar, wBar, hstat_bar, hw_bar, hv_bar, hbi_bar⟩

end ClarkeLimit

/-! ### 3. Strong Stationarity of Limit Points (Theorem 3) -/

section StrongLimit

private lemma exists_uniform_rightInverse_of_mpccLICQ {nx nLam nh : ℕ}
    {P : MPCCProblem nx nLam nh} {zBar : MPCCPoint nx nLam}
    (hlicq : P.HasMPCCLICQ zBar)
    (hh : ∀ j : Fin nh, ContDiff ℝ 1 (fun y ↦ P.h y j))
    {zSeq : ℕ → MPCCPoint nx nLam} (hz_tend : Tendsto zSeq atTop (𝓝 zBar))
    (rhs : Fin nh ⊕
      ({i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar} ⊕
        {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar}) → ℝ) :
    ∃ C : ℝ, ∀ᶠ m in atTop, ∃ d : MPCCPoint nx nLam,
      ‖d‖ ≤ C ∧
      (∀ j : Fin nh, fderiv ℝ (fun y ↦ P.h y j) (zSeq m) d = rhs (Sum.inl j)) ∧
      (∀ i : {i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar},
        d.2.1 i.1 = rhs (Sum.inr (Sum.inl i))) ∧
      (∀ i : {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar},
        d.2.2 i.1 = rhs (Sum.inr (Sum.inr i))) := by
  classical
  let IBar := Fin nh ⊕
    ({i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar} ⊕
      {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar})
  let A : MPCCPoint nx nLam → MPCCPoint nx nLam →L[ℝ] (IBar → ℝ) := fun y ↦
    ContinuousLinearMap.pi fun k : IBar ↦
      match k with
      | Sum.inl j => fderiv ℝ (fun q ↦ P.h q j) y
      | Sum.inr (Sum.inl i) => projLamCoord i.1
      | Sum.inr (Sum.inr i) => projEtaCoord i.1
  have hA_surj : LinearMap.range (A zBar).toLinearMap = ⊤ := by
    by_contra hne
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range (A zBar).toLinearMap)
    have hWne : W ≠ ⊥ := by
      intro hbot
      rw [hbot] at hW
      have htop : LinearMap.range (A zBar).toLinearMap ⊔ ⊥ = ⊤ := hW.codisjoint.eq_top
      rw [sup_bot_eq] at htop
      exact hne htop
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hw₀_ne
    let pW : (IBar → ℝ) →ₗ[ℝ] W :=
      (LinearMap.snd ℝ (LinearMap.range (A zBar).toLinearMap) W).comp
        (Submodule.prodEquivOfIsCompl (LinearMap.range (A zBar).toLinearMap) W hW).symm.toLinearMap
    let c : (IBar → ℝ) →ₗ[ℝ] ℝ := ((LinearMap.proj r₀).comp W.subtype).comp pW
    have hc_range : ∀ v : MPCCPoint nx nLam, c (A zBar v) = 0 := by
      intro v
      have hmem : A zBar v ∈ LinearMap.range (A zBar).toLinearMap := ⟨v, rfl⟩
      have harg : (Submodule.prodEquivOfIsCompl (LinearMap.range (A zBar).toLinearMap) W hW)
          (⟨A zBar v, hmem⟩, 0) = A zBar v := add_zero _
      have hp : pW (A zBar v) = 0 := by
        dsimp [pW]
        rw [← harg, LinearEquiv.symm_apply_apply]
      simp [c, hp]
    have hcw₀ : c w₀ = w₀ r₀ := by
      have harg : (Submodule.prodEquivOfIsCompl (LinearMap.range (A zBar).toLinearMap) W hW)
          (0, ⟨w₀, hw₀_mem⟩) = w₀ := zero_add _
      have hp : pW w₀ = ⟨w₀, hw₀_mem⟩ := by
        dsimp [pW]
        conv_lhs => rw [← harg]
        rw [LinearEquiv.symm_apply_apply]
      simp [c, hp]
    let w : IBar → ℝ := fun k ↦ c (Pi.single k 1)
    have hw_zero : ∀ k : IBar, w k = 0 := by
      refine Fintype.linearIndependent_iff.mp hlicq w ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [FunLike.coe_sum, Finset.sum_apply, zero_apply]
      have hv_decomp : (A zBar v) = ∑ k : IBar, (A zBar v k) • Pi.single k (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply, mul_comm]
      have hcv : c (A zBar v) = 0 := hc_range v
      rw [hv_decomp, map_sum] at hcv
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hcv
      rw [smul_apply, smul_eq_mul, map_smul, smul_eq_mul]
      dsimp [w]
      rcases k with j | i | i <;> simp [A, mul_comm]
    have hcw₀_zero : c w₀ = 0 := by
      have hw₀_decomp : w₀ = ∑ k : IBar, w₀ k • Pi.single k (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      rw [hw₀_decomp, map_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [smul_eq_mul, hw_zero k, w]
    exact hr₀ (hcw₀.symm.trans hcw₀_zero)
  obtain ⟨R_lin, hR_lin⟩ := LinearMap.exists_rightInverse_of_surjective _ hA_surj
  let R : (IBar → ℝ) →L[ℝ] MPCCPoint nx nLam := LinearMap.toContinuousLinearMap R_lin
  have hAR : (A zBar).comp R = 1 := by
    refine ContinuousLinearMap.ext fun u ↦ funext fun r ↦ ?_
    have h1 := congrArg (fun f : (IBar → ℝ) →ₗ[ℝ] (IBar → ℝ) ↦ f u r) hR_lin
    simpa [A, R] using h1
  let M : ℕ → (IBar → ℝ) →L[ℝ] (IBar → ℝ) := fun m ↦ (A (zSeq m)).comp R
  have hM_col_tend : ∀ k : IBar, Tendsto (fun m ↦ M m (Pi.single k 1)) atTop
      (𝓝 ((1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)) (Pi.single k 1))) := by
    intro k
    rw [tendsto_pi_nhds]
    intro r
    rcases r with j | i | i
    · have hfd : Tendsto (fun m ↦ fderiv ℝ (fun q ↦ P.h q j) (zSeq m)) atTop
          (𝓝 (fderiv ℝ (fun q ↦ P.h q j) zBar)) :=
        (((hh j).continuous_fderiv one_ne_zero).continuousAt.tendsto).comp hz_tend
      have heval : Tendsto (fun m ↦ fderiv ℝ (fun q ↦ P.h q j) (zSeq m) (R (Pi.single k 1))) atTop
          (𝓝 (fderiv ℝ (fun q ↦ P.h q j) zBar (R (Pi.single k 1)))) :=
        ((ContinuousLinearMap.apply ℝ ℝ (R (Pi.single k 1))).continuous.continuousAt.tendsto).comp
          hfd
      have hbar : fderiv ℝ (fun q ↦ P.h q j) zBar (R (Pi.single k 1)) =
          (1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)) (Pi.single k 1) (Sum.inl j) := by
        have := congr_fun
          (congrArg (fun T : (IBar → ℝ) →L[ℝ] (IBar → ℝ) ↦ T (Pi.single k 1)) hAR) (Sum.inl j)
        simpa [A] using this
      simpa [M, A, hbar] using heval
    · have hbar : (R (Pi.single k 1)).2.1 i.1 =
          (1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)) (Pi.single k 1) (Sum.inr (Sum.inl i)) := by
        have := congr_fun
          (congrArg (fun T : (IBar → ℝ) →L[ℝ] (IBar → ℝ) ↦ T (Pi.single k 1)) hAR)
          (Sum.inr (Sum.inl i))
        simpa [A] using this
      simp [M, A, hbar]
    · have hbar : (R (Pi.single k 1)).2.2 i.1 =
          (1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)) (Pi.single k 1) (Sum.inr (Sum.inr i)) := by
        have := congr_fun
          (congrArg (fun T : (IBar → ℝ) →L[ℝ] (IBar → ℝ) ↦ T (Pi.single k 1)) hAR)
          (Sum.inr (Sum.inr i))
        simpa [A] using this
      simp [M, A, hbar]
  have hM_decomp : ∀ T : (IBar → ℝ) →L[ℝ] (IBar → ℝ),
      T = ∑ k : IBar,
        (ContinuousLinearMap.smulRightL ℝ (IBar → ℝ) (IBar → ℝ)
          (ContinuousLinearMap.proj k)) (T (Pi.single k 1)) := by
    intro T
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have hu : u = ∑ k : IBar, u k • Pi.single k (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
    rfl
  have hM_tend : Tendsto M atTop (𝓝 (1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))) := by
    have hsum : ∀ s : Finset IBar, Tendsto
        (fun m ↦ ∑ k ∈ s,
          (ContinuousLinearMap.smulRightL ℝ (IBar → ℝ) (IBar → ℝ)
            (ContinuousLinearMap.proj k)) (M m (Pi.single k 1)))
        atTop
        (𝓝 (∑ k ∈ s,
          (ContinuousLinearMap.smulRightL ℝ (IBar → ℝ) (IBar → ℝ)
            (ContinuousLinearMap.proj k))
            ((1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)) (Pi.single k 1)))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (((ContinuousLinearMap.smulRightL ℝ (IBar → ℝ) (IBar → ℝ)
          (ContinuousLinearMap.proj a)).continuous.continuousAt.tendsto).comp
          (hM_col_tend a)).add ih
    simpa only [← hM_decomp] using hsum Finset.univ
  have hM_unit : ∀ᶠ m in atTop, IsUnit (M m) :=
    hM_tend.eventually (Units.isOpen.mem_nhds isUnit_one)
  have hM_near : ∀ᶠ m in atTop, ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)) - M m‖ ≤ 1 / 2 := by
    have hsub : Tendsto (fun m ↦ (1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)) - M m) atTop
        (𝓝 (0 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))) := by
      simpa using (tendsto_const_nhds (x := (1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ)))).sub hM_tend
    filter_upwards [hsub.norm.eventually
      (gt_mem_nhds (by norm_num : ‖(0 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖ < 1 / 2))] with m hm
    exact hm.le
  refine ⟨‖R‖ * (2 * ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖) * ‖rhs‖, ?_⟩
  filter_upwards [hM_unit, hM_near] with m hunit hnear
  let um : ((IBar → ℝ) →L[ℝ] (IBar → ℝ))ˣ := hunit.unit
  let uminv : (IBar → ℝ) →L[ℝ] (IBar → ℝ) := ↑(um⁻¹)
  have hmul_inv : M m * uminv = 1 := um.mul_inv
  have hinv_id : uminv = 1 + (1 - M m) * uminv := by
    calc uminv = 1 * uminv := (one_mul _).symm
      _ = (M m + (1 - M m)) * uminv := by rw [add_sub_cancel]
      _ = M m * uminv + (1 - M m) * uminv := add_mul _ _ _
      _ = 1 + (1 - M m) * uminv := by rw [hmul_inv]
  have hinv_norm : ‖uminv‖ ≤ 2 * ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖ := by
    have htri : ‖uminv‖ ≤ ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖ + ‖1 - M m‖ * ‖uminv‖ := by
      have h1 : ‖uminv‖ ≤ ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖ + ‖(1 - M m) * uminv‖ := by
        calc ‖uminv‖ = ‖1 + (1 - M m) * uminv‖ := congrArg norm hinv_id
          _ ≤ ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖ + ‖(1 - M m) * uminv‖ := norm_add_le _ _
      linarith [norm_mul_le (1 - M m) uminv]
    have hhalf : ‖1 - M m‖ * ‖uminv‖ ≤ (1 / 2) * ‖uminv‖ :=
      mul_le_mul_of_nonneg_right hnear (norm_nonneg _)
    linarith
  refine ⟨R (uminv rhs), ?_, ?_, ?_, ?_⟩
  · calc ‖R (uminv rhs)‖
        ≤ ‖R‖ * ‖uminv rhs‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (‖uminv‖ * ‖rhs‖) :=
          mul_le_mul_of_nonneg_left (uminv.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖R‖ * ((2 * ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖) * ‖rhs‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_norm (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖R‖ * (2 * ‖(1 : (IBar → ℝ) →L[ℝ] (IBar → ℝ))‖) * ‖rhs‖ := by ring
  · intro j
    have hsol : A (zSeq m) (R (uminv rhs)) = rhs := by
      change (M m * uminv) rhs = rhs
      rw [hmul_inv]
      rfl
    exact congr_fun hsol (Sum.inl j)
  · intro i
    have hsol : A (zSeq m) (R (uminv rhs)) = rhs := by
      change (M m * uminv) rhs = rhs
      rw [hmul_inv]
      rfl
    exact congr_fun hsol (Sum.inr (Sum.inl i))
  · intro i
    have hsol : A (zSeq m) (R (uminv rhs)) = rhs := by
      change (M m * uminv) rhs = rhs
      rw [hmul_inv]
      rfl
    exact congr_fun hsol (Sum.inr (Sum.inr i))

private noncomputable def projLamEta {nx nLam : ℕ} :
    MPCCPoint nx nLam →L[ℝ] EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) :=
  ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nx))
    (EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam))

private lemma eventually_hessian_quad_bdd {nx nLam : ℕ} {f : MPCCPoint nx nLam → ℝ}
    (hf : ContDiff ℝ 2 f) {zSeq : ℕ → MPCCPoint nx nLam} {zBar : MPCCPoint nx nLam}
    (hz : Tendsto zSeq atTop (𝓝 zBar)) (C : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ m in atTop, ∀ d : MPCCPoint nx nLam, ‖d‖ ≤ C →
      |fderiv ℝ (fderiv ℝ f) (zSeq m) d d| ≤ M := by
  let B := ‖fderiv ℝ (fderiv ℝ f) zBar‖ + 1
  refine ⟨B * max C 0 ^ 2, mul_nonneg (by positivity) (sq_nonneg _), ?_⟩
  have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ f)) zBar :=
    ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).continuousAt
  have hbdd := ((hcont.tendsto.comp hz).norm).eventually (Iic_mem_nhds (by linarith : _ < B))
  filter_upwards [hbdd] with m hm d hd
  have hd_le : ‖d‖ ≤ max C 0 := hd.trans (le_max_left C 0)
  calc |fderiv ℝ (fderiv ℝ f) (zSeq m) d d|
      ≤ ‖fderiv ℝ (fderiv ℝ f) (zSeq m) d‖ * ‖d‖ := (fderiv ℝ (fderiv ℝ f) (zSeq m) d).le_opNorm d
    _ ≤ (‖fderiv ℝ (fderiv ℝ f) (zSeq m)‖ * ‖d‖) * ‖d‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) (zSeq m)).le_opNorm d) (norm_nonneg d)
    _ = ‖fderiv ℝ (fderiv ℝ f) (zSeq m)‖ * ‖d‖ ^ 2 := by ring
    _ ≤ B * max C 0 ^ 2 :=
        mul_le_mul hm (sq_le_sq' (by linarith [norm_nonneg d]) hd_le) (sq_nonneg _) (by positivity)

private lemma strongLimit_contradiction_setup {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_tend : Tendsto μ atTop atTop)
    {z : ℕ → MPCCPoint nx nLam} (hstat : ∀ k, P.IsGapStationary a b (μ k) (z k))
    (hbdd : ∃ M : ℝ, ∀ k, |P.J (z k) + μ k * dGap a b (z k).2.1 (z k).2.2| ≤ M)
    {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    (hJ : ContDiff ℝ 2 P.J)
    (hh : ∀ j : Fin nh, ContDiff ℝ 1 (fun y ↦ P.h y j))
    (hlicq : P.HasMPCCLICQ zBar)
    (hulsc : P.HasULSC zBar)
    (hnot_strong : ¬ P.IsStronglyStationary zBar) :
    ∃ (ρ : ℕ → ℕ) (vBar wBar : EuclideanSpace ℝ (Fin nLam))
      (J2 : Finset (Fin nLam)) (i₀ : Fin nLam) (C M_J : ℝ),
      i₀ ∈ J2 ∧
      Tendsto (fun m ↦ z (ρ m)) atTop (𝓝 zBar) ∧
      Tendsto (fun m ↦ μ (ρ m)) atTop atTop ∧
      Tendsto (fun m ↦ gapMultLam a b (μ (ρ m)) (z (ρ m))) atTop (𝓝 vBar) ∧
      Tendsto (fun m ↦ gapMultEta a b (μ (ρ m)) (z (ρ m))) atTop (𝓝 wBar) ∧
      0 ≤ M_J ∧
      ∀ᶠ m in atTop, ∃ d : MPCCPoint nx nLam,
        d ∈ criticalCone P.h (z (ρ m)) ∧
        ‖d‖ ≤ C ∧
        (∀ j : Fin nh, fderiv ℝ (fun y ↦ P.h y j) (z (ρ m)) d = 0) ∧
        (∑ i : Fin nLam,
          (secondDirDeriv (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2)
              ((z (ρ m)).2.1 i, (z (ρ m)).2.2 i) (d.2.1 i, d.2.2 i) (d.2.1 i, d.2.2 i) -
            firstDirDeriv (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2)
              ((z (ρ m)).2.1 i, (z (ρ m)).2.2 i) (d.2.1 i, d.2.2 i)) =
          (J2.card : ℝ) *
            (-(a / 2) * (1 : ℝ) ^ 2 + (1 : ℝ) * (-1 : ℝ) - (1 / (2 * b)) * (-1 : ℝ) ^ 2)) ∧
        |fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) d d| ≤ M_J := by
  classical
  have hb : 0 < b := lt_trans ha hab
  obtain ⟨_, ψ, uBar, vBar, wBar, _, _, hψ, _, hvBar_tend, hwBar_tend,
    hfeas, hstat_bar, hw_bar, hv_bar, hbi_bar⟩ :=
    limitPoint_clarke_multipliers ha hab hμ_pos hμ_tend hstat hbdd hφ hz_sub
      (hJ.of_le (by norm_num)) hh hlicq
  rcases hulsc with ⟨_, _, _, uU, vU, wU, hstatU, hwU, hvU, hbiU⟩
  obtain ⟨_, hv_eq, hw_eq⟩ :=
    hlicq.unique_multipliers hfeas hstat_bar hw_bar hv_bar hstatU hwU hvU
  have hbi_ne : ∀ i ∈ biactiveSet zBar, vBar i * wBar i ≠ 0 := by
    intro i hi; rw [hv_eq, hw_eq]; exact hbiU i hi
  have hex_neg : ∃ i₀ ∈ biactiveSet zBar, vBar i₀ < 0 ∧ wBar i₀ < 0 := by
    by_contra hall
    push Not at hall
    apply hnot_strong
    refine ⟨hfeas, (hJ.differentiable (by norm_num)) zBar,
      fun j ↦ ((hh j).differentiable one_ne_zero) zBar,
      uBar, vBar, wBar, hstat_bar, hw_bar, hv_bar, fun i hi ↦ ?_⟩
    have hprod_nonneg : 0 ≤ vBar i * wBar i := hbi_bar i hi
    have hprod_ne : vBar i * wBar i ≠ 0 := hbi_ne i hi
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod_ne) with hv_neg | hv_pos
    · have hw_nonneg : 0 ≤ wBar i := hall i hi hv_neg
      exact absurd (le_antisymm (mul_nonpos_of_nonpos_of_nonneg hv_neg.le hw_nonneg) hprod_nonneg)
        hprod_ne
    · have hw_nonneg : 0 ≤ wBar i := by
        by_contra hw_lt; push Not at hw_lt
        linarith [mul_neg_of_pos_of_neg hv_pos hw_lt]
      exact ⟨hv_pos.le, hw_nonneg⟩
  obtain ⟨i₀, hi₀_bi, hv₀_neg, hw₀_neg⟩ := hex_neg
  let J2 : Finset (Fin nLam) := (biactiveSet zBar).filter fun i ↦ vBar i < 0 ∧ wBar i < 0
  let J4 : Finset (Fin nLam) := (biactiveSet zBar).filter fun i ↦ 0 < vBar i ∧ 0 < wBar i
  have hi₀_J2 : i₀ ∈ J2 := Finset.mem_filter.mpr ⟨hi₀_bi, hv₀_neg, hw₀_neg⟩
  have hbi_split : ∀ i ∈ biactiveSet zBar, i ∈ J2 ∨ i ∈ J4 := by
    intro i hi
    have hprod_pos : 0 < vBar i * wBar i := lt_of_le_of_ne (hbi_bar i hi) (hbi_ne i hi).symm
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod_pos with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact Or.inr (Finset.mem_filter.mpr ⟨hi, hv, hw⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi, hv, hw⟩)
  let ρ : ℕ → ℕ := fun m ↦ φ (ψ m)
  have hz_ρ : Tendsto (fun m ↦ z (ρ m)) atTop (𝓝 zBar) := hz_sub.comp hψ.tendsto_atTop
  have hμ_ρ : Tendsto (fun m ↦ μ (ρ m)) atTop atTop :=
    hμ_tend.comp (hφ.comp hψ).tendsto_atTop
  let IBar := Fin nh ⊕
    ({i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar} ⊕
      {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar})
  let rhs : IBar → ℝ :=
    Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun i ↦ if i.1 ∈ J2 then 1 else 0) (fun i ↦ if i.1 ∈ J2 then -1 else 0))
  obtain ⟨C, hd_ev⟩ := exists_uniform_rightInverse_of_mpccLICQ hlicq hh hz_ρ rhs
  have hJ2_reg : ∀ᶠ m in atTop, ∀ i ∈ J2,
      (z (ρ m)).2.2 i < b * (z (ρ m)).2.1 i ∧ a * (z (ρ m)).2.1 i < (z (ρ m)).2.2 i := by
    rw [eventually_all_finset]; intro i hi
    obtain ⟨_, hv_lt, hw_lt⟩ := Finset.mem_filter.mp hi
    have hvi := (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hvBar_tend
    have hwi := (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hwBar_tend
    filter_upwards [hvi.eventually (Iio_mem_nhds hv_lt),
      hwi.eventually (Iio_mem_nhds hw_lt)] with m hvm hwm
    exact (neg_mul_scalarDGapGrad_lt_zero_iff ha hab (hμ_pos (ρ m))).mp ⟨hvm, hwm⟩
  have hJ4_reg : ∀ᶠ m in atTop, ∀ i ∈ J4,
      b * (z (ρ m)).2.1 i < (z (ρ m)).2.2 i ∧ (z (ρ m)).2.2 i < a * (z (ρ m)).2.1 i := by
    rw [eventually_all_finset]; intro i hi
    obtain ⟨_, hv_gt, hw_gt⟩ := Finset.mem_filter.mp hi
    have hvi := (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hvBar_tend
    have hwi := (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hwBar_tend
    filter_upwards [hvi.eventually (Ioi_mem_nhds hv_gt),
      hwi.eventually (Ioi_mem_nhds hw_gt)] with m hvm hwm
    exact (neg_mul_scalarDGapGrad_pos_iff ha hab (hμ_pos (ρ m))).mp ⟨hvm, hwm⟩
  have hIL_reg : ∀ᶠ m in atTop, ∀ i ∈ activeLambda zBar,
      b * (z (ρ m)).2.1 i < (z (ρ m)).2.2 i ∧ a * (z (ρ m)).2.1 i < (z (ρ m)).2.2 i := by
    rw [eventually_all_finset]; intro i hi
    obtain ⟨hlam0, heta_pos⟩ := (mem_activeLambda_iff zBar i).mp hi
    have hlam_t : Tendsto (fun m ↦ (z (ρ m)).2.1 i) atTop (𝓝 0) := by
      rw [← hlam0]; exact (projLamCoord i).continuous.continuousAt.tendsto.comp hz_ρ
    have heta_t := (projEtaCoord i).continuous.continuousAt.tendsto.comp hz_ρ
    have hb_t : Tendsto (fun m ↦ (z (ρ m)).2.2 i - b * (z (ρ m)).2.1 i) atTop (𝓝 (zBar.2.2 i)) := by
      simpa using heta_t.sub (tendsto_const_nhds.mul hlam_t)
    have ha_t : Tendsto (fun m ↦ (z (ρ m)).2.2 i - a * (z (ρ m)).2.1 i) atTop (𝓝 (zBar.2.2 i)) := by
      simpa using heta_t.sub (tendsto_const_nhds.mul hlam_t)
    filter_upwards [hb_t.eventually (Ioi_mem_nhds heta_pos),
      ha_t.eventually (Ioi_mem_nhds heta_pos)] with m hbm ham
    exact ⟨sub_pos.mp hbm, sub_pos.mp ham⟩
  have hIE_reg : ∀ᶠ m in atTop, ∀ i ∈ activeEta zBar,
      (z (ρ m)).2.2 i < b * (z (ρ m)).2.1 i ∧ (z (ρ m)).2.2 i < a * (z (ρ m)).2.1 i := by
    rw [eventually_all_finset]; intro i hi
    obtain ⟨hlam_pos, heta0⟩ := (mem_activeEta_iff zBar i).mp hi
    have hlam_t := (projLamCoord i).continuous.continuousAt.tendsto.comp hz_ρ
    have heta_t : Tendsto (fun m ↦ (z (ρ m)).2.2 i) atTop (𝓝 0) := by
      rw [← heta0]; exact (projEtaCoord i).continuous.continuousAt.tendsto.comp hz_ρ
    have hb_t : Tendsto (fun m ↦ b * (z (ρ m)).2.1 i - (z (ρ m)).2.2 i) atTop
        (𝓝 (b * zBar.2.1 i)) := by
      simpa using (tendsto_const_nhds.mul hlam_t).sub heta_t
    have ha_t : Tendsto (fun m ↦ a * (z (ρ m)).2.1 i - (z (ρ m)).2.2 i) atTop
        (𝓝 (a * zBar.2.1 i)) := by
      simpa using (tendsto_const_nhds.mul hlam_t).sub heta_t
    filter_upwards [hb_t.eventually (Ioi_mem_nhds (mul_pos hb hlam_pos)),
      ha_t.eventually (Ioi_mem_nhds (mul_pos ha hlam_pos))] with m hbm ham
    exact ⟨sub_pos.mp hbm, sub_pos.mp ham⟩
  obtain ⟨M_J, hMJ_nonneg, hJ_quad_ev⟩ := eventually_hessian_quad_bdd hJ hz_ρ C
  refine ⟨ρ, vBar, wBar, J2, i₀, C, M_J, hi₀_J2, hz_ρ, hμ_ρ, hvBar_tend, hwBar_tend,
    hMJ_nonneg, ?_⟩
  filter_upwards [hd_ev, hJ2_reg, hJ4_reg, hIL_reg, hIE_reg, hJ_quad_ev] with
    m ⟨d, hd_norm, hd_h, hd_lam, hd_eta⟩ hJ2m hJ4m hILm hIEm hJm
  refine ⟨d, ?_, hd_norm, fun j ↦ by simpa [rhs] using hd_h j, ?_, hJm d hd_norm⟩
  · rw [mem_criticalCone_iff]
    have hh_pi : DifferentiableAt ℝ (fun y ↦ (P.h y).ofLp) (z (ρ m)) :=
      ((contDiff_pi.mpr fun k ↦ hh k).differentiable one_ne_zero) (z (ρ m))
    have hh_diff : DifferentiableAt ℝ P.h (z (ρ m)) :=
      ((WithLp.linearEquiv 2 ℝ (Fin nh → ℝ)).symm.toContinuousLinearMap.differentiableAt.comp
        (z (ρ m)) hh_pi)
    refine ⟨hh_diff, ?_⟩
    ext j
    let projEucl : EuclideanSpace ℝ (Fin nh) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) j).comp
        (WithLp.linearEquiv 2 ℝ (Fin nh → ℝ)).toContinuousLinearMap
    have hcomp : HasFDerivAt (fun y ↦ (P.h y).ofLp j)
        (projEucl.comp (fderiv ℝ P.h (z (ρ m)))) (z (ρ m)) :=
      projEucl.hasFDerivAt.comp (z (ρ m)) hh_diff.hasFDerivAt
    have hj := hd_h j
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply] at hj
    simpa [projEucl, rhs] using hj
  · have hterm : ∀ i : Fin nLam,
        (secondDirDeriv (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2)
            ((z (ρ m)).2.1 i, (z (ρ m)).2.2 i) (d.2.1 i, d.2.2 i) (d.2.1 i, d.2.2 i) -
          firstDirDeriv (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2)
            ((z (ρ m)).2.1 i, (z (ρ m)).2.2 i) (d.2.1 i, d.2.2 i)) =
        if i ∈ J2 then -(a / 2) * (1 : ℝ) ^ 2 + (1 : ℝ) * (-1 : ℝ) - (1 / (2 * b)) * (-1 : ℝ) ^ 2
        else 0 := by
      intro i
      rcases hfeas.2.mem_active_or_biactive i with hiL | hiE | hiB
      · have hi_notJ2 : i ∉ J2 := fun hm ↦ by
          have hbi := (Finset.mem_filter.mp hm).1
          linarith [((mem_activeLambda_iff zBar i).mp hiL).2,
            ((mem_biactiveSet_iff zBar i).mp hbi).2]
        have hd0 : d.2.1 i = 0 := by
          simpa [rhs, hi_notJ2] using hd_lam ⟨i, Finset.mem_union_left _ hiL⟩
        obtain ⟨hbm, ham⟩ := hILm i hiL
        rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv_gt_gt ha.ne' hb.ne' hbm ham, hd0]
        simp [hi_notJ2]
      · have hi_notJ2 : i ∉ J2 := fun hm ↦ by
          have hbi := (Finset.mem_filter.mp hm).1
          linarith [((mem_activeEta_iff zBar i).mp hiE).1,
            ((mem_biactiveSet_iff zBar i).mp hbi).1]
        have hd0 : d.2.2 i = 0 := by
          simpa [rhs, hi_notJ2] using hd_eta ⟨i, Finset.mem_union_left _ hiE⟩
        obtain ⟨hbm, ham⟩ := hIEm i hiE
        rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv_lt_lt ha.ne' hb.ne' hbm ham, hd0]
        simp [hi_notJ2]
      · rcases hbi_split i hiB with hi2 | hi4
        · have hd1 : d.2.1 i = 1 := by
            simpa [rhs, hi2] using hd_lam ⟨i, Finset.mem_union_right _ hiB⟩
          have hd2 : d.2.2 i = -1 := by
            simpa [rhs, hi2] using hd_eta ⟨i, Finset.mem_union_right _ hiB⟩
          obtain ⟨hbm, ham⟩ := hJ2m i hi2
          rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv_lt_gt ha.ne' hb.ne' hbm ham, hd1, hd2]
          simp [hi2]
        · have hi_notJ2 : i ∉ J2 := fun hm ↦ by
            linarith [(Finset.mem_filter.mp hm).2.1, (Finset.mem_filter.mp hi4).2.1]
          have hd1 : d.2.1 i = 0 := by
            simpa [rhs, hi_notJ2] using hd_lam ⟨i, Finset.mem_union_right _ hiB⟩
          have hd2 : d.2.2 i = 0 := by
            simpa [rhs, hi_notJ2] using hd_eta ⟨i, Finset.mem_union_right _ hiB⟩
          obtain ⟨hbm, ham⟩ := hJ4m i hi4
          rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv_gt_lt ha.ne' hb.ne' hbm ham, hd1, hd2]
          simp [hi_notJ2]
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- **Strong stationarity of limit points** (`Theorem 3`, `root.tex:572-693`, eqs. `(38)`–`(43)`):
if `0 < a < b`, `μ^k → +∞`, `z^k` satisfies both first-order stationarity and the objective-only
second-order necessary condition of `P_{gap}(μ^k)` (`root.tex`, eq. `(39)`), the boundedness
condition of `Lemma 1` holds, and both `MPCC-LICQ` and `ULSC` hold at a limit point `zBar`, then
`zBar` is a strongly stationary point of `P`. See `limitPoint_isStronglyStationary_lagrangian` for
the repaired Lagrangian second-order condition on general nonlinear `C^2` constraints. -/
theorem limitPoint_isStronglyStationary {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_tend : Tendsto μ atTop atTop)
    {z : ℕ → MPCCPoint nx nLam} (hstat : ∀ k, P.IsGapStationary a b (μ k) (z k))
    (hsonc : ∀ k : ℕ, ∀ d ∈ criticalCone P.h (z k),
      0 ≤ secondDirDeriv (fun y : MPCCPoint nx nLam ↦ P.J y + μ k * dGap a b y.2.1 y.2.2)
        (z k) d d)
    (hbdd : ∃ M : ℝ, ∀ k, |P.J (z k) + μ k * dGap a b (z k).2.1 (z k).2.2| ≤ M)
    {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    (hJ : ContDiff ℝ 2 P.J)
    (hh : ∀ j : Fin nh, ContDiff ℝ 1 (fun y ↦ P.h y j))
    (hlicq : P.HasMPCCLICQ zBar)
    (hulsc : P.HasULSC zBar) :
    P.IsStronglyStationary zBar := by
  have hb : 0 < b := lt_trans ha hab
  by_contra hnot_strong
  obtain ⟨ρ, _, _, J2, i₀, C, M_J, hi₀_J2, _, hμ_ρ, _, _, _, hev⟩ :=
    strongLimit_contradiction_setup ha hab hμ_pos hμ_tend hstat hbdd hφ hz_sub hJ hh hlicq
      hulsc hnot_strong
  let c₀ : ℝ := -(a / 2) * (1 : ℝ) ^ 2 + (1 : ℝ) * (-1 : ℝ) - (1 / (2 * b)) * (-1 : ℝ) ^ 2
  have hc₀_neg : c₀ < 0 := wedge2_quad_neg ha hab (by norm_num)
  have hcontra_ev : ∀ᶠ m in atTop, μ (ρ m) * c₀ + (1 / 2 : ℝ) * M_J < 0 :=
    ((Tendsto.atTop_mul_const_of_neg hc₀_neg hμ_ρ).atBot_add tendsto_const_nhds).eventually
      (eventually_lt_atBot (0 : ℝ))
  obtain ⟨m, ⟨d, hd_cone, _, hhd_zero, hsum_eq, hJm⟩, hnegm⟩ := (hev.and hcontra_ev).exists
  have hstat_d : fderiv ℝ P.J (z (ρ m)) d +
      μ (ρ m) * fderiv ℝ (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2) (z (ρ m)) d = 0 := by
    obtain ⟨_, _, _, uk, huk⟩ :=
      (P.isGapStationary_iff_fderiv a b (μ (ρ m)) (z (ρ m))).mp (hstat (ρ m))
    have hpen_diff : DifferentiableAt ℝ
        (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2) (z (ρ m)) :=
      ((hasFDerivAt_dGap ha.ne' hb.ne' (z (ρ m)).2).differentiableAt).comp (z (ρ m))
        projLamEta.differentiableAt
    have h0 := congrArg (fun L : StrongDual ℝ (MPCCPoint nx nLam) ↦ L d) huk
    simp only [add_apply, sum_apply, smul_apply, zero_apply, smul_eq_mul] at h0
    rw [fderiv_fun_add ((hJ.differentiable (by norm_num)) (z (ρ m)))
        (hpen_diff.const_mul (μ (ρ m))),
      fderiv_const_mul hpen_diff, add_apply, smul_apply, smul_eq_mul] at h0
    have hsum0 : (∑ j : Fin nh, uk j * fderiv ℝ (fun y ↦ P.h y j) (z (ρ m)) d) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hhd_zero j, mul_zero]
    linarith
  have hcard_ge1 : (1 : ℝ) ≤ (J2.card : ℝ) :=
    Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨i₀, hi₀_J2⟩)
  have hsum_le_c0 : (J2.card : ℝ) * c₀ ≤ c₀ := by nlinarith
  have hquad_J : (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) d d ≤ (1 / 2 : ℝ) * M_J := by
    linarith [(abs_le.mp hJm).2]
  have h2nd := hsonc (ρ m) d hd_cone
  rw [secondDirDeriv_gapObj ha.ne' hb.ne' hJ.contDiffAt hstat_d, hsum_eq] at h2nd
  have hμ_nonneg : 0 ≤ μ (ρ m) := (hμ_pos (ρ m)).le
  dsimp [c₀] at hnegm hsum_le_c0
  nlinarith

private lemma eventually_linearIndependent_fderiv_h_of_mpccLICQ {nx nLam nh : ℕ}
    {P : MPCCProblem nx nLam nh} {zBar : MPCCPoint nx nLam}
    (hlicq : P.HasMPCCLICQ zBar)
    (hh : ∀ j : Fin nh, ContDiff ℝ 1 (fun y ↦ P.h y j))
    {zSeq : ℕ → MPCCPoint nx nLam} (hz_tend : Tendsto zSeq atTop (𝓝 zBar)) :
    ∀ᶠ m in atTop,
      LinearIndependent ℝ (fun j : Fin nh ↦ fderiv ℝ (fun y ↦ P.h y j) (zSeq m)) := by
  classical
  have hdual : ∀ j : Fin nh, ∀ᶠ m in atTop, ∃ d : MPCCPoint nx nLam,
      ∀ k : Fin nh,
        fderiv ℝ (fun y ↦ P.h y k) (zSeq m) d = (Pi.single j (1 : ℝ) : Fin nh → ℝ) k := by
    intro j
    let rhs : Fin nh ⊕
        ({i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar} ⊕
          {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar}) → ℝ :=
      Sum.elim (Pi.single j (1 : ℝ)) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))
    obtain ⟨_, hd_ev⟩ := exists_uniform_rightInverse_of_mpccLICQ hlicq hh hz_tend rhs
    filter_upwards [hd_ev] with m ⟨d, _, hd_h, _, _⟩
    exact ⟨d, fun k ↦ hd_h k⟩
  rw [← eventually_all] at hdual
  filter_upwards [hdual] with m hm
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  obtain ⟨d, hd⟩ := hm j
  have h0 := congrArg (fun L : StrongDual ℝ (MPCCPoint nx nLam) ↦ L d) hc
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, zero_apply] at h0
  have hsum : (∑ k : Fin nh, c k * fderiv ℝ (fun y ↦ P.h y k) (zSeq m) d) = c j := by
    calc (∑ k : Fin nh, c k * fderiv ℝ (fun y ↦ P.h y k) (zSeq m) d)
        = ∑ k : Fin nh, c k * (Pi.single j (1 : ℝ) : Fin nh → ℝ) k :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hd k]
      _ = c j := by simp [Pi.single_apply]
  exact hsum.symm.trans h0

private lemma isLC1_const_mul_dGap {nx nLam : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (μ : ℝ) :
    IsLC1 (fun y : MPCCPoint nx nLam ↦ μ * dGap a b y.2.1 y.2.2) := by
  have hbase := isLC1_dGap (nLam := nLam) ha hb
  have hdiff : Differentiable ℝ (fun y : MPCCPoint nx nLam ↦ μ * dGap a b y.2.1 y.2.2) :=
    (hbase.1.comp projLamEta.differentiable).const_mul μ
  refine ⟨hdiff, ?_⟩
  let post : (EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) →L[ℝ] ℝ) →L[ℝ]
      (MPCCPoint nx nLam →L[ℝ] ℝ) :=
    μ • ((ContinuousLinearMap.compL ℝ (MPCCPoint nx nLam)
      (EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam)) ℝ).flip projLamEta)
  have hfd : fderiv ℝ (fun y : MPCCPoint nx nLam ↦ μ * dGap a b y.2.1 y.2.2) =
      post ∘ fderiv ℝ (fun p : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦
        dGap a b p.1 p.2) ∘ projLamEta := by
    funext y
    exact (((hbase.1 (projLamEta y)).hasFDerivAt.comp y projLamEta.hasFDerivAt).const_mul μ).fderiv
  rw [hfd]
  exact post.lipschitzWith.locallyLipschitz.comp
    (hbase.2.comp projLamEta.lipschitzWith.locallyLipschitz)

private lemma eventually_lagrangian_mult_bdd {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ : ℕ → ℝ} {z : ℕ → MPCCPoint nx nLam} {u : ℕ → EuclideanSpace ℝ (Fin nh)}
    (hkkt : ∀ k, IsLC1NLPKKT P.J (fun y : MPCCPoint nx nLam ↦ μ k * dGap a b y.2.1 y.2.2)
      P.h (z k) (u k))
    {zBar : MPCCPoint nx nLam} {ρ : ℕ → ℕ}
    (hz_ρ : Tendsto (fun m ↦ z (ρ m)) atTop (𝓝 zBar))
    {vBar wBar : EuclideanSpace ℝ (Fin nLam)}
    (hvBar_tend : Tendsto (fun m ↦ gapMultLam a b (μ (ρ m)) (z (ρ m))) atTop (𝓝 vBar))
    (hwBar_tend : Tendsto (fun m ↦ gapMultEta a b (μ (ρ m)) (z (ρ m))) atTop (𝓝 wBar))
    (hJ : ContDiff ℝ 1 P.J)
    (hh : ∀ j : Fin nh, ContDiff ℝ 1 (fun y ↦ P.h y j))
    (hlicq : P.HasMPCCLICQ zBar) :
    ∃ U : Fin nh → ℝ, (∀ j, 0 ≤ U j) ∧
      ∀ᶠ m in atTop, ∀ j : Fin nh, |u (ρ m) j| ≤ U j := by
  have hb : 0 < b := lt_trans ha hab
  let IBar := Fin nh ⊕
    ({i : Fin nLam // i ∈ activeLambda zBar ∪ biactiveSet zBar} ⊕
      {i : Fin nLam // i ∈ activeEta zBar ∪ biactiveSet zBar})
  have hJ_fd_bdd : ∀ᶠ m in atTop, ‖fderiv ℝ P.J (z (ρ m))‖ ≤ ‖fderiv ℝ P.J zBar‖ + 1 :=
    (((hJ.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp hz_ρ).norm).eventually
      (Iic_mem_nhds (by linarith))
  have hv_bdd : ∀ᶠ m in atTop, ∀ i : Fin nLam,
      |gapMultLam a b (μ (ρ m)) (z (ρ m)) i| ≤ |vBar i| + 1 := by
    rw [eventually_all]; intro i
    have hvi : Tendsto (fun m ↦ gapMultLam a b (μ (ρ m)) (z (ρ m)) i) atTop (𝓝 (vBar i)) :=
      (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hvBar_tend
    filter_upwards [hvi.eventually (Ioo_mem_nhds
      (sub_one_lt (vBar i)) (lt_add_one (vBar i)))] with m ⟨h1, h2⟩
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (vBar i)], by linarith [le_abs_self (vBar i)]⟩
  have hw_bdd : ∀ᶠ m in atTop, ∀ i : Fin nLam,
      |gapMultEta a b (μ (ρ m)) (z (ρ m)) i| ≤ |wBar i| + 1 := by
    rw [eventually_all]; intro i
    have hwi : Tendsto (fun m ↦ gapMultEta a b (μ (ρ m)) (z (ρ m)) i) atTop (𝓝 (wBar i)) :=
      (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hwBar_tend
    filter_upwards [hwi.eventually (Ioo_mem_nhds
      (sub_one_lt (wBar i)) (lt_add_one (wBar i)))] with m ⟨h1, h2⟩
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (wBar i)], by linarith [le_abs_self (wBar i)]⟩
  have hcoord_bdd : ∀ j : Fin nh, ∃ Uj : ℝ, 0 ≤ Uj ∧
      ∀ᶠ m in atTop, |u (ρ m) j| ≤ Uj := by
    intro j
    let rhsj : IBar → ℝ := Sum.elim (Pi.single j (1 : ℝ)) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))
    obtain ⟨Cj, hdj_ev⟩ := exists_uniform_rightInverse_of_mpccLICQ hlicq hh hz_ρ rhsj
    let Cj0 := max Cj 0
    let Uj : ℝ := (‖fderiv ℝ P.J zBar‖ + 1) * Cj0 +
      (∑ i : Fin nLam, (|vBar i| + 1) * Cj0) +
      (∑ i : Fin nLam, (|wBar i| + 1) * Cj0)
    have hC0 : 0 ≤ Cj0 := le_max_right _ _
    have hUj_nonneg : 0 ≤ Uj := add_nonneg (add_nonneg (mul_nonneg (by positivity) hC0)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) hC0))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) hC0)
    refine ⟨Uj, hUj_nonneg, ?_⟩
    filter_upwards [hdj_ev, hJ_fd_bdd, hv_bdd, hw_bdd] with m ⟨dj, hdj_norm, hdj_h, _, _⟩
      hJ_m hv_m hw_m
    have hpen_diff : DifferentiableAt ℝ
        (fun y : MPCCPoint nx nLam ↦ μ (ρ m) * dGap a b y.2.1 y.2.2) (z (ρ m)) :=
      (((hasFDerivAt_dGap ha.ne' hb.ne' (z (ρ m)).2).differentiableAt).comp (z (ρ m))
        projLamEta.differentiableAt).const_mul (μ (ρ m))
    have hkkt_m := (isLC1NLPKKT_iff _ _ _ _ _).mp (hkkt (ρ m))
    have hstat_m : fderiv ℝ (fun y ↦ P.J y + μ (ρ m) * dGap a b y.2.1 y.2.2) (z (ρ m)) +
        (∑ k : Fin nh, u (ρ m) k • fderiv ℝ (fun y ↦ P.h y k) (z (ρ m))) = 0 := by
      rw [fderiv_fun_add ((hJ.differentiable one_ne_zero) (z (ρ m))) hpen_diff]
      exact hkkt_m.2.2.2.2
    have hweak := gap_stationarity_eq_weak_form ha.ne' hb.ne' hstat_m
      ((hJ.differentiable one_ne_zero) (z (ρ m)))
    have happ := congrArg (fun L : StrongDual ℝ (MPCCPoint nx nLam) ↦ L dj) hweak
    simp only [sub_apply, add_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply] at happ
    have hsum_h : (∑ k : Fin nh, u (ρ m) k * fderiv ℝ (fun y ↦ P.h y k) (z (ρ m)) dj) =
        u (ρ m) j := by
      have hterm : ∀ k : Fin nh,
          u (ρ m) k * fderiv ℝ (fun y ↦ P.h y k) (z (ρ m)) dj =
            u (ρ m) k * (Pi.single j (1 : ℝ) : Fin nh → ℝ) k := fun k ↦ by
        have hk := hdj_h k
        dsimp [rhsj] at hk
        rw [hk]
      simp_rw [hterm, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      simp
    rw [hsum_h] at happ
    have hu_eq : u (ρ m) j =
        (∑ i : Fin nLam, gapMultLam a b (μ (ρ m)) (z (ρ m)) i * dj.2.1 i) +
        (∑ i : Fin nLam, gapMultEta a b (μ (ρ m)) (z (ρ m)) i * dj.2.2 i) -
        fderiv ℝ P.J (z (ρ m)) dj := by
      simp only [projLamCoord_apply, projEtaCoord_apply] at happ; linarith
    have hdj_le : ‖dj‖ ≤ Cj0 := le_trans hdj_norm (le_max_left _ _)
    have hJ_le : |fderiv ℝ P.J (z (ρ m)) dj| ≤ (‖fderiv ℝ P.J zBar‖ + 1) * Cj0 :=
      ((fderiv ℝ P.J (z (ρ m))).le_opNorm dj).trans
        (mul_le_mul hJ_m hdj_le (norm_nonneg _) (by positivity))
    have hv_le : |∑ i : Fin nLam, gapMultLam a b (μ (ρ m)) (z (ρ m)) i * dj.2.1 i| ≤
        ∑ i : Fin nLam, (|vBar i| + 1) * Cj0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      have hd_i : |dj.2.1 i| ≤ Cj0 :=
        (((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le dj.2.1 i)).trans
          (norm_fst_le dj.2)).trans ((norm_snd_le dj).trans hdj_le)
      exact mul_le_mul (hv_m i) hd_i (abs_nonneg _) (by positivity)
    have hw_le : |∑ i : Fin nLam, gapMultEta a b (μ (ρ m)) (z (ρ m)) i * dj.2.2 i| ≤
        ∑ i : Fin nLam, (|wBar i| + 1) * Cj0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      have hd_i : |dj.2.2 i| ≤ Cj0 :=
        (((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le dj.2.2 i)).trans
          (norm_snd_le dj.2)).trans ((norm_snd_le dj).trans hdj_le)
      exact mul_le_mul (hw_m i) hd_i (abs_nonneg _) (by positivity)
    rw [hu_eq]
    have h1 := abs_sub ((∑ i : Fin nLam, gapMultLam a b (μ (ρ m)) (z (ρ m)) i * dj.2.1 i) +
      (∑ i : Fin nLam, gapMultEta a b (μ (ρ m)) (z (ρ m)) i * dj.2.2 i))
      (fderiv ℝ P.J (z (ρ m)) dj)
    have h2 := abs_add_le
      (∑ i : Fin nLam, gapMultLam a b (μ (ρ m)) (z (ρ m)) i * dj.2.1 i)
      (∑ i : Fin nLam, gapMultEta a b (μ (ρ m)) (z (ρ m)) i * dj.2.2 i)
    dsimp [Uj]; linarith
  choose U hU_nonneg hU_ev using hcoord_bdd
  exact ⟨U, hU_nonneg, eventually_all.mpr hU_ev⟩

/-- **Strong stationarity of limit points with Lagrangian SONC** (`Theorem 3` repaired for general
nonlinear `C^2` constraints; `root.tex:572-693`, eqs. `(38)`–`(43)`):
if `0 < a < b`, `μ^k → +∞`, `(z^k, u^k)` satisfies the first-order KKT condition and the
Lagrangian second-order necessary condition of `P_{gap}(μ^k)`
(`lc1_nlp_second_order_necessary_lagrangian`), the boundedness condition of `Lemma 1` holds, and
both `MPCC-LICQ` and `ULSC` hold at a limit point `zBar`, then `zBar` is a strongly stationary
point of `P`. -/
theorem limitPoint_isStronglyStationary_lagrangian {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_tend : Tendsto μ atTop atTop)
    {z : ℕ → MPCCPoint nx nLam} {u : ℕ → EuclideanSpace ℝ (Fin nh)}
    (hkkt : ∀ k, IsLC1NLPKKT P.J (fun y : MPCCPoint nx nLam ↦ μ k * dGap a b y.2.1 y.2.2)
      P.h (z k) (u k))
    (hsonc : ∀ k : ℕ, ∀ d ∈ criticalCone P.h (z k),
      0 ≤ secondDirDeriv
        (fun y : MPCCPoint nx nLam ↦ P.J y + μ k * dGap a b y.2.1 y.2.2 +
          ∑ j : Fin nh, u k j * P.h y j)
        (z k) d d)
    (hbdd : ∃ M : ℝ, ∀ k, |P.J (z k) + μ k * dGap a b (z k).2.1 (z k).2.2| ≤ M)
    {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    (hJ : ContDiff ℝ 2 P.J)
    (hh : ∀ j : Fin nh, ContDiff ℝ 2 (fun y ↦ P.h y j))
    (hlicq : P.HasMPCCLICQ zBar)
    (hulsc : P.HasULSC zBar) :
    P.IsStronglyStationary zBar := by
  have hb : 0 < b := lt_trans ha hab
  have hh1 : ∀ j : Fin nh, ContDiff ℝ 1 (fun y ↦ P.h y j) := fun j ↦ (hh j).of_le (by norm_num)
  have hstat : ∀ k, P.IsGapStationary a b (μ k) (z k) := by
    intro k
    have hkkt_k := (isLC1NLPKKT_iff _ _ _ _ _).mp (hkkt k)
    have hpen_diff : DifferentiableAt ℝ
        (fun y : MPCCPoint nx nLam ↦ μ k * dGap a b y.2.1 y.2.2) (z k) :=
      (((hasFDerivAt_dGap ha.ne' hb.ne' (z k).2).differentiableAt).comp (z k)
        projLamEta.differentiableAt).const_mul (μ k)
    have hJ_diff : DifferentiableAt ℝ P.J (z k) := (hJ.differentiable (by norm_num)) (z k)
    rw [P.isGapStationary_iff_fderiv]
    refine ⟨hkkt_k.1, hJ_diff.add hpen_diff, hkkt_k.2.2.2.1, u k, ?_⟩
    rw [fderiv_fun_add hJ_diff hpen_diff]
    exact hkkt_k.2.2.2.2
  by_contra hnot_strong
  obtain ⟨ρ, vBar, wBar, J2, i₀, C, M_J, hi₀_J2, hz_ρ, hμ_ρ, hvBar_tend, hwBar_tend,
    hMJ_nonneg, hev⟩ :=
    strongLimit_contradiction_setup ha hab hμ_pos hμ_tend hstat hbdd hφ hz_sub hJ hh1 hlicq
      hulsc hnot_strong
  obtain ⟨U, hU_nonneg, hu_ev⟩ :=
    eventually_lagrangian_mult_bdd ha hab hkkt hz_ρ hvBar_tend hwBar_tend
      (hJ.of_le (by norm_num)) hh1 hlicq
  have hh_quad : ∀ j : Fin nh, ∃ Mh : ℝ, 0 ≤ Mh ∧
      ∀ᶠ m in atTop, ∀ d : MPCCPoint nx nLam, ‖d‖ ≤ C →
        |fderiv ℝ (fderiv ℝ (fun y ↦ P.h y j)) (z (ρ m)) d d| ≤ Mh :=
    fun j ↦ eventually_hessian_quad_bdd (hh j) hz_ρ C
  choose Mh hMh_nonneg hMh_ev using hh_quad
  have hMh_all_ev := eventually_all.mpr hMh_ev
  let c₀ : ℝ := -(a / 2) * (1 : ℝ) ^ 2 + (1 : ℝ) * (-1 : ℝ) - (1 / (2 * b)) * (-1 : ℝ) ^ 2
  have hc₀_neg : c₀ < 0 := wedge2_quad_neg ha hab (by norm_num)
  let B : ℝ := (1 / 2 : ℝ) * M_J + (1 / 2 : ℝ) * ∑ j : Fin nh, U j * Mh j
  have hcontra_ev : ∀ᶠ m in atTop, μ (ρ m) * c₀ + B < 0 :=
    ((Tendsto.atTop_mul_const_of_neg hc₀_neg hμ_ρ).atBot_add tendsto_const_nhds).eventually
      (eventually_lt_atBot (0 : ℝ))
  obtain ⟨m, ⟨d, hd_cone, hd_norm, hhd_zero, hsum_eq, hJm⟩, hum, hhm, hnegm⟩ :=
    (hev.and (hu_ev.and (hMh_all_ev.and hcontra_ev))).exists
  have hstat_d : fderiv ℝ P.J (z (ρ m)) d +
      μ (ρ m) * fderiv ℝ (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2) (z (ρ m)) d = 0 := by
    have hkkt_m := (isLC1NLPKKT_iff _ _ _ _ _).mp (hkkt (ρ m))
    have h0 := congrArg (fun L : StrongDual ℝ (MPCCPoint nx nLam) ↦ L d) hkkt_m.2.2.2.2
    simp only [add_apply, sum_apply, smul_apply, zero_apply, smul_eq_mul] at h0
    have hdgap_diff : DifferentiableAt ℝ
        (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2) (z (ρ m)) :=
      ((hasFDerivAt_dGap ha.ne' hb.ne' (z (ρ m)).2).differentiableAt).comp (z (ρ m))
        projLamEta.differentiableAt
    rw [fderiv_const_mul hdgap_diff, smul_apply, smul_eq_mul] at h0
    have hsum0 : (∑ j : Fin nh, u (ρ m) j * fderiv ℝ (fun y ↦ P.h y j) (z (ρ m)) d) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hhd_zero j, mul_zero]
    linarith
  have hobj_d2 : HasSecondDirDeriv
      (fun y : MPCCPoint nx nLam ↦ P.J y + μ (ρ m) * dGap a b y.2.1 y.2.2) (z (ρ m)) d d
      ((fderiv ℝ P.J (z (ρ m)) d + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) d d) +
        μ (ρ m) * ∑ i : Fin nLam,
          secondDirDeriv (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2)
            ((z (ρ m)).2.1 i, (z (ρ m)).2.2 i) (d.2.1 i, d.2.2 i) (d.2.1 i, d.2.2 i)) :=
    (hasSecondDirDeriv_of_contDiffAt_two hJ.contDiffAt (x := z (ρ m)) d d).add
      (((hasSecondDirDeriv_dGap ha.ne' hb.ne' (z (ρ m)).2 d.2).comp_clm
        projLamEta).const_mul (μ (ρ m)))
  have hcon_d2 : HasSecondDirDeriv
      (fun y : MPCCPoint nx nLam ↦ ∑ j : Fin nh, u (ρ m) j * P.h y j) (z (ρ m)) d d
      (∑ j : Fin nh, u (ρ m) j *
        (fderiv ℝ (fun y ↦ P.h y j) (z (ρ m)) d +
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun y ↦ P.h y j)) (z (ρ m)) d d)) :=
    HasSecondDirDeriv.sum Finset.univ fun j _ ↦
      (hasSecondDirDeriv_of_contDiffAt_two (hh j).contDiffAt (x := z (ρ m)) d d).const_mul
        (u (ρ m) j)
  have h2nd := hsonc (ρ m) d hd_cone
  rw [secondDirDeriv_add hobj_d2 hcon_d2,
    secondDirDeriv_gapObj ha.ne' hb.ne' hJ.contDiffAt hstat_d, hsum_eq,
    hcon_d2.secondDirDeriv_eq] at h2nd
  have hquad_J : (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ P.J) (z (ρ m)) d d ≤ (1 / 2 : ℝ) * M_J := by
    linarith [(abs_le.mp hJm).2]
  have hquad_h : (∑ j : Fin nh, u (ρ m) j *
      (fderiv ℝ (fun y ↦ P.h y j) (z (ρ m)) d +
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun y ↦ P.h y j)) (z (ρ m)) d d)) ≤
      (1 / 2 : ℝ) * ∑ j : Fin nh, U j * Mh j := by
    simp_rw [hhd_zero, zero_add]
    have hsum_rew : (∑ j : Fin nh, u (ρ m) j *
        ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun y ↦ P.h y j)) (z (ρ m)) d d)) =
        (1 / 2 : ℝ) * ∑ j : Fin nh, u (ρ m) j *
          fderiv ℝ (fderiv ℝ (fun y ↦ P.h y j)) (z (ρ m)) d d := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_rew]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
    have hmul : |u (ρ m) j| * |fderiv ℝ (fderiv ℝ (fun y ↦ P.h y j)) (z (ρ m)) d d| ≤
        U j * Mh j :=
      mul_le_mul (hum j) (hhm j d hd_norm) (abs_nonneg _) (hU_nonneg j)
    exact (le_abs_self _).trans ((abs_mul (u (ρ m) j) _).trans_le hmul)
  have hcard_ge1 : (1 : ℝ) ≤ (J2.card : ℝ) :=
    Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨i₀, hi₀_J2⟩)
  have hsum_le_c0 : (J2.card : ℝ) * c₀ ≤ c₀ := by nlinarith
  have hμ_le : μ (ρ m) * ((J2.card : ℝ) * c₀) ≤ μ (ρ m) * c₀ :=
    mul_le_mul_of_nonneg_left hsum_le_c0 (hμ_pos (ρ m)).le
  dsimp [c₀, B] at hnegm hμ_le
  linarith

/-- **Strong stationarity of limit points of local minimizers** (`Theorem 3`, end-to-end
corollary for general nonlinear `C^2` constraints): if `0 < a < b`, `μ^k → +∞`, `z^k` is a
local minimizer of `P_{gap}(μ^k)` satisfying `h(z^k) = 0`, the boundedness condition of `Lemma 1`
holds, `J` and `h` are `C^2`, and both `MPCC-LICQ` and `ULSC` hold at a limit point `zBar`,
then `zBar` is a strongly stationary point of `P`. -/
theorem limitPoint_isStronglyStationary_of_localMin {nx nLam nh : ℕ} {P : MPCCProblem nx nLam nh}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_tend : Tendsto μ atTop atTop)
    {z : ℕ → MPCCPoint nx nLam}
    (hfeas_gap : ∀ k, P.h (z k) = 0)
    (hmin : ∀ k, IsLocalMinOn (P.gapPenaltyNLP a b (μ k)).obj {y | P.h y = 0} (z k))
    (hbdd : ∃ M : ℝ, ∀ k, |P.J (z k) + μ k * dGap a b (z k).2.1 (z k).2.2| ≤ M)
    {zBar : MPCCPoint nx nLam} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_sub : Tendsto (z ∘ φ) atTop (𝓝 zBar))
    (hJ : ContDiff ℝ 2 P.J)
    (hh : ∀ j : Fin nh, ContDiff ℝ 2 (fun y ↦ P.h y j))
    (hlicq : P.HasMPCCLICQ zBar)
    (hulsc : P.HasULSC zBar) :
    P.IsStronglyStationary zBar := by
  have hb : 0 < b := lt_trans ha hab
  have hh1 : ∀ j : Fin nh, ContDiff ℝ 1 (fun y ↦ P.h y j) := fun j ↦ (hh j).of_le (by norm_num)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (eventually_linearIndependent_fderiv_h_of_mpccLICQ hlicq hh1 hz_sub)
  let φ' : ℕ → ℕ := fun m ↦ φ (m + M₀)
  have hshift_mono : StrictMono (fun m : ℕ ↦ m + M₀) := fun _ _ h ↦ Nat.add_lt_add_right h M₀
  have hφ' : StrictMono φ' := hφ.comp hshift_mono
  let μ' : ℕ → ℝ := fun m ↦ μ (φ' m)
  let z' : ℕ → MPCCPoint nx nLam := fun m ↦ z (φ' m)
  have hμ'_pos : ∀ m, 0 < μ' m := fun m ↦ hμ_pos (φ' m)
  have hμ'_tend : Tendsto μ' atTop atTop := hμ_tend.comp hφ'.tendsto_atTop
  have hz'_sub : Tendsto (z' ∘ id) atTop (𝓝 zBar) := hz_sub.comp hshift_mono.tendsto_atTop
  have hbdd' : ∃ M : ℝ, ∀ m, |P.J (z' m) + μ' m * dGap a b (z' m).2.1 (z' m).2.2| ≤ M := by
    obtain ⟨M, hM⟩ := hbdd; exact ⟨M, fun m ↦ hM (φ' m)⟩
  have hrank' : ∀ m : ℕ,
      LinearIndependent ℝ (fun j : Fin nh ↦ fderiv ℝ (fun y ↦ P.h y j) (z' m)) :=
    fun m ↦ hM₀ (m + M₀) (Nat.le_add_left M₀ m)
  have hkkt_ex : ∀ m : ℕ, ∃ u : EuclideanSpace ℝ (Fin nh),
      IsLC1NLPKKT P.J (fun y : MPCCPoint nx nLam ↦ μ' m * dGap a b y.2.1 y.2.2)
        P.h (z' m) u := fun m ↦ by
    have hg_lc1 := isLC1_const_mul_dGap (nx := nx) (nLam := nLam) ha hb (μ' m)
    obtain ⟨u, hu, _⟩ := lc1_nlp_first_order_necessary (hfeas_gap (φ' m))
      (hmin (φ' m)) ((hJ.differentiable (by norm_num)) (z' m))
      (hg_lc1.1 (z' m)) (fun j ↦ (hh1 j).contDiffAt) (hrank' m)
    exact ⟨u, hu⟩
  choose u' hu'_kkt using hkkt_ex
  have hsonc' : ∀ m : ℕ, ∀ d ∈ criticalCone P.h (z' m),
      0 ≤ secondDirDeriv
        (fun y : MPCCPoint nx nLam ↦ P.J y + μ' m * dGap a b y.2.1 y.2.2 +
          ∑ j : Fin nh, u' m j * P.h y j)
        (z' m) d d := fun m d hd ↦ by
    have hg_lc1 := isLC1_const_mul_dGap (nx := nx) (nLam := nLam) ha hb (μ' m)
    have hg_d2_raw := ((hasSecondDirDeriv_dGap ha.ne' hb.ne' (z' m).2 d.2).comp_clm
      projLamEta).const_mul (μ' m)
    have hg_d2 : HasSecondDirDeriv
        (fun y : MPCCPoint nx nLam ↦ μ' m * dGap a b y.2.1 y.2.2) (z' m) d d
        (secondDirDeriv (fun y : MPCCPoint nx nLam ↦ μ' m * dGap a b y.2.1 y.2.2)
          (z' m) d d) :=
      hg_d2_raw.secondDirDeriv_eq.symm ▸ hg_d2_raw
    exact lc1_nlp_second_order_necessary_lagrangian (hmin (φ' m)) (hu'_kkt m)
      hJ.contDiffAt hg_lc1 (fun j ↦ (hh j).contDiffAt) (hrank' m) hd hg_d2
  exact limitPoint_isStronglyStationary_lagrangian ha hab hμ'_pos hμ'_tend
    hu'_kkt hsonc' hbdd' strictMono_id hz'_sub hJ hh hlicq hulsc

end StrongLimit

end Papers.arxiv_2503_05181
