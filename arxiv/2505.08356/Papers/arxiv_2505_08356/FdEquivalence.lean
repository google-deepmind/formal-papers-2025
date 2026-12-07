module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Askin Altinoklu, Leila Musavian,
"Lorentzian-Constrained Holographic Beamforming Optimization in Multi-user Networks with
Dynamic Metasurface Antennas", arXiv:2505.08356 (v2), https://arxiv.org/abs/2505.08356
(DOI: 10.1109/TWC.2026.3651852; IEEE Trans. Wireless Communication., vol. 25,
pp. 10225-10240, 2026). Original paper copyright (c) 2025 Askin Altinoklu, Leila Musavian,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2505_08356.SystemModel

/-!
# Reciprocal Scaling Invariance and Single-User DMA vs. Fully Digital Equivalence

This module formalizes two structural analytical properties of unconstrained dynamic metasurface
antenna (DMA) beamforming from Section IV-B and Section VI-A of Altinoklu and Musavian (2025)
(`arXiv:2505.08356v2`):

1. **Reciprocal scaling invariance** (structural scale invariance of the unconstrained relaxed
   problem `\label{eq:12a}`–`\label{eq:12b}`, underlying the unconstrained peak-amplitude
   diameter normalization $D$ in Section IV-B, `main.tex:449–451`): when the Lorentzian circle
   constraint `\label{eq:12c}` is relaxed ($q_{i,l} \in \mathbb{C}$), scaling DMA weights by
   $c \ne 0$ and digital precoders inversely by $c^{-1}$ leaves every aperture vector
   $\mathbf{H}\mathbf{Q}\mathbf{w}_m$, total transmit power $P_{\mathrm{Tx}}$, user SINRs, and
   SINR constraint satisfaction invariant.
2. **Single-user ($K = 1$, $\mathbf{H} = \mathbf{I}$) unrestricted DMA vs. Fully Digital (FD)
   equivalence** (`main.tex:648–652`, Section VI-A): every single-user FD beamformer is exactly
   realized by unrestricted DMA weights $q_{i,l} = w^{\mathrm{FD}}_{0,(i,l)}$ and unit digital
   precoder $w_0 = \mathbf{1}$, yielding identical achievable transmit power sets, identical
   infimal transmit powers $P_{\mathrm{Tx}}^{\mathrm{DMA\text{-}Unrestricted}} =
   P_{\mathrm{Tx}}^{\mathrm{FD}} = \delta_0 \sigma_0^2 / \|\boldsymbol{\gamma}_0\|^2$, and unit
   ratio $P_{\mathrm{Tx}}^{\mathrm{DMA\text{-}Unrestricted}} / P_{\mathrm{Tx}}^{\mathrm{FD}} = 1$.

## Source correspondence

* Relaxed problem `\label{eq:12a}`–`\label{eq:12b}` (underlying Section IV-B diameter
  normalization $D$, `main.tex:449–451`): `Papers.arxiv_2505_08356.apertureVec_scale_inv`,
  `Papers.arxiv_2505_08356.totalTransmitPower_scale_inv`,
  `Papers.arxiv_2505_08356.receivedBeamPower_scale_inv`,
  `Papers.arxiv_2505_08356.interferencePower_scale_inv`,
  `Papers.arxiv_2505_08356.userSinr_scale_inv`, and
  `Papers.arxiv_2505_08356.satisfiesSinrConstraint_scale_inv`.
* Section VI-A (`main.tex:648–652`): `Papers.arxiv_2505_08356.fd_of_dma_apertureVec`,
  `Papers.arxiv_2505_08356.realize_fd_by_unrestricted_dma`,
  `Papers.arxiv_2505_08356.singleUser_unrestrictedDma_achievablePowers_eq_fd`,
  `Papers.arxiv_2505_08356.singleUser_unrestrictedDma_sInf_eq_fd`,
  `Papers.arxiv_2505_08356.singleUser_fd_closed_form_optimal`, and
  `Papers.arxiv_2505_08356.singleUser_unrestrictedDma_sInf_div_fd_eq_one`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2505_08356

/-! ### Reciprocal Scaling Invariance (`\label{eq:12a}`–`\label{eq:12b}`, Section IV-B) -/

/-- Scaling unrestricted DMA weights `q` by `c ≠ 0` and digital precoding vectors `w` by `c⁻¹`
leaves every aperture vector $\mathbf{H}\mathbf{Q}\mathbf{w}_m$ unchanged. -/
theorem apertureVec_scale_inv {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin Nr → ℂ) {c : ℂ} (hc : c ≠ 0) :
    apertureVec H (dmaWeightMatrix (fun i l ↦ c * q i l)) (fun i ↦ c⁻¹ * w i) =
      apertureVec H (dmaWeightMatrix q) w := by
  have hQ : (dmaWeightMatrix (fun i l ↦ c * q i l)).mulVec (fun i ↦ c⁻¹ * w i) =
      (dmaWeightMatrix q).mulVec w := by
    ext p
    simp only [mulVec_dmaWeightMatrix]
    calc
      c * q p.1 p.2 * (c⁻¹ * w p.1) = (c * c⁻¹) * (q p.1 p.2 * w p.1) := by ring
      _ = q p.1 p.2 * w p.1 := by rw [mul_inv_cancel₀ hc, one_mul]
  rw [apertureVec_def, apertureVec_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ]

/-- Reciprocal scaling of `(q, w)` leaves `totalTransmitPower` strictly invariant. -/
theorem totalTransmitPower_scale_inv {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin M → Fin Nr → ℂ) {c : ℂ} (hc : c ≠ 0) :
    totalTransmitPower H (dmaWeightMatrix (fun i l ↦ c * q i l)) (fun m i ↦ c⁻¹ * w m i) =
      totalTransmitPower H (dmaWeightMatrix q) w := by
  simp only [totalTransmitPower_def, apertureVec_scale_inv H q _ hc]

/-- Reciprocal scaling of `(q, w)` leaves `receivedBeamPower` strictly invariant. -/
theorem receivedBeamPower_scale_inv {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (wm : Fin Nr → ℂ) {c : ℂ} (hc : c ≠ 0) :
    receivedBeamPower γk H (dmaWeightMatrix (fun i l ↦ c * q i l)) (fun i ↦ c⁻¹ * wm i) =
      receivedBeamPower γk H (dmaWeightMatrix q) wm := by
  simp only [receivedBeamPower_def, apertureVec_scale_inv H q wm hc]

/-- Reciprocal scaling of `(q, w)` leaves `interferencePower` strictly invariant. -/
theorem interferencePower_scale_inv {Nr Nc M : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin M → Fin Nr → ℂ) (k : Fin M) {c : ℂ} (hc : c ≠ 0) :
    interferencePower γk H (dmaWeightMatrix (fun i l ↦ c * q i l)) (fun m i ↦ c⁻¹ * w m i) k =
      interferencePower γk H (dmaWeightMatrix q) w k := by
  simp only [interferencePower_def, receivedBeamPower_scale_inv γk H q _ hc]

/-- Reciprocal scaling of `(q, w)` leaves `userSinr` strictly invariant. -/
theorem userSinr_scale_inv {Nr Nc M : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin M → Fin Nr → ℂ) (σk : ℝ) (k : Fin M) {c : ℂ} (hc : c ≠ 0) :
    userSinr γk H (dmaWeightMatrix (fun i l ↦ c * q i l)) (fun m i ↦ c⁻¹ * w m i) σk k =
      userSinr γk H (dmaWeightMatrix q) w σk k := by
  rw [userSinr_def, receivedBeamPower_scale_inv γk H q (w k) hc,
    interferencePower_scale_inv γk H q w k hc, ← userSinr_def]

/-- Reciprocal scaling of `(q, w)` preserves `SatisfiesSinrConstraint`. -/
theorem satisfiesSinrConstraint_scale_inv {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin M → Fin Nr → ℂ) (σ δ : Fin M → ℝ) {c : ℂ} (hc : c ≠ 0) :
    SatisfiesSinrConstraint γ H (dmaWeightMatrix (fun i l ↦ c * q i l))
        (fun m i ↦ c⁻¹ * w m i) σ δ ↔
      SatisfiesSinrConstraint γ H (dmaWeightMatrix q) w σ δ := by
  simp only [satisfiesSinrConstraint_iff]
  exact forall_congr' fun k ↦ by rw [userSinr_scale_inv (γ k) H q w (σ k) k hc]

/-! ### Single-User ($K = 1$, $\mathbf{H} = \mathbf{I}$) Unrestricted DMA vs. FD Equivalence -/

/-- The Fully Digital (FD) total transmit power is always nonnegative. -/
theorem fdTotalTransmitPower_nonneg {Nr Nc M : ℕ} (wFD : Fin M → Fin Nr × Fin Nc → ℂ) :
    0 ≤ fdTotalTransmitPower wFD := by
  rw [fdTotalTransmitPower_def]
  exact Finset.sum_nonneg fun m _ ↦ vecNormSq_nonneg (wFD m)

/-- Any DMA aperture distribution `apertureVec H (dmaWeightMatrix q) (w m)` defines an equivalent
FD beamformer `wFD` achieving identical transmit power and user SINRs. -/
theorem fd_of_dma_apertureVec {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin M → Fin Nr → ℂ) (σ : Fin M → ℝ) :
    let wFD : Fin M → Fin Nr × Fin Nc → ℂ := fun m ↦ apertureVec H (dmaWeightMatrix q) (w m)
    fdTotalTransmitPower wFD = totalTransmitPower H (dmaWeightMatrix q) w ∧
      ∀ k : Fin M, fdUserSinr (γ k) wFD (σ k) k = userSinr (γ k) H (dmaWeightMatrix q) w (σ k) k :=
  ⟨fdTotalTransmitPower_apertureVec H (dmaWeightMatrix q) w,
    fun k ↦ fdUserSinr_apertureVec (γ k) H (dmaWeightMatrix q) w (σ k) k⟩

/-- **Single-User ($K = 1$, $\mathbf{H} = \mathbf{I}$) FD-to-DMA Realization** (Section VI-A,
`main.tex:648–652`): every single-user FD beamforming vector `wFD` is exactly realized by
unrestricted DMA weights $q_{i,l} = w^{\mathrm{FD}}_{0,(i,l)}$ and unit digital precoder
$w_0 = \mathbf{1}$. -/
theorem realize_fd_by_unrestricted_dma {Nr Nc : ℕ}
    (γ : Fin 1 → Fin Nr × Fin Nc → ℂ) (wFD : Fin 1 → Fin Nr × Fin Nc → ℂ)
    (σ δ : Fin 1 → ℝ) :
    ∃ (q : Fin Nr → Fin Nc → ℂ) (w : Fin 1 → Fin Nr → ℂ),
      apertureVec (1 : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (dmaWeightMatrix q) (w 0) =
        wFD 0 ∧
      totalTransmitPower (1 : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
          (dmaWeightMatrix q) w = fdTotalTransmitPower wFD ∧
      (∀ k : Fin 1, userSinr (γ k) (1 : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
          (dmaWeightMatrix q) w (σ k) k = fdUserSinr (γ k) wFD (σ k) k) ∧
      (SatisfiesSinrConstraint γ (1 : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
          (dmaWeightMatrix q) w σ δ ↔ IsFeasibleFdBeamformer γ wFD σ δ) := by
  let q : Fin Nr → Fin Nc → ℂ := fun i l ↦ wFD 0 (i, l)
  let w : Fin 1 → Fin Nr → ℂ := fun _ _ ↦ 1
  have hap : ∀ m : Fin 1,
      apertureVec (1 : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
        (dmaWeightMatrix q) (w m) = wFD m := fun m ↦ by
    fin_cases m; ext p
    rw [apertureVec_def, Matrix.one_mul, mulVec_dmaWeightMatrix]
    simp [q, w]
  have hP : totalTransmitPower 1 (dmaWeightMatrix q) w = fdTotalTransmitPower wFD := by
    simp only [totalTransmitPower_def, fdTotalTransmitPower_def, hap]
  have hS : ∀ k : Fin 1, userSinr (γ k) 1 (dmaWeightMatrix q) w (σ k) k =
      fdUserSinr (γ k) wFD (σ k) k := fun k ↦ by
    rw [← fdUserSinr_apertureVec]
    simp only [hap]
  refine ⟨q, w, hap 0, hP, hS, ?_⟩
  rw [satisfiesSinrConstraint_iff, isFeasibleFdBeamformer_iff]
  exact forall_congr' fun k ↦ by rw [hS k]

/-- Exact equality of achievable transmit power sets for $K = 1$, $\mathbf{H} = \mathbf{I}$
between unrestricted DMA beamforming and Fully Digital (FD) beamforming. -/
theorem singleUser_unrestrictedDma_achievablePowers_eq_fd {Nr Nc : ℕ}
    (γ : Fin 1 → Fin Nr × Fin Nc → ℂ) (σ δ : Fin 1 → ℝ) :
    {P : ℝ | ∃ (q : Fin Nr → Fin Nc → ℂ) (w : Fin 1 → Fin Nr → ℂ),
        SatisfiesSinrConstraint γ 1 (dmaWeightMatrix q) w σ δ ∧
          totalTransmitPower 1 (dmaWeightMatrix q) w = P} =
      {P : ℝ | ∃ wFD : Fin 1 → Fin Nr × Fin Nc → ℂ,
        IsFeasibleFdBeamformer γ wFD σ δ ∧ fdTotalTransmitPower wFD = P} := by
  ext P
  constructor
  · rintro ⟨q, w, hSinr, hP⟩
    refine ⟨fun m ↦ apertureVec 1 (dmaWeightMatrix q) (w m), ?_, ?_⟩
    · rw [isFeasibleFdBeamformer_iff]
      intro k
      rw [fdUserSinr_apertureVec]
      exact (satisfiesSinrConstraint_iff ..).mp hSinr k
    · rwa [fdTotalTransmitPower_apertureVec]
  · rintro ⟨wFD, hFeas, hP⟩
    obtain ⟨q, w, _, hP_eq, _, hiff⟩ := realize_fd_by_unrestricted_dma γ wFD σ δ
    exact ⟨q, w, hiff.mpr hFeas, hP_eq.trans hP⟩

/-- Exact infimal transmit power equality $P_{\mathrm{Tx}}^{\mathrm{DMA\text{-}Unrestricted}} =
P_{\mathrm{Tx}}^{\mathrm{FD}}$ for single-user ($\mathbf{H} = \mathbf{I}$, $K = 1$) beamforming. -/
theorem singleUser_unrestrictedDma_sInf_eq_fd {Nr Nc : ℕ}
    (γ : Fin 1 → Fin Nr × Fin Nc → ℂ) (σ δ : Fin 1 → ℝ) :
    sInf {P : ℝ | ∃ (q : Fin Nr → Fin Nc → ℂ) (w : Fin 1 → Fin Nr → ℂ),
        SatisfiesSinrConstraint γ 1 (dmaWeightMatrix q) w σ δ ∧
          totalTransmitPower 1 (dmaWeightMatrix q) w = P} =
      sInf {P : ℝ | ∃ wFD : Fin 1 → Fin Nr × Fin Nc → ℂ,
        IsFeasibleFdBeamformer γ wFD σ δ ∧ fdTotalTransmitPower wFD = P} := by
  rw [singleUser_unrestrictedDma_achievablePowers_eq_fd γ σ δ]

/-- **Closed-form single-user matched-filter optimal FD and unrestricted DMA power**: when
$\boldsymbol{\gamma}_0 \ne 0$ and $\delta_0 \ge 0$, the minimum achievable transmit power equals
$\delta_0 \sigma_0^2 / \|\boldsymbol{\gamma}_0\|^2$ (and is attained by matched-filter beamforming
along $\boldsymbol{\gamma}_0$). -/
theorem singleUser_fd_closed_form_optimal {Nr Nc : ℕ}
    (γ : Fin 1 → Fin Nr × Fin Nc → ℂ) {σ δ : Fin 1 → ℝ}
    (hγ : γ 0 ≠ 0) (hσ : σ 0 ≠ 0) (hδ : 0 ≤ δ 0) :
    sInf {P : ℝ | ∃ wFD : Fin 1 → Fin Nr × Fin Nc → ℂ,
        IsFeasibleFdBeamformer γ wFD σ δ ∧ fdTotalTransmitPower wFD = P} =
      δ 0 * σ 0 ^ 2 / vecNormSq (γ 0) := by
  have hgnorm : 0 < vecNormSq (γ 0) := lt_of_le_of_ne (vecNormSq_nonneg _) fun h0 ↦ hγ <| by
    ext p
    have hle : Complex.normSq (γ 0 p) ≤ vecNormSq (γ 0) := by
      rw [vecNormSq_def]
      exact Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ p)
    exact Complex.normSq_eq_zero.mp (le_antisymm (hle.trans_eq h0.symm) (Complex.normSq_nonneg _))
  have herase : (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ := by decide
  have hLB : ∀ P ∈ {P : ℝ | ∃ wFD : Fin 1 → Fin Nr × Fin Nc → ℂ,
      IsFeasibleFdBeamformer γ wFD σ δ ∧ fdTotalTransmitPower wFD = P},
      δ 0 * σ 0 ^ 2 / vecNormSq (γ 0) ≤ P := by
    rintro P ⟨wFD, hFeas, rfl⟩
    have hk := (isFeasibleFdBeamformer_iff γ wFD σ δ).mp hFeas 0
    rw [fdUserSinr_def, herase, Finset.sum_empty, zero_add] at hk
    have hsnr : δ 0 * σ 0 ^ 2 ≤ Complex.normSq (channelInner (γ 0) (wFD 0)) :=
      (le_div_iff₀ (sq_pos_of_ne_zero hσ)).mp hk
    have hcs : Complex.normSq (channelInner (γ 0) (wFD 0)) ≤
        vecNormSq (γ 0) * vecNormSq (wFD 0) := by
      rw [channelInner_eq_euclidean_inner, vecNormSq_eq_euclidean_norm_sq,
        vecNormSq_eq_euclidean_norm_sq, Complex.normSq_eq_norm_sq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    have hfdP : fdTotalTransmitPower wFD = vecNormSq (wFD 0) := by
      rw [fdTotalTransmitPower_def, Fin.sum_univ_one]
    rw [hfdP, div_le_iff₀ hgnorm]
    linarith
  let c : ℝ := Real.sqrt (δ 0 * σ 0 ^ 2) / vecNormSq (γ 0)
  let wStar : Fin 1 → Fin Nr × Fin Nc → ℂ := fun _ p ↦ (c : ℂ) * γ 0 p
  have hcsq : c ^ 2 * vecNormSq (γ 0) = δ 0 * σ 0 ^ 2 / vecNormSq (γ 0) := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt (mul_nonneg hδ (sq_nonneg _))]
    have hg0 : vecNormSq (γ 0) ≠ 0 := hgnorm.ne'
    field_simp [hg0]
  have hP_wStar : fdTotalTransmitPower wStar = δ 0 * σ 0 ^ 2 / vecNormSq (γ 0) := by
    rw [fdTotalTransmitPower_def, Fin.sum_univ_one, vecNormSq_def]
    have hsum : (∑ p : Fin Nr × Fin Nc, Complex.normSq (wStar 0 p)) = c ^ 2 * vecNormSq (γ 0) := by
      simp_rw [wStar, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, ← Finset.mul_sum,
        vecNormSq_def]
    rw [hsum, hcsq]
  have hSinr_wStar : IsFeasibleFdBeamformer γ wStar σ δ := by
    rw [isFeasibleFdBeamformer_iff]
    intro k; fin_cases k
    change δ 0 ≤ fdUserSinr (γ 0) wStar (σ 0) 0
    rw [fdUserSinr_def]
    have hinter0 : (∑ m ∈ Finset.univ.erase (0 : Fin 1),
        Complex.normSq (channelInner (γ 0) (wStar m))) = 0 := by
      rw [herase, Finset.sum_empty]
    have hinner : channelInner (γ 0) (wStar 0) = (c * vecNormSq (γ 0) : ℝ) := by
      rw [channelInner_def]
      have h1 : (∑ p : Fin Nr × Fin Nc, star (γ 0 p) * wStar 0 p) =
          (c : ℂ) * ∑ p : Fin Nr × Fin Nc, (Complex.normSq (γ 0 p) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp [wStar]
        calc
          star (γ 0 p) * ((c : ℂ) * γ 0 p) = (c : ℂ) * (γ 0 p * star (γ 0 p)) := by ring
          _ = (c : ℂ) * (Complex.normSq (γ 0 p) : ℂ) := by
                rw [Complex.star_def, Complex.mul_conj]
      rw [h1, vecNormSq_def, Complex.ofReal_mul, Complex.ofReal_sum]
    rw [hinter0, zero_add, hinner, Complex.normSq_ofReal]
    have hnum : (c * vecNormSq (γ 0)) ^ 2 = δ 0 * σ 0 ^ 2 := by
      dsimp [c]
      rw [div_mul_cancel₀ _ hgnorm.ne', Real.sq_sqrt (mul_nonneg hδ (sq_nonneg _))]
    rw [← sq, hnum, mul_div_cancel_right₀ _ (sq_pos_of_ne_zero hσ).ne']
  exact le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ fdTotalTransmitPower_nonneg _⟩
    ⟨wStar, hSinr_wStar, hP_wStar⟩) (le_csInf ⟨_, ⟨wStar, hSinr_wStar, hP_wStar⟩⟩ hLB)

/-- **Exact single-user power ratio $P_{\mathrm{Tx}}^{\mathrm{DMA\text{-}Unrestricted}} /
P_{\mathrm{Tx}}^{\mathrm{FD}} = 1$** (`main.tex:652`) under strictly positive SINR target
$\delta_0 > 0$, nonzero noise $\sigma_0 \ne 0$, and non-vanishing channel $\boldsymbol{\gamma}_0
\ne 0$. -/
theorem singleUser_unrestrictedDma_sInf_div_fd_eq_one {Nr Nc : ℕ}
    (γ : Fin 1 → Fin Nr × Fin Nc → ℂ) {σ δ : Fin 1 → ℝ}
    (hγ : γ 0 ≠ 0) (hσ : σ 0 ≠ 0) (hδ : 0 < δ 0) :
    sInf {P : ℝ | ∃ (q : Fin Nr → Fin Nc → ℂ) (w : Fin 1 → Fin Nr → ℂ),
        SatisfiesSinrConstraint γ 1 (dmaWeightMatrix q) w σ δ ∧
          totalTransmitPower 1 (dmaWeightMatrix q) w = P} /
      sInf {P : ℝ | ∃ wFD : Fin 1 → Fin Nr × Fin Nc → ℂ,
        IsFeasibleFdBeamformer γ wFD σ δ ∧ fdTotalTransmitPower wFD = P} = 1 := by
  have hgnorm : 0 < vecNormSq (γ 0) := lt_of_le_of_ne (vecNormSq_nonneg _) fun h0 ↦ hγ <| by
    ext p
    have hle : Complex.normSq (γ 0 p) ≤ vecNormSq (γ 0) := by
      rw [vecNormSq_def]
      exact Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ p)
    exact Complex.normSq_eq_zero.mp (le_antisymm (hle.trans_eq h0.symm) (Complex.normSq_nonneg _))
  have hfd_pos : 0 < sInf {P : ℝ | ∃ wFD : Fin 1 → Fin Nr × Fin Nc → ℂ,
      IsFeasibleFdBeamformer γ wFD σ δ ∧ fdTotalTransmitPower wFD = P} := by
    rw [singleUser_fd_closed_form_optimal γ hγ hσ hδ.le]
    exact div_pos (mul_pos hδ (sq_pos_of_ne_zero hσ)) hgnorm
  rw [singleUser_unrestrictedDma_sInf_eq_fd γ σ δ, div_self hfd_pos.ne']

/-- **General microstrip single-user FD-to-DMA realization**: even for any physical microstrip
propagation matrix `microstripMatrix d α β`, every single-user FD beamformer `wFD` is realized
exactly by $q_{i,l} = h_{i,l}^{-1} w^{\mathrm{FD}}_{0,(i,l)}$ and $w_0 = \mathbf{1}$. -/
theorem realize_fd_by_unrestricted_dma_microstrip {Nr Nc : ℕ}
    (γ : Fin 1 → Fin Nr × Fin Nc → ℂ) (d : Fin Nr → Fin Nc → ℝ) (α β : Fin Nr → ℝ)
    (wFD : Fin 1 → Fin Nr × Fin Nc → ℂ) (σ δ : Fin 1 → ℝ) :
    ∃ (q : Fin Nr → Fin Nc → ℂ) (w : Fin 1 → Fin Nr → ℂ),
      apertureVec (microstripMatrix d α β) (dmaWeightMatrix q) (w 0) = wFD 0 ∧
      totalTransmitPower (microstripMatrix d α β) (dmaWeightMatrix q) w =
        fdTotalTransmitPower wFD ∧
      (∀ k : Fin 1, userSinr (γ k) (microstripMatrix d α β) (dmaWeightMatrix q) w (σ k) k =
        fdUserSinr (γ k) wFD (σ k) k) ∧
      (SatisfiesSinrConstraint γ (microstripMatrix d α β) (dmaWeightMatrix q) w σ δ ↔
        IsFeasibleFdBeamformer γ wFD σ δ) := by
  let q : Fin Nr → Fin Nc → ℂ := fun i l ↦ (microstripEntry (d i l) (α i) (β i))⁻¹ * wFD 0 (i, l)
  let w : Fin 1 → Fin Nr → ℂ := fun _ _ ↦ 1
  have hap : ∀ m : Fin 1,
      apertureVec (microstripMatrix d α β) (dmaWeightMatrix q) (w m) = wFD m := fun m ↦ by
    rw [Fin.eq_zero m]; ext ⟨i, l⟩
    rw [apertureVec_microstrip_dmaWeight]
    simp only [q, w, mul_one,
      mul_inv_cancel_left₀ (microstripEntry_ne_zero (d i l) (α i) (β i))]
  have hP : totalTransmitPower (microstripMatrix d α β) (dmaWeightMatrix q) w =
      fdTotalTransmitPower wFD := by
    simp only [totalTransmitPower_def, fdTotalTransmitPower_def, hap]
  have hS : ∀ k : Fin 1, userSinr (γ k) (microstripMatrix d α β) (dmaWeightMatrix q) w (σ k) k =
      fdUserSinr (γ k) wFD (σ k) k := fun k ↦ by
    rw [← fdUserSinr_apertureVec]
    simp only [hap]
  refine ⟨q, w, hap 0, hP, hS, ?_⟩
  rw [satisfiesSinrConstraint_iff, isFeasibleFdBeamformer_iff]
  exact forall_congr' fun k ↦ by rw [hS k]

/-- Exact equality of achievable transmit power sets for single-user ($K = 1$) unrestricted DMA
beamforming under any physical `microstripMatrix d α β` versus Fully Digital (FD) beamforming. -/
theorem singleUser_unrestrictedDma_achievablePowers_eq_fd_microstrip {Nr Nc : ℕ}
    (γ : Fin 1 → Fin Nr × Fin Nc → ℂ) (d : Fin Nr → Fin Nc → ℝ) (α β : Fin Nr → ℝ)
    (σ δ : Fin 1 → ℝ) :
    {P : ℝ | ∃ (q : Fin Nr → Fin Nc → ℂ) (w : Fin 1 → Fin Nr → ℂ),
        SatisfiesSinrConstraint γ (microstripMatrix d α β) (dmaWeightMatrix q) w σ δ ∧
          totalTransmitPower (microstripMatrix d α β) (dmaWeightMatrix q) w = P} =
      {P : ℝ | ∃ wFD : Fin 1 → Fin Nr × Fin Nc → ℂ,
        IsFeasibleFdBeamformer γ wFD σ δ ∧ fdTotalTransmitPower wFD = P} := by
  ext P
  constructor
  · rintro ⟨q, w, hSinr, hP⟩
    refine ⟨fun m ↦ apertureVec (microstripMatrix d α β) (dmaWeightMatrix q) (w m), ?_, ?_⟩
    · rw [isFeasibleFdBeamformer_iff]
      intro k
      rw [fdUserSinr_apertureVec]
      exact (satisfiesSinrConstraint_iff ..).mp hSinr k
    · rwa [fdTotalTransmitPower_apertureVec]
  · rintro ⟨wFD, hFeas, hP⟩
    obtain ⟨q, w, _, hP_eq, _, hiff⟩ :=
      realize_fd_by_unrestricted_dma_microstrip γ d α β wFD σ δ
    exact ⟨q, w, hiff.mpr hFeas, hP_eq.trans hP⟩

end Papers.arxiv_2505_08356

end
