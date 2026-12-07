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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Vec
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import PaperLib.Optimization.Conic.SeparableHermitianSDP
public import Papers.arxiv_2505_08356.SystemModel

import TauCeti.Analysis.Matrix.Spectrum

/-! # Semidefinite Relaxation Subproblems and Rank-One Optimality for DMA Beamforming

Two-substage SDR framework for joint digital precoding and DMA weight optimization in multi-user
downlink MISO systems (Section III of Altinoklu and Musavian, 2025):
1. **Outer Products & EVD**: `Papers.arxiv_2505_08356.vecOuter` and constructive EVD extraction
   `Papers.arxiv_2505_08356.exists_vecOuter_eq_of_posSemidef_of_rank_le_one`.
2. **Substage 1 & FD Rank-1**: `Papers.arxiv_2505_08356.substage1Sdp`,
   `Papers.arxiv_2505_08356.fdSdp`,
   `Papers.arxiv_2505_08356.exists_substage1_rankOne_optimal`, and
   `Papers.arxiv_2505_08356.exists_fd_rankOne_optimal`.
3. **Substage 2 ($M \le 3$)**: Kronecker vectorization via `Matrix.vec` and
   `Matrix.kronecker_mulVec_vec`, and structural zero removal leading to
   `Papers.arxiv_2505_08356.substage2Sdp` and
   `Papers.arxiv_2505_08356.exists_substage2_rankOne_optimal_of_card_le_three`.
4. **Non-Vacuity**: `Papers.arxiv_2505_08356.exists_substage1_substage2_witness_fin_two`.

## Source correspondence

* III-A, Eq. (8)–(10) (`\label{eq:13}`–`\label{eq:15}`):
  `Papers.arxiv_2505_08356.transmitCovMatrix`, `Papers.arxiv_2505_08356.precoderGramMatrix`,
  `Papers.arxiv_2505_08356.userChannelGramMatrix`,
  `Papers.arxiv_2505_08356.substage1SdpObjective`,
  `Papers.arxiv_2505_08356.substage1SinrMargin`,
  `Papers.arxiv_2505_08356.IsSubstage1SdpFeasible`, `Papers.arxiv_2505_08356.substage1Sdp`,
  `Papers.arxiv_2505_08356.substage1Sdp_ker_le`,
  `Papers.arxiv_2505_08356.exists_substage1_sdp_optimal`,
  `Papers.arxiv_2505_08356.exists_substage1_rankOne_optimal`,
  `Papers.arxiv_2505_08356.exists_fd_rankOne_optimal`.
* III-B, Eq. (11)–(16) (`\label{eq:16}`–`\label{eq:21}`):
  `Matrix.vec`, `Matrix.kronecker_mulVec_vec`,
  `Papers.arxiv_2505_08356.vecDmaMatrix`, `Papers.arxiv_2505_08356.activeDmaVec`,
  `Papers.arxiv_2505_08356.fullKroneckerMatrix`,
  `Papers.arxiv_2505_08356.apertureVec_eq_fullKronecker_mulVec`,
  `Papers.arxiv_2505_08356.reducedWeightMatrixA`,
  `Papers.arxiv_2505_08356.reducedWeightMatrixB`, `Papers.arxiv_2505_08356.fullChannelVecC`,
  `Papers.arxiv_2505_08356.reducedChannelVecC`,
  `Papers.arxiv_2505_08356.reducedChannelMatrixC`, `Papers.arxiv_2505_08356.substage2Sdp`,
  `Papers.arxiv_2505_08356.exists_substage2_sdp_optimal`,
  `Papers.arxiv_2505_08356.exists_substage2_rankOne_optimal_of_card_le_three`.

## Formalization Notes

* III-B, Eq. (14) (`\label{eq:19}` in `main.tex`) omits $y_{k,m}$ before `=` in
  `\begin{aligned} = \mathbf{c}_{k,m}^H \mathbf{q}\end{aligned}`; we formalize the full chain
  $\boldsymbol{\gamma}_k^H\mathbf{H}\mathbf{Q}\mathbf{w}_m = \mathbf{c}_{k,m}^H \mathbf{q} =
  \tilde{\mathbf{c}}_{k,m}^H \tilde{\mathbf{q}}$. -/

public section

open scoped BigOperators Matrix ComplexOrder Kronecker

namespace Papers.arxiv_2505_08356

/-! ### Private Algebraic Helpers -/

private lemma isHermitian_real_smul {n : Type*} (r : ℝ) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : (r • A).IsHermitian := by
  ext i j
  have hij : star (A j i) = A i j := by
    simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j
  simpa [Matrix.conjTranspose_apply, Complex.real_smul] using congrArg ((r : ℂ) * ·) hij

private lemma real_smul_mulVec {m n : Type*} [Fintype n] (r : ℝ) (A : Matrix m n ℂ)
    (v : n → ℂ) : (r • A) *ᵥ v = r • (A *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Complex.real_smul, Finset.mul_sum, mul_assoc]

private lemma eq_zero_of_vecNormSq_eq_zero {ι : Type*} [Fintype ι] {u : ι → ℂ}
    (hu : vecNormSq u = 0) : u = 0 := by
  ext i
  have hle : Complex.normSq (u i) ≤ vecNormSq u := by
    rw [vecNormSq_def]
    exact Finset.single_le_sum (fun p _ ↦ Complex.normSq_nonneg (u p)) (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp (le_antisymm (hle.trans_eq hu) (Complex.normSq_nonneg (u i)))

/-! ### Rank-One Outer Product Matrices, Trace Identities, and EVD Extraction -/

/-- Rank-one Hermitian outer product matrix $\mathbf{W} = \mathbf{w}\mathbf{w}^H$. -/
public abbrev vecOuter {ι : Type*} (w : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec w (star w)
/-- Unfolding lemma for `vecOuter`. -/
theorem vecOuter_def {ι : Type*} (w : ι → ℂ) : vecOuter w = Matrix.vecMulVec w (star w) := by rfl
/-- Entrywise evaluation of `vecOuter`. -/
@[simp] theorem vecOuter_apply {ι : Type*} (w : ι → ℂ) (i j : ι) :
    vecOuter w i j = w i * star (w j) := by rfl
/-- The rank-one outer product `vecOuter w` vanishes if and only if `w = 0`. -/
theorem vecOuter_eq_zero_iff {ι : Type*} (w : ι → ℂ) : vecOuter w = 0 ↔ w = 0 := by
  rw [vecOuter_def, Matrix.vecMulVec_eq_zero]; simp [star_eq_zero]
/-- Every rank-one outer product matrix $\mathbf{w}\mathbf{w}^H$ is Hermitian. -/
theorem isHermitian_vecOuter {ι : Type*} (w : ι → ℂ) : (vecOuter w).IsHermitian := by
  ext i j; simp [mul_comm]
/-- Every rank-one outer product matrix $\mathbf{w}\mathbf{w}^H$ is positive semidefinite. -/
theorem posSemidef_vecOuter {ι : Type*} [Finite ι] (w : ι → ℂ) : (vecOuter w).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star w

/-- Every nonzero vector `w` induces a rank-one matrix `vecOuter w`. -/
theorem rank_vecOuter_eq_one {ι : Type*} [Fintype ι] {w : ι → ℂ} (hw : w ≠ 0) :
    (vecOuter w).rank = 1 := by
  classical
  have hle : (vecOuter w).rank ≤ 1 := by
    refine (Submodule.finrank_mono (show LinearMap.range (vecOuter w).mulVecLin ≤
        Submodule.span ℂ {w} from ?_)).trans (finrank_span_singleton hw).le
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, vecOuter_def, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w))
  have hpos : 0 < (vecOuter w).rank := Nat.pos_of_ne_zero fun hr0 ↦ hw <|
    (vecOuter_eq_zero_iff w).mp <| by
      ext i j
      have hmem : (vecOuter w) *ᵥ Pi.single j (1 : ℂ) ∈
          LinearMap.range (vecOuter w).mulVecLin := ⟨_, rfl⟩
      rw [Submodule.finrank_eq_zero.mp hr0, Submodule.mem_bot] at hmem
      simpa [Matrix.mulVec_single_one] using congrFun hmem i
  omega

/-- The real part of the trace of $\mathbf{w}\mathbf{w}^H$ equals $\|\mathbf{w}\|^2$. -/
theorem trace_vecOuter_re {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    (Matrix.trace (vecOuter w)).re = vecNormSq w := by
  rw [vecNormSq_def, Matrix.trace, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.normSq_apply]

/-- Conjugating `vecOuter q` by $\mathbf{A}^H$ on the left and $\mathbf{A}$ on the right yields
`vecOuter (Aᴴ *ᵥ q)`. -/
theorem conjTranspose_mul_vecOuter_mul {m n : Type*} [Fintype m]
    (A : Matrix m n ℂ) (q : m → ℂ) : Aᴴ * vecOuter q * A = vecOuter (Aᴴ *ᵥ q) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecOuter_apply, Matrix.mulVec,
    dotProduct, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ by ring

/-- Cyclic trace identity $\mathrm{Tr}((\mathbf{A}^H\mathbf{A})(\mathbf{w}\mathbf{w}^H)) =
\mathrm{Tr}((\mathbf{A}\mathbf{w})(\mathbf{A}\mathbf{w})^H)$. -/
theorem trace_conjTranspose_mul_self_mul_vecOuter {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (w : n → ℂ) :
    Matrix.trace (Aᴴ * A * vecOuter w) = Matrix.trace (vecOuter (A *ᵥ w)) := by
  have h := conjTranspose_mul_vecOuter_mul Aᴴ w
  rw [Matrix.conjTranspose_conjTranspose] at h; rw [Matrix.mul_assoc, Matrix.trace_mul_comm Aᴴ, h]

/-- Adjointness of `channelInner` and matrix-vector multiplication:
$\mathbf{u}^H (\mathbf{A}\mathbf{v}) = (\mathbf{A}^H\mathbf{u})^H \mathbf{v}$. -/
theorem channelInner_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℂ) (A : Matrix m n ℂ) (v : n → ℂ) :
    channelInner u (A *ᵥ v) = channelInner (Aᴴ *ᵥ u) v := by
  simp only [channelInner_def, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Left-hand adjointness of `channelInner` and matrix-vector multiplication:
$(\mathbf{A}\mathbf{u})^H \mathbf{v} = \mathbf{u}^H (\mathbf{A}^H\mathbf{v})$. -/
theorem channelInner_mulVec_left {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    channelInner (A *ᵥ u) v = channelInner u (Aᴴ *ᵥ v) := by
  rw [channelInner_mulVec, Matrix.conjTranspose_conjTranspose]

private lemma dotProduct_conjTranspose_mul_self_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← channelInner_eq_dotProduct, channelInner_mulVec,
    Matrix.conjTranspose_conjTranspose, channelInner_eq_dotProduct]

private lemma dotProduct_mul_conjTranspose_self_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (v : m → ℂ) :
    star v ⬝ᵥ ((A * Aᴴ) *ᵥ v) = star (Aᴴ *ᵥ v) ⬝ᵥ (Aᴴ *ᵥ v) := by
  have h := dotProduct_conjTranspose_mul_self_mulVec Aᴴ v
  rwa [Matrix.conjTranspose_conjTranspose] at h

/-- Trace of the product of two rank-one outer products:
$\mathrm{Tr}((\mathbf{u}\mathbf{u}^H)(\mathbf{v}\mathbf{v}^H)) =
(\mathbf{u}^H\mathbf{v})\overline{(\mathbf{u}^H\mathbf{v})}$. -/
theorem trace_vecOuter_mul_vecOuter {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    Matrix.trace (vecOuter u * vecOuter v) = channelInner u v * star (channelInner u v) := by
  simp only [Matrix.trace, channelInner_def, Matrix.diag_apply, Matrix.mul_apply, vecOuter_apply,
    star_sum, star_mul', star_star]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The real part of $\mathrm{Tr}((\mathbf{u}\mathbf{u}^H)(\mathbf{v}\mathbf{v}^H))$ equals
$|\mathbf{u}^H\mathbf{v}|^2$. -/
theorem trace_vecOuter_mul_vecOuter_re {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    (Matrix.trace (vecOuter u * vecOuter v)).re = Complex.normSq (channelInner u v) := by
  rw [trace_vecOuter_mul_vecOuter]; simp [Complex.normSq_apply]

/-- `Matrix.hermTraceInner A B` equals `(Matrix.trace (A * B)).re`. -/
theorem hermTraceInner_eq_trace_re {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    Matrix.hermTraceInner A B = (Matrix.trace (A * B)).re := by rw [Matrix.hermTraceInner_def]

/-- Pairing `A` with `vecOuter w` under `Matrix.hermTraceInner` recovers
`(star w ⬝ᵥ A *ᵥ w).re`. -/
theorem hermTraceInner_vecOuter {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (w : ι → ℂ) :
    Matrix.hermTraceInner A (vecOuter w) = (star w ⬝ᵥ A *ᵥ w).re :=
  Matrix.hermTraceInner_vecMulVec_self_star A w

/-- **Constructive EVD Rank-1 Extraction**: every complex PSD matrix `W` of rank at most $1$
decomposes as `vecOuter w = w wᴴ` via the eigenvalue decomposition of `W`. -/
theorem exists_vecOuter_eq_of_posSemidef_of_rank_le_one {n : Type*} [Fintype n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) (hrank : W.rank ≤ 1) :
    ∃ w : n → ℂ, W = vecOuter w := by
  classical
  by_cases hzero : ∀ k : n, hW.1.eigenvalues k = 0
  · exact ⟨0, by rw [(vecOuter_eq_zero_iff (0 : n → ℂ)).mpr rfl,
      hW.1.eigenvalues_eq_zero_iff.mp (funext hzero)]⟩
  · push Not at hzero; obtain ⟨i₀, hi₀⟩ := hzero
    have hsub : Subsingleton {i : n // hW.1.eigenvalues i ≠ 0} :=
      Fintype.card_le_one_iff_subsingleton.mp (by rwa [← hW.1.rank_eq_card_non_zero_eigs])
    have huniq : ∀ k : n, k ≠ i₀ → hW.1.eigenvalues k = 0 := fun k hne ↦ by
      by_contra hk
      exact hne (congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨k, hk⟩ ⟨i₀, hi₀⟩))
    let U : Matrix n n ℂ := hW.1.eigenvectorUnitary
    let lam0 : ℝ := hW.1.eigenvalues i₀
    have hsq : ((Real.sqrt lam0 : ℝ) : ℂ) * ((Real.sqrt lam0 : ℝ) : ℂ) = (lam0 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hW.eigenvalues_nonneg i₀)]
    refine ⟨fun i ↦ ((Real.sqrt lam0 : ℝ) : ℂ) * U i i₀, ?_⟩
    ext i j
    rw [hW.1.apply_eq_sum_eigenvalues i j, vecOuter_apply, Finset.sum_eq_single i₀]
    · simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      change (lam0 : ℂ) * U i i₀ * star (U j i₀) =
        ((Real.sqrt lam0 : ℝ) : ℂ) * U i i₀ * (((Real.sqrt lam0 : ℝ) : ℂ) * star (U j i₀))
      rw [← hsq]; ring
    · intro k _ hkne; simp [huniq k hkne]
    · intro hi0_mem; exact False.elim (hi0_mem (Finset.mem_univ i₀))

/-! ### Generic Separable Hermitian SINR-Constrained SDP Rank-1 Optimality -/

private noncomputable def genericSinrSdp {ι : Type*} {M : ℕ} (C : Matrix ι ι ℂ)
    (g : Fin M → ι → ℂ) (σ δ : Fin M → ℝ) :
    Optimization.SeparableHermitianSDP (Fin M) (Fin M) (fun _ ↦ ι) where
  cost _ := C; rhs k := δ k * σ k ^ 2
  constraint k m := if m = k then vecOuter (g k) else -(δ k) • vecOuter (g k)

private lemma genericSinrSdp_isHermitian {ι : Type*} {M : ℕ} {C : Matrix ι ι ℂ}
    (hC : C.IsHermitian) (g : Fin M → ι → ℂ) (σ δ : Fin M → ℝ) :
    (genericSinrSdp C g σ δ).IsHermitian := by
  refine ⟨fun _ ↦ hC, fun k m ↦ ?_⟩
  dsimp [genericSinrSdp]; split_ifs
  · exact isHermitian_vecOuter (g k)
  · exact isHermitian_real_smul (-δ k) (isHermitian_vecOuter (g k))

private lemma genericSinrSdp_constraint_sum {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (d : ℝ) (k : κ) (V : κ → Matrix ι ι ℂ) :
    (∑ m : κ, Matrix.hermTraceInner (if m = k then A else -d • A) (V m)) =
      Matrix.hermTraceInner A (V k) -
        d * ∑ m ∈ Finset.univ.erase k, Matrix.hermTraceInner A (V m) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; simp only [↓reduceIte]
  have hrest :
      (∑ m ∈ Finset.univ.erase k, Matrix.hermTraceInner (if m = k then A else -d • A) (V m)) =
        -(d * ∑ m ∈ Finset.univ.erase k, Matrix.hermTraceInner A (V m)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m hm ↦ by
      simp [Finset.ne_of_mem_erase hm, Matrix.hermTraceInner_smul_left]
  rw [hrest, sub_eq_add_neg]

private lemma exists_genericSinrSdp_rankOne_optimal {ι : Type*} [Fintype ι] {M : ℕ}
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (g : Fin M → ι → ℂ)
    (hker : ∀ k : Fin M, LinearMap.ker C.mulVecLin ≤ LinearMap.ker (vecOuter (g k)).mulVecLin)
    {W₀ : Fin M → Matrix ι ι ℂ} {σ δ : Fin M → ℝ} (hσ : ∀ k, σ k ≠ 0) (hδ : ∀ k, 0 ≤ δ k)
    (hFeas : (genericSinrSdp C g σ δ).IsPrimalFeasible W₀) :
    ∃ w : Fin M → ι → ℂ, (genericSinrSdp C g σ δ).IsPrimalOptimal (fun m ↦ vecOuter (w m)) := by
  classical
  let κ := {k : Fin M // 0 < δ k}
  let emb : κ ↪ Fin M := ⟨Subtype.val, Subtype.val_injective⟩
  let Ppos : Optimization.SeparableHermitianSDP κ κ (fun _ ↦ ι) :=
    { cost := fun _ ↦ C, rhs := fun j ↦ δ j.1 * σ j.1 ^ 2
      constraint := fun j i ↦ if i = j then vecOuter (g j.1) else -(δ j.1) • vecOuter (g j.1) }
  have hPpos_herm : Ppos.IsHermitian := ⟨fun _ ↦ hC.isHermitian, fun j i ↦ by
    dsimp [Ppos]; split_ifs
    · exact isHermitian_vecOuter _
    · exact isHermitian_real_smul (-δ j.1) (isHermitian_vecOuter _)⟩
  have hPpos_ker : ∀ j i : κ,
      LinearMap.ker (Ppos.cost i).mulVecLin ≤ LinearMap.ker (Ppos.constraint j i).mulVecLin := by
    intro j i v hv; simp only [Ppos, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have hgv : vecOuter (g j.1) *ᵥ v = 0 := hker j.1 hv
    split_ifs <;> [exact hgv; (rw [real_smul_mulVec, hgv, smul_zero])]
  have hsub (j : κ) : (Finset.univ.erase j).map emb ⊆ Finset.univ.erase j.1 := fun m hm ↦ by
    rcases Finset.mem_map.mp hm with ⟨i, hi, rfl⟩
    exact Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h), Finset.mem_univ _⟩
  let restrict (W : Fin M → Matrix ι ι ℂ) : κ → Matrix ι ι ℂ := fun j ↦ W j.1
  have hrestrict_feas {W : Fin M → Matrix ι ι ℂ}
      (hW : (genericSinrSdp C g σ δ).IsPrimalFeasible W) :
      Ppos.IsPrimalFeasible (restrict W) := by
    refine ⟨fun j ↦ hW.1 j.1, fun j ↦ ?_⟩
    have hWj := hW.2 j.1; simp only [genericSinrSdp, genericSinrSdp_constraint_sum] at hWj
    simp only [Ppos, genericSinrSdp_constraint_sum, restrict]
    let f := fun m ↦ Matrix.hermTraceInner (vecOuter (g j.1)) (W m)
    have hsum_le : (∑ i ∈ Finset.univ.erase j, f i.1) ≤ ∑ m ∈ Finset.univ.erase j.1, f m := by
      have hmap :
          (∑ i ∈ Finset.univ.erase j, f i.1) = ∑ m ∈ (Finset.univ.erase j).map emb, f m :=
        (Finset.sum_map (Finset.univ.erase j) emb f).symm
      rw [hmap]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hsub j)
        fun m _ _ ↦ (posSemidef_vecOuter _).hermTraceInner_nonneg (hW.1 m)
    linarith [mul_le_mul_of_nonneg_left hsum_le (hδ j.1)]
  obtain ⟨Vopt, hVopt⟩ := Ppos.exists_isPrimalOptimal_of_feasible_of_posSemidef_ker
    hPpos_herm (fun _ ↦ hC) hPpos_ker (hrestrict_feas hFeas)
  obtain ⟨Vstar, hVstar_opt, _, _, hVstar_rank⟩ :=
    Ppos.exists_isPrimalOptimal_rank_le_one_of_card_le hVopt (Nat.le_add_right _ 2)
  have hVstar_ne : ∀ j : κ, Vstar j ≠ 0 := fun j hj0 ↦ by
    have hj_feas := hVstar_opt.1.2 j
    simp only [Ppos, genericSinrSdp_constraint_sum, hj0,
      Matrix.hermTraceInner_zero_right, zero_sub] at hj_feas
    have hinter : 0 ≤ δ j.1 *
        ∑ i ∈ Finset.univ.erase j, Matrix.hermTraceInner (vecOuter (g j.1)) (Vstar i) :=
      mul_nonneg (hδ j.1) <| Finset.sum_nonneg fun i _ ↦
        (posSemidef_vecOuter _).hermTraceInner_nonneg (hVstar_opt.1.1 i)
    linarith [mul_pos j.2 (sq_pos_of_ne_zero (hσ j.1))]
  have hv_ex : ∀ j : κ, ∃ u : ι → ℂ, Vstar j = vecOuter u := fun j ↦
    exists_vecOuter_eq_of_posSemidef_of_rank_le_one
      (hVstar_opt.1.1 j) (hVstar_rank hVstar_ne j).le
  let w : Fin M → ι → ℂ := fun k ↦ if hk : 0 < δ k then (hv_ex ⟨k, hk⟩).choose else 0
  have hWpos (i : κ) : vecOuter (w i.1) = Vstar i := by
    simp only [w, i.2, ↓reduceDIte]; exact (hv_ex i).choose_spec.symm
  have hWzero {m : Fin M} (hm : ¬ 0 < δ m) : vecOuter (w m) = 0 := by
    simp only [w, hm, ↓reduceDIte, vecOuter_eq_zero_iff]
  refine ⟨w, ⟨fun m ↦ posSemidef_vecOuter (w m), fun k ↦ ?_⟩, fun W' hW' ↦ ?_⟩
  · simp only [genericSinrSdp, genericSinrSdp_constraint_sum]
    by_cases hk : 0 < δ k
    · have hsum_eq : (∑ m ∈ Finset.univ.erase k,
            Matrix.hermTraceInner (vecOuter (g k)) (vecOuter (w m))) =
          ∑ i ∈ Finset.univ.erase (⟨k, hk⟩ : κ),
            Matrix.hermTraceInner (vecOuter (g k)) (Vstar i) := by
        rw [← Finset.sum_subset (hsub ⟨k, hk⟩)]
        · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (hWpos i)
        · intro m hm hnot
          have hm0 : ¬ 0 < δ m := fun hp ↦ hnot <| Finset.mem_map.mpr ⟨⟨m, hp⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hm).1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, rfl⟩
          simp [hWzero hm0]
      have hpos_feas := hVstar_opt.1.2 ⟨k, hk⟩
      simp only [Ppos, genericSinrSdp_constraint_sum] at hpos_feas; rwa [hWpos ⟨k, hk⟩, hsum_eq]
    · simp [hWzero hk, le_antisymm (not_lt.mp hk) (hδ k)]
  · have hobj_eq : (genericSinrSdp C g σ δ).primalObjective (fun m ↦ vecOuter (w m)) =
        Ppos.primalObjective Vstar := by
      simp only [Optimization.SeparableHermitianSDP.primalObjective_def, genericSinrSdp, Ppos]
      rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
      · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hWpos j)
      · intro m _ hnot
        have hm0 : ¬ 0 < δ m :=
          fun hp ↦ hnot (Finset.mem_map.mpr ⟨⟨m, hp⟩, Finset.mem_univ _, rfl⟩)
        simp [hWzero hm0]
    calc (genericSinrSdp C g σ δ).primalObjective (fun m ↦ vecOuter (w m))
        = Ppos.primalObjective Vstar := hobj_eq
      _ ≤ Ppos.primalObjective (restrict W') := hVstar_opt.2 (restrict W') (hrestrict_feas hW')
      _ ≤ (genericSinrSdp C g σ δ).primalObjective W' := by
          simp only [Optimization.SeparableHermitianSDP.primalObjective_def, genericSinrSdp, Ppos,
            restrict]
          have hmap :
              (∑ x : κ, Matrix.hermTraceInner C (W' x.1)) =
                ∑ m ∈ Finset.univ.map emb, Matrix.hermTraceInner C (W' m) :=
            (Finset.sum_map Finset.univ emb (fun m ↦ Matrix.hermTraceInner C (W' m))).symm
          rw [hmap]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun m _ _ ↦ hC.hermTraceInner_nonneg (hW'.1 m)

/-! ### Substage 1: Optimizing the Digital Precoder for Fixed DMA Weights -/

/-- Per-stream transmit covariance matrix
$\mathbf{X}_m = (\mathbf{H}\mathbf{Q}\mathbf{w}_m)(\mathbf{H}\mathbf{Q}\mathbf{w}_m)^H$. -/
def transmitCovMatrix {Nr Nc : ℕ} (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) (wm : Fin Nr → ℂ) :
    Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ := vecOuter (apertureVec H Q wm)
/-- Unfolding lemma for `transmitCovMatrix`. -/
theorem transmitCovMatrix_def {Nr Nc : ℕ} (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) (wm : Fin Nr → ℂ) :
    transmitCovMatrix H Q wm = vecOuter (apertureVec H Q wm) := by rfl
/-- The transmit covariance matrix $\mathbf{X}_m$ is Hermitian. -/
theorem isHermitian_transmitCovMatrix {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (wm : Fin Nr → ℂ) : (transmitCovMatrix H Q wm).IsHermitian := isHermitian_vecOuter _
/-- The transmit covariance matrix $\mathbf{X}_m$ is positive semidefinite. -/
theorem posSemidef_transmitCovMatrix {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (wm : Fin Nr → ℂ) : (transmitCovMatrix H Q wm).PosSemidef := posSemidef_vecOuter _
/-- The real part of $\mathrm{Tr}(\mathbf{X}_m)$ equals
$\|\mathbf{H}\mathbf{Q}\mathbf{w}_m\|^2$. -/
theorem trace_transmitCovMatrix_re {Nr Nc : ℕ} (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) (wm : Fin Nr → ℂ) :
    (Matrix.trace (transmitCovMatrix H Q wm)).re = vecNormSq (apertureVec H Q wm) :=
  trace_vecOuter_re _

/-- Precoder Gram matrix $\mathbf{Z} = (\mathbf{H}\mathbf{Q})^H (\mathbf{H}\mathbf{Q})$. -/
def precoderGramMatrix {Nr Nc : ℕ} (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) : Matrix (Fin Nr) (Fin Nr) ℂ := (H * Q)ᴴ * (H * Q)
/-- Unfolding lemma for `precoderGramMatrix`. -/
theorem precoderGramMatrix_def {Nr Nc : ℕ} (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) :
    precoderGramMatrix H Q = (H * Q)ᴴ * (H * Q) := by rfl
/-- The precoder Gram matrix $\mathbf{Z}$ is Hermitian. -/
theorem isHermitian_precoderGramMatrix {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) :
    (precoderGramMatrix H Q).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self (H * Q)
/-- The precoder Gram matrix $\mathbf{Z}$ is positive semidefinite. -/
theorem posSemidef_precoderGramMatrix {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) :
    (precoderGramMatrix H Q).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (H * Q)

/-- Cyclic trace identity $\mathrm{Tr}(\mathbf{Z}\mathbf{W}_m) = \mathrm{Tr}(\mathbf{X}_m)$. -/
theorem trace_precoderGramMatrix_mul_vecOuter {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (wm : Fin Nr → ℂ) : Matrix.trace (precoderGramMatrix H Q * vecOuter wm) =
      Matrix.trace (transmitCovMatrix H Q wm) := by
  rw [precoderGramMatrix_def, transmitCovMatrix_def, apertureVec_def,
    trace_conjTranspose_mul_self_mul_vecOuter]

/-- Total downlink transmit power $\sum_{m=1}^M \mathrm{Tr}(\mathbf{Z}\mathbf{W}_m)$
for $\mathbf{W}_m = \mathbf{w}_m\mathbf{w}_m^H$. -/
theorem totalTransmitPower_eq_sum_trace_precoderGram {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) : totalTransmitPower H Q w =
      ∑ m : Fin M, (Matrix.trace (precoderGramMatrix H Q * vecOuter (w m))).re := by
  rw [totalTransmitPower_def]; exact Finset.sum_congr rfl fun m _ ↦ by
    rw [trace_precoderGramMatrix_mul_vecOuter, trace_transmitCovMatrix_re]

/-- Effective digital-domain channel $\mathbf{g}_k = (\mathbf{H}\mathbf{Q})^H
\boldsymbol{\gamma}_k \in \mathbb{C}^{N_{\mathrm{r}}}$. -/
def effectivePrecoderChannel {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) : Fin Nr → ℂ := (H * Q)ᴴ *ᵥ γk
/-- Unfolding lemma for `effectivePrecoderChannel`. -/
theorem effectivePrecoderChannel_def {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) :
    effectivePrecoderChannel γk H Q = (H * Q)ᴴ *ᵥ γk := by rfl

/-- Per-user effective channel Gram matrix $\mathbf{P}_k = \mathbf{g}_k \mathbf{g}_k^H$. -/
def userChannelGramMatrix {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) : Matrix (Fin Nr) (Fin Nr) ℂ :=
  vecOuter (effectivePrecoderChannel γk H Q)
/-- Unfolding lemma for `userChannelGramMatrix`. -/
theorem userChannelGramMatrix_def {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) :
    userChannelGramMatrix γk H Q = vecOuter (effectivePrecoderChannel γk H Q) := by rfl
/-- The user channel Gram matrix $\mathbf{P}_k$ is Hermitian. -/
theorem isHermitian_userChannelGramMatrix {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) :
    (userChannelGramMatrix γk H Q).IsHermitian := isHermitian_vecOuter _
/-- The user channel Gram matrix $\mathbf{P}_k$ is positive semidefinite. -/
theorem posSemidef_userChannelGramMatrix {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) :
    (userChannelGramMatrix γk H Q).PosSemidef := posSemidef_vecOuter _

/-- $\boldsymbol{\gamma}_k^H (\mathbf{H}\mathbf{Q}\mathbf{w}_m) =
((\mathbf{H}\mathbf{Q})^H\boldsymbol{\gamma}_k)^H \mathbf{w}_m$. -/
theorem channelInner_apertureVec_eq_effectivePrecoderChannel {Nr Nc : ℕ}
    (γk : Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) (wm : Fin Nr → ℂ) :
    channelInner γk (apertureVec H Q wm) =
      channelInner (effectivePrecoderChannel γk H Q) wm := by
  rw [apertureVec_def, effectivePrecoderChannel_def, channelInner_mulVec]

/-- Received power at User $k$ from stream $m$ expressed as
$\mathrm{Tr}(\mathbf{P}_k\mathbf{W}_m)$ with $\mathbf{W}_m = \mathbf{w}_m\mathbf{w}_m^H$. -/
theorem receivedBeamPower_eq_trace_userChannelGram {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (wm : Fin Nr → ℂ) : receivedBeamPower γk H Q wm =
      (Matrix.trace (userChannelGramMatrix γk H Q * vecOuter wm)).re := by
  rw [receivedBeamPower_def, channelInner_apertureVec_eq_effectivePrecoderChannel,
    userChannelGramMatrix_def, trace_vecOuter_mul_vecOuter_re]

/-- Objective functional $\sum_{m=1}^M \mathrm{Tr}(\mathbf{Z}\mathbf{W}_m)$ of Substage 1 SDP. -/
def substage1SdpObjective {Nr Nc M : ℕ} (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) (W : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ) : ℝ :=
  ∑ m : Fin M, (Matrix.trace (precoderGramMatrix H Q * W m)).re
/-- Unfolding lemma for `substage1SdpObjective`. -/
theorem substage1SdpObjective_def {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (W : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ) :
    substage1SdpObjective H Q W =
      ∑ m : Fin M, (Matrix.trace (precoderGramMatrix H Q * W m)).re := by rfl

/-- Linearized SINR margin $\mathrm{Tr}(\mathbf{P}_k \mathbf{W}_k) - \delta_k \sum_{m \ne k}
\mathrm{Tr}(\mathbf{P}_k \mathbf{W}_m) - \delta_k \sigma_k^2$ in Substage 1. -/
def substage1SinrMargin {Nr Nc M : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (W : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ) (σk δk : ℝ) (k : Fin M) : ℝ :=
  (Matrix.trace (userChannelGramMatrix γk H Q * W k)).re -
    δk * (∑ m ∈ Finset.univ.erase k, (Matrix.trace (userChannelGramMatrix γk H Q * W m)).re) -
    δk * σk ^ 2
/-- Unfolding lemma for `substage1SinrMargin`. -/
theorem substage1SinrMargin_def {Nr Nc M : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (W : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ) (σk δk : ℝ) (k : Fin M) :
    substage1SinrMargin γk H Q W σk δk k =
      (Matrix.trace (userChannelGramMatrix γk H Q * W k)).re -
        δk * (∑ m ∈ Finset.univ.erase k,
          (Matrix.trace (userChannelGramMatrix γk H Q * W m)).re) - δk * σk ^ 2 := by rfl

/-- Feasibility predicate for the Substage 1 SDP relaxation. -/
def IsSubstage1SdpFeasible {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (W : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ) (σ δ : Fin M → ℝ) : Prop :=
  (∀ k : Fin M, 0 ≤ substage1SinrMargin (γ k) H Q W (σ k) (δ k) k) ∧
    (∀ m : Fin M, (W m).PosSemidef)
/-- Unfolding equivalence for `IsSubstage1SdpFeasible`. -/
@[simp] theorem isSubstage1SdpFeasible_iff {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (W : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ) (σ δ : Fin M → ℝ) :
    IsSubstage1SdpFeasible γ H Q W σ δ ↔
      (∀ k : Fin M, 0 ≤ substage1SinrMargin (γ k) H Q W (σ k) (δ k) k) ∧
        (∀ m : Fin M, (W m).PosSemidef) := by rfl

/-- On rank-one matrices `vecOuter (w m)`, `substage1SdpObjective` equals `totalTransmitPower`. -/
theorem substage1SdpObjective_vecOuter {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) :
    substage1SdpObjective H Q (fun m ↦ vecOuter (w m)) = totalTransmitPower H Q w :=
  (totalTransmitPower_eq_sum_trace_precoderGram H Q w).symm

/-- On rank-one matrices `vecOuter (w m)`, `substage1SinrMargin` reduces to
$P_{\mathrm{Rx},k,k} - \delta_k \sum_{m \ne k} P_{\mathrm{Rx},k,m} - \delta_k \sigma_k^2$. -/
theorem substage1SinrMargin_vecOuter {Nr Nc M : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) (σk δk : ℝ) (k : Fin M) :
    substage1SinrMargin γk H Q (fun m ↦ vecOuter (w m)) σk δk k =
      receivedBeamPower γk H Q (w k) - δk * interferencePower γk H Q w k - δk * σk ^ 2 := by
  rw [substage1SinrMargin_def, interferencePower_def]
  simp_rw [← receivedBeamPower_eq_trace_userChannelGram]

/-- For nonzero noise $\sigma_k \ne 0$, nonnegativity of `substage1SinrMargin` on rank-one
matrices is equivalent to $\mathrm{SINR}_k \ge \delta_k$. -/
theorem substage1SinrMargin_vecOuter_nonneg_iff {Nr Nc M : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) {σk : ℝ} (hσ : σk ≠ 0) (δk : ℝ) (k : Fin M) :
    0 ≤ substage1SinrMargin γk H Q (fun m ↦ vecOuter (w m)) σk δk k ↔
      δk ≤ userSinr γk H Q w σk k := by
  have hdenom : 0 < interferencePower γk H Q w k + σk ^ 2 :=
    add_pos_of_nonneg_of_pos (interferencePower_nonneg γk H Q w k) (sq_pos_of_ne_zero hσ)
  rw [substage1SinrMargin_vecOuter, userSinr_def, le_div_iff₀ hdenom]
  constructor <;> intro h <;> linarith

/-- Equivalence between `SatisfiesSinrConstraint` and nonnegativity of all Substage 1 SINR margins
on rank-one outer products when $\sigma_k \ne 0$. -/
theorem satisfiesSinrConstraint_iff_substage1SinrMargin {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) (w : Fin M → Fin Nr → ℂ)
    {σ : Fin M → ℝ} (hσ : ∀ k, σ k ≠ 0) (δ : Fin M → ℝ) :
    SatisfiesSinrConstraint γ H Q w σ δ ↔ ∀ k : Fin M,
      0 ≤ substage1SinrMargin (γ k) H Q (fun m ↦ vecOuter (w m)) (σ k) (δ k) k := by
  rw [satisfiesSinrConstraint_iff]; exact forall_congr' fun k ↦
    (substage1SinrMargin_vecOuter_nonneg_iff (γ k) H Q w (hσ k) (δ k) k).symm

/-- Rank-one matrices `vecOuter (w m)` are Substage 1 SDP feasible iff `w` satisfies all user
SINR constraints. -/
theorem isSubstage1SdpFeasible_vecOuter_iff {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) {σ : Fin M → ℝ} (hσ : ∀ k, σ k ≠ 0) (δ : Fin M → ℝ) :
    IsSubstage1SdpFeasible γ H Q (fun m ↦ vecOuter (w m)) σ δ ↔
      SatisfiesSinrConstraint γ H Q w σ δ := by
  rw [isSubstage1SdpFeasible_iff, ← satisfiesSinrConstraint_iff_substage1SinrMargin γ H Q w hσ δ]
  exact and_iff_left (fun m ↦ posSemidef_vecOuter (w m))

/-- Global optimality of rank-one solutions to the Substage 1 SDP relaxation. -/
theorem substage1_rankOne_global_optimal {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (W : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ) (w : Fin M → Fin Nr → ℂ) {σ : Fin M → ℝ}
    (hσ : ∀ k, σ k ≠ 0) (δ : Fin M → ℝ) (hFeas : IsSubstage1SdpFeasible γ H Q W σ δ)
    (hOpt : ∀ W' : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ,
      IsSubstage1SdpFeasible γ H Q W' σ δ →
        substage1SdpObjective H Q W ≤ substage1SdpObjective H Q W')
    (hRankOne : ∀ m : Fin M, W m = vecOuter (w m)) : SatisfiesSinrConstraint γ H Q w σ δ ∧
      ∀ w' : Fin M → Fin Nr → ℂ, SatisfiesSinrConstraint γ H Q w' σ δ →
        totalTransmitPower H Q w ≤ totalTransmitPower H Q w' := by
  have hW : W = fun m ↦ vecOuter (w m) := funext hRankOne; subst hW
  refine ⟨(isSubstage1SdpFeasible_vecOuter_iff γ H Q w hσ δ).mp hFeas, fun w' hw' ↦ ?_⟩
  have hle := hOpt _ ((isSubstage1SdpFeasible_vecOuter_iff γ H Q w' hσ δ).mpr hw')
  rwa [substage1SdpObjective_vecOuter, substage1SdpObjective_vecOuter] at hle

/-- Canonical `Optimization.SeparableHermitianSDP` formulation of the Substage 1 digital precoder
relaxation. -/
noncomputable def substage1Sdp {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (σ δ : Fin M → ℝ) :
    Optimization.SeparableHermitianSDP (Fin M) (Fin M) (fun _ ↦ Fin Nr) :=
  genericSinrSdp (precoderGramMatrix H Q) (fun k ↦ effectivePrecoderChannel (γ k) H Q) σ δ
/-- Cost matrix accessor for `substage1Sdp`. -/
theorem substage1Sdp_cost {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (σ δ : Fin M → ℝ) (m : Fin M) :
    (substage1Sdp γ H Q σ δ).cost m = precoderGramMatrix H Q := by rfl
/-- Constraint matrix accessor for `substage1Sdp`. -/
theorem substage1Sdp_constraint {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (σ δ : Fin M → ℝ) (k m : Fin M) : (substage1Sdp γ H Q σ δ).constraint k m =
      if m = k then userChannelGramMatrix (γ k) H Q
      else -(δ k) • userChannelGramMatrix (γ k) H Q := by rfl
/-- Right-hand side accessor for `substage1Sdp`. -/
theorem substage1Sdp_rhs {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (σ δ : Fin M → ℝ) (k : Fin M) : (substage1Sdp γ H Q σ δ).rhs k = δ k * σ k ^ 2 := by rfl

/-- Every cost and constraint matrix in `substage1Sdp` is Hermitian. -/
theorem substage1Sdp_isHermitian {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (σ δ : Fin M → ℝ) : (substage1Sdp γ H Q σ δ).IsHermitian :=
  genericSinrSdp_isHermitian (isHermitian_precoderGramMatrix H Q) _ σ δ

/-- The primal objective of `substage1Sdp` coincides with `substage1SdpObjective`. -/
theorem substage1Sdp_primalObjective_eq {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (W : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ) (σ δ : Fin M → ℝ) :
    (substage1Sdp γ H Q σ δ).primalObjective W = substage1SdpObjective H Q W := by
  simp [Optimization.SeparableHermitianSDP.primalObjective_def, substage1Sdp_cost,
    substage1SdpObjective_def, hermTraceInner_eq_trace_re]

/-- Primal feasibility of `W` for `substage1Sdp` is equivalent to `IsSubstage1SdpFeasible`. -/
theorem substage1Sdp_isPrimalFeasible_iff {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (W : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ) (σ δ : Fin M → ℝ) :
    (substage1Sdp γ H Q σ δ).IsPrimalFeasible W ↔ IsSubstage1SdpFeasible γ H Q W σ δ := by
  rw [Optimization.SeparableHermitianSDP.isPrimalFeasible_iff, isSubstage1SdpFeasible_iff,
    and_comm]
  refine and_congr (forall_congr' fun k ↦ ?_) Iff.rfl
  simp only [substage1Sdp_constraint, substage1Sdp_rhs]
  rw [genericSinrSdp_constraint_sum, substage1SinrMargin_def]
  simp only [hermTraceInner_eq_trace_re]
  constructor <;> intro h <;> linarith

/-- Unconditional kernel inclusion: $\ker(\mathbf{Z}) \le \ker(\mathbf{P}_k)$. -/
theorem ker_precoderGramMatrix_le_userChannelGram {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) :
    LinearMap.ker (precoderGramMatrix H Q).mulVecLin ≤
      LinearMap.ker (userChannelGramMatrix γk H Q).mulVecLin := by
  intro v hv; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have hquad : star v ⬝ᵥ (precoderGramMatrix H Q *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  rw [precoderGramMatrix_def, dotProduct_conjTranspose_mul_self_mulVec] at hquad
  have hHQv : (H * Q) *ᵥ v = 0 := eq_zero_of_vecNormSq_eq_zero <| by
    rw [vecNormSq_eq_channelInner_self, channelInner_eq_dotProduct, hquad, Complex.zero_re]
  have hinner : star (effectivePrecoderChannel γk H Q) ⬝ᵥ v = 0 := by
    rw [← channelInner_eq_dotProduct, effectivePrecoderChannel_def, ← channelInner_mulVec, hHQv,
      channelInner_def]; simp
  rw [userChannelGramMatrix_def, vecOuter_def, Matrix.vecMulVec_mulVec, hinner,
    MulOpposite.op_zero, zero_smul]

/-- Unconditional kernel inclusion for `substage1Sdp`. -/
theorem substage1Sdp_ker_le {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (σ δ : Fin M → ℝ) (k m : Fin M) :
    LinearMap.ker ((substage1Sdp γ H Q σ δ).cost m).mulVecLin ≤
      LinearMap.ker ((substage1Sdp γ H Q σ δ).constraint k m).mulVecLin := by
  intro v hv; simp only [substage1Sdp_cost, substage1Sdp_constraint, LinearMap.mem_ker,
    Matrix.mulVecLin_apply] at hv ⊢
  have hPv : userChannelGramMatrix (γ k) H Q *ᵥ v = 0 :=
    ker_precoderGramMatrix_le_userChannelGram (γ k) H Q hv
  split_ifs <;> [exact hPv; (rw [real_smul_mulVec, hPv, smul_zero])]

/-- **Substage 1 SDP Optimal Attainment**: whenever `IsSubstage1SdpFeasible γ H Q W₀ σ δ` holds,
the Substage 1 SDP attains a global optimal PSD solution tuple `W`. -/
theorem exists_substage1_sdp_optimal {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (W₀ : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ) (σ δ : Fin M → ℝ)
    (hFeas : IsSubstage1SdpFeasible γ H Q W₀ σ δ) :
    ∃ W : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ, IsSubstage1SdpFeasible γ H Q W σ δ ∧
      ∀ W' : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ, IsSubstage1SdpFeasible γ H Q W' σ δ →
        substage1SdpObjective H Q W ≤ substage1SdpObjective H Q W' := by
  obtain ⟨W, hWopt⟩ :=
    (substage1Sdp γ H Q σ δ).exists_isPrimalOptimal_of_feasible_of_posSemidef_ker
      (substage1Sdp_isHermitian γ H Q σ δ) (fun _ ↦ posSemidef_precoderGramMatrix H Q)
      (substage1Sdp_ker_le γ H Q σ δ) ((substage1Sdp_isPrimalFeasible_iff γ H Q W₀ σ δ).mpr hFeas)
  refine ⟨W, (substage1Sdp_isPrimalFeasible_iff γ H Q W σ δ).mp hWopt.1, fun W' hW' ↦ ?_⟩
  simpa only [substage1Sdp_primalObjective_eq] using
    hWopt.2 W' ((substage1Sdp_isPrimalFeasible_iff γ H Q W' σ δ).mpr hW')

/-- **Unconditional Substage 1 Global Rank-1 Optimality**: whenever `σ k ≠ 0`, `0 ≤ δ k` for all
$k$, and `IsSubstage1SdpFeasible γ H Q W₀ σ δ` holds, there exist rank-1 optimal precoders
`w : Fin M → Fin Nr → ℂ`. -/
theorem exists_substage1_rankOne_optimal {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (W₀ : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ) (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (hδ : ∀ k, 0 ≤ δ k) (hFeas : IsSubstage1SdpFeasible γ H Q W₀ σ δ) :
    ∃ w : Fin M → Fin Nr → ℂ, SatisfiesSinrConstraint γ H Q w σ δ ∧
      (∀ W' : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ, IsSubstage1SdpFeasible γ H Q W' σ δ →
        substage1SdpObjective H Q (fun m ↦ vecOuter (w m)) ≤ substage1SdpObjective H Q W') ∧
      (∀ w' : Fin M → Fin Nr → ℂ, SatisfiesSinrConstraint γ H Q w' σ δ →
        totalTransmitPower H Q w ≤ totalTransmitPower H Q w') := by
  obtain ⟨w, hw⟩ := exists_genericSinrSdp_rankOne_optimal (posSemidef_precoderGramMatrix H Q)
    (fun k ↦ effectivePrecoderChannel (γ k) H Q)
    (fun k ↦ ker_precoderGramMatrix_le_userChannelGram (γ k) H Q) hσ hδ
    ((substage1Sdp_isPrimalFeasible_iff γ H Q W₀ σ δ).mpr hFeas)
  have hOpt_w : ∀ W' : Fin M → Matrix (Fin Nr) (Fin Nr) ℂ, IsSubstage1SdpFeasible γ H Q W' σ δ →
      substage1SdpObjective H Q (fun m ↦ vecOuter (w m)) ≤ substage1SdpObjective H Q W' :=
    fun W' hW' ↦ by
      have hle := hw.2 W' ((substage1Sdp_isPrimalFeasible_iff γ H Q W' σ δ).mpr hW')
      change (substage1Sdp γ H Q σ δ).primalObjective (fun m ↦ vecOuter (w m)) ≤
        (substage1Sdp γ H Q σ δ).primalObjective W' at hle
      simpa only [substage1Sdp_primalObjective_eq] using hle
  obtain ⟨hSinr, hMinP⟩ := substage1_rankOne_global_optimal γ H Q _ w hσ δ
    ((substage1Sdp_isPrimalFeasible_iff γ H Q _ σ δ).mp hw.1) hOpt_w (fun _ ↦ rfl)
  exact ⟨w, hSinr, hOpt_w, hMinP⟩

/-- Canonical `Optimization.SeparableHermitianSDP` formulation of the Fully Digital (FD) downlink
precoding SDP (`H = 1, Q = 1` on `Fin Nr × Fin Nc`). -/
noncomputable def fdSdp {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ) (σ δ : Fin M → ℝ) :
    Optimization.SeparableHermitianSDP (Fin M) (Fin M) (fun _ ↦ Fin Nr × Fin Nc) :=
  genericSinrSdp (1 : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) γ σ δ
/-- Cost matrix accessor for `fdSdp`. -/
theorem fdSdp_cost {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ) (σ δ : Fin M → ℝ)
    (m : Fin M) : (fdSdp γ σ δ).cost m = 1 := by rfl
/-- Constraint matrix accessor for `fdSdp`. -/
theorem fdSdp_constraint {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ) (σ δ : Fin M → ℝ)
    (k m : Fin M) : (fdSdp γ σ δ).constraint k m =
      if m = k then vecOuter (γ k) else -(δ k) • vecOuter (γ k) := by rfl
/-- Right-hand side accessor for `fdSdp`. -/
theorem fdSdp_rhs {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ) (σ δ : Fin M → ℝ) (k : Fin M) :
    (fdSdp γ σ δ).rhs k = δ k * σ k ^ 2 := by rfl
/-- Every cost and constraint matrix in `fdSdp` is Hermitian. -/
theorem fdSdp_isHermitian {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ) (σ δ : Fin M → ℝ) :
    (fdSdp γ σ δ).IsHermitian := genericSinrSdp_isHermitian Matrix.isHermitian_one γ σ δ

/-- On rank-one outer products `vecOuter (wFD m)`, the primal objective of `fdSdp` equals
`fdTotalTransmitPower wFD`. -/
theorem fdSdp_primalObjective_vecOuter {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (σ δ : Fin M → ℝ) (wFD : Fin M → Fin Nr × Fin Nc → ℂ) :
    (fdSdp γ σ δ).primalObjective (fun m ↦ vecOuter (wFD m)) = fdTotalTransmitPower wFD := by
  simp only [Optimization.SeparableHermitianSDP.primalObjective_def, fdSdp_cost,
    hermTraceInner_eq_trace_re, Matrix.one_mul, trace_vecOuter_re, fdTotalTransmitPower_def]

/-- Rank-one matrices `vecOuter (wFD m)` are primal feasible for `fdSdp` iff
`IsFeasibleFdBeamformer γ wFD σ δ` holds (for `σ k ≠ 0`). -/
theorem fdSdp_isPrimalFeasible_vecOuter_iff {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (wFD : Fin M → Fin Nr × Fin Nc → ℂ) {σ : Fin M → ℝ} (hσ : ∀ k, σ k ≠ 0) (δ : Fin M → ℝ) :
    (fdSdp γ σ δ).IsPrimalFeasible (fun m ↦ vecOuter (wFD m)) ↔
      IsFeasibleFdBeamformer γ wFD σ δ := by
  rw [Optimization.SeparableHermitianSDP.isPrimalFeasible_iff, isFeasibleFdBeamformer_iff]
  refine (and_iff_right (fun m ↦ posSemidef_vecOuter (wFD m))).trans (forall_congr' fun k ↦ ?_)
  simp only [fdSdp_constraint, fdSdp_rhs]
  rw [genericSinrSdp_constraint_sum, fdUserSinr_def]
  simp only [hermTraceInner_eq_trace_re, trace_vecOuter_mul_vecOuter_re]
  have hdenom : 0 < (∑ m ∈ Finset.univ.erase k, Complex.normSq (channelInner (γ k) (wFD m))) +
      σ k ^ 2 := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun m _ ↦ Complex.normSq_nonneg _) (sq_pos_of_ne_zero (hσ k))
  rw [le_div_iff₀ hdenom]; constructor <;> intro h <;> linarith

/-- **Unconditional Fully Digital (FD) Global Rank-1 Optimality**. -/
theorem exists_fd_rankOne_optimal {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (wFD₀ : Fin M → Fin Nr × Fin Nc → ℂ) (σ δ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (hδ : ∀ k, 0 ≤ δ k) (hFeas : IsFeasibleFdBeamformer γ wFD₀ σ δ) :
    ∃ wFD : Fin M → Fin Nr × Fin Nc → ℂ, IsFeasibleFdBeamformer γ wFD σ δ ∧
      (∀ W' : Fin M → Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ,
        (fdSdp γ σ δ).IsPrimalFeasible W' →
          (fdSdp γ σ δ).primalObjective (fun m ↦ vecOuter (wFD m)) ≤
            (fdSdp γ σ δ).primalObjective W') ∧
      (∀ wFD' : Fin M → Fin Nr × Fin Nc → ℂ, IsFeasibleFdBeamformer γ wFD' σ δ →
        fdTotalTransmitPower wFD ≤ fdTotalTransmitPower wFD') := by
  have hker (k : Fin M) :
      LinearMap.ker (1 : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ).mulVecLin ≤
        LinearMap.ker (vecOuter (γ k)).mulVecLin := by
    intro v hv; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.one_mulVec] at hv ⊢
    rw [hv, Matrix.mulVec_zero]
  obtain ⟨wFD, hwFD_opt⟩ :=
    exists_genericSinrSdp_rankOne_optimal Matrix.PosSemidef.one γ hker hσ hδ
      ((fdSdp_isPrimalFeasible_vecOuter_iff γ wFD₀ hσ δ).mpr hFeas)
  refine ⟨wFD, (fdSdp_isPrimalFeasible_vecOuter_iff γ wFD hσ δ).mp hwFD_opt.1, hwFD_opt.2,
    fun wFD' hwFD' ↦ ?_⟩
  have hle := hwFD_opt.2 _ ((fdSdp_isPrimalFeasible_vecOuter_iff γ wFD' hσ δ).mpr hwFD')
  rwa [← fdSdp_primalObjective_vecOuter γ σ δ wFD, ← fdSdp_primalObjective_vecOuter γ σ δ wFD']

/-! ### Substage 2: Optimizing the DMA Weights for Fixed Digital Precoders -/

/-- Column-major vectorization $\mathbf{q} = \mathrm{vec}(\mathbf{Q}) \in
\mathbb{C}^{N_{\mathrm{r}}^2 N_{\mathrm{c}}}$ of a DMA weight matrix $\mathbf{Q}$. -/
def vecDmaMatrix {Nr Nc : ℕ} (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) :
    Fin Nr × (Fin Nr × Fin Nc) → ℂ := Matrix.vec Q
/-- Unfolding lemma for `vecDmaMatrix`. -/
theorem vecDmaMatrix_def {Nr Nc : ℕ} (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) :
    vecDmaMatrix Q = fun p ↦ Q p.2 p.1 := by rfl
/-- Identification of `vecDmaMatrix Q` with `Matrix.vec Q`. -/
theorem vecDmaMatrix_eq_vec {Nr Nc : ℕ} (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ) :
    vecDmaMatrix Q = Matrix.vec Q := by rfl
/-- Entrywise evaluation of `vecDmaMatrix`. -/
@[simp] theorem vecDmaMatrix_apply {Nr Nc : ℕ} (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (p : Fin Nr × (Fin Nr × Fin Nc)) : vecDmaMatrix Q p = Q p.2 p.1 := by rfl

/-- Reduced active DMA weight vector $\tilde{\mathbf{q}} \in \mathbb{C}^N$ obtained by removing
structural zeros of $\mathrm{vec}(\mathbf{Q})$. -/
def activeDmaVec {Nr Nc : ℕ} (q : Fin Nr → Fin Nc → ℂ) : Fin Nr × Fin Nc → ℂ := fun p ↦ q p.1 p.2
/-- Unfolding lemma for `activeDmaVec`. -/
theorem activeDmaVec_def {Nr Nc : ℕ} (q : Fin Nr → Fin Nc → ℂ) :
    activeDmaVec q = fun p ↦ q p.1 p.2 := by rfl
/-- Entrywise evaluation of `activeDmaVec`. -/
@[simp] theorem activeDmaVec_apply {Nr Nc : ℕ} (q : Fin Nr → Fin Nc → ℂ) (p : Fin Nr × Fin Nc) :
    activeDmaVec q p = q p.1 p.2 := by rfl

/-- Reconstruction of the 2D weight table $q_{i,l}$ from $\tilde{\mathbf{q}} \in \mathbb{C}^N$. -/
def unflattenDmaVec {Nr Nc : ℕ} (qTilde : Fin Nr × Fin Nc → ℂ) : Fin Nr → Fin Nc → ℂ :=
  fun i l ↦ qTilde (i, l)
/-- Unfolding lemma for `unflattenDmaVec`. -/
theorem unflattenDmaVec_def {Nr Nc : ℕ} (qTilde : Fin Nr × Fin Nc → ℂ) :
    unflattenDmaVec qTilde = fun i l ↦ qTilde (i, l) := by rfl
/-- Entrywise evaluation of `unflattenDmaVec`. -/
@[simp] theorem unflattenDmaVec_apply {Nr Nc : ℕ} (qTilde : Fin Nr × Fin Nc → ℂ)
    (i : Fin Nr) (l : Fin Nc) : unflattenDmaVec qTilde i l = qTilde (i, l) := by rfl
/-- Flattening and unflattening a DMA weight vector are inverse operations. -/
@[simp] theorem activeDmaVec_unflatten {Nr Nc : ℕ} (qTilde : Fin Nr × Fin Nc → ℂ) :
    activeDmaVec (unflattenDmaVec qTilde) = qTilde := by rfl
/-- Unflattening and flattening a 2D DMA weight family are inverse operations. -/
@[simp] theorem unflattenDmaVec_active {Nr Nc : ℕ} (q : Fin Nr → Fin Nc → ℂ) :
    unflattenDmaVec (activeDmaVec q) = q := by rfl

/-- For $\mathbf{Q} = \mathrm{dmaWeightMatrix}(q)$, $\mathrm{vec}(\mathbf{Q})$ equals
$\tilde{\mathbf{q}}_{(i,l)}$ when $i = n$ and vanishes otherwise. -/
theorem vecDmaMatrix_dmaWeightMatrix {Nr Nc : ℕ} (q : Fin Nr → Fin Nc → ℂ)
    (r : Fin Nr × (Fin Nr × Fin Nc)) :
    vecDmaMatrix (dmaWeightMatrix q) r = if r.2.1 = r.1 then activeDmaVec q r.2 else 0 := by simp

/-- Full Kronecker factor matrix
$\mathbf{A}_m = (\mathbf{w}_m^T \otimes \mathbf{H})^H \in \mathbb{C}^{L \times N}$. -/
def fullKroneckerMatrix {Nr Nc : ℕ} (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (wm : Fin Nr → ℂ) : Matrix (Fin Nr × (Fin Nr × Fin Nc)) (Fin Nr × Fin Nc) ℂ :=
  ((Matrix.replicateRow Unit wm ⊗ₖ H)ᴴ).submatrix id (fun c ↦ ((), c))
/-- Unfolding lemma for `fullKroneckerMatrix`. -/
theorem fullKroneckerMatrix_def {Nr Nc : ℕ} (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (wm : Fin Nr → ℂ) : fullKroneckerMatrix H wm =
      ((Matrix.replicateRow Unit wm ⊗ₖ H)ᴴ).submatrix id (fun c ↦ ((), c)) := by rfl
/-- Entrywise evaluation of `fullKroneckerMatrix`. -/
@[simp] theorem fullKroneckerMatrix_apply {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (wm : Fin Nr → ℂ)
    (r : Fin Nr × (Fin Nr × Fin Nc)) (c : Fin Nr × Fin Nc) :
    fullKroneckerMatrix H wm r c = star (wm r.1 * H c r.2) := by
  simp [fullKroneckerMatrix, Matrix.replicateRow_apply]

/-- Reduced weight action matrix $\tilde{\mathbf{A}}_m \in \mathbb{C}^{N \times N}$ formed by
removing rows corresponding to structural zeros of $\mathrm{vec}(\mathbf{Q})$. -/
def reducedWeightMatrixA {Nr Nc : ℕ} (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (wm : Fin Nr → ℂ) : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ :=
  Matrix.of (fun r c ↦ star (wm r.1 * H c r))
/-- Unfolding lemma for `reducedWeightMatrixA`. -/
theorem reducedWeightMatrixA_def {Nr Nc : ℕ} (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (wm : Fin Nr → ℂ) :
    reducedWeightMatrixA H wm = Matrix.of (fun r c ↦ star (wm r.1 * H c r)) := by rfl
/-- Entrywise evaluation of `reducedWeightMatrixA`. -/
@[simp] theorem reducedWeightMatrixA_apply {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (wm : Fin Nr → ℂ)
    (r c : Fin Nr × Fin Nc) : reducedWeightMatrixA H wm r c = star (wm r.1 * H c r) := by rfl
/-- $\tilde{\mathbf{A}}_m$ is the row-submatrix of $\mathbf{A}_m$ along $r \mapsto (r_1, r)$. -/
theorem reducedWeightMatrixA_eq_submatrix {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (wm : Fin Nr → ℂ) :
    reducedWeightMatrixA H wm = (fullKroneckerMatrix H wm).submatrix (fun r ↦ (r.1, r)) id := by
  ext r c; simp

/-- Kronecker vectorization $\mathbf{H}\mathbf{Q}\mathbf{w}_m = \mathbf{A}_m^H \mathbf{q}$. -/
theorem apertureVec_eq_fullKronecker_mulVec {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (wm : Fin Nr → ℂ) :
    apertureVec H Q wm = (fullKroneckerMatrix H wm)ᴴ *ᵥ (vecDmaMatrix Q) := by
  have hkron := Matrix.kronecker_mulVec_vec H Q (Matrix.replicateRow Unit wm)
  rw [Matrix.transpose_replicateRow, ← Matrix.replicateCol_mulVec, ← apertureVec_def] at hkron
  rw [fullKroneckerMatrix_def, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_conjTranspose, vecDmaMatrix_eq_vec,
    show (id : Fin Nr × (Fin Nr × Fin Nc) → _) = Equiv.refl _ from rfl,
    Matrix.submatrix_mulVec_equiv]
  ext c
  simpa [Matrix.replicateCol_apply] using (congrFun hkron ((), c)).symm

/-- Structural zero removal: $\mathbf{H}\mathbf{Q}(q)\mathbf{w}_m =
\tilde{\mathbf{A}}_m^H \tilde{\mathbf{q}}$. -/
theorem apertureVec_dmaWeightMatrix_eq_reducedA_mulVec {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (wm : Fin Nr → ℂ) :
    apertureVec H (dmaWeightMatrix q) wm = (reducedWeightMatrixA H wm)ᴴ *ᵥ (activeDmaVec q) := by
  ext c
  rw [apertureVec_def, ← Matrix.mulVec_mulVec,
    show (dmaWeightMatrix q) *ᵥ wm = fun r ↦ q r.1 r.2 * wm r.1 from
      funext (mulVec_dmaWeightMatrix q wm)]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, reducedWeightMatrixA_apply,
    activeDmaVec_apply, star_star]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Per-stream transmit covariance $\mathbf{X}_m = \mathbf{A}_m^H \mathbf{q}\mathbf{q}^H
\mathbf{A}_m$. -/
theorem transmitCovMatrix_eq_fullKronecker {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (wm : Fin Nr → ℂ) : transmitCovMatrix H Q wm =
      (fullKroneckerMatrix H wm)ᴴ * vecOuter (vecDmaMatrix Q) * fullKroneckerMatrix H wm := by
  rw [transmitCovMatrix_def, apertureVec_eq_fullKronecker_mulVec, conjTranspose_mul_vecOuter_mul]

/-- Total downlink transmit power $P_{\mathrm{Tx}} = \sum_{m=1}^M \mathrm{Tr}(\mathbf{A}_m^H
\mathbf{q}\mathbf{q}^H \mathbf{A}_m)$. -/
theorem totalTransmitPower_eq_sum_trace_fullKronecker {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) :
    totalTransmitPower H Q w = ∑ m : Fin M, (Matrix.trace ((fullKroneckerMatrix H (w m))ᴴ *
        vecOuter (vecDmaMatrix Q) * fullKroneckerMatrix H (w m))).re := by
  rw [totalTransmitPower_def]; exact Finset.sum_congr rfl fun m _ ↦ by
    rw [← transmitCovMatrix_eq_fullKronecker, trace_transmitCovMatrix_re]

/-- Reduced Gram matrix $\tilde{\mathbf{B}}_m = \tilde{\mathbf{A}}_m \tilde{\mathbf{A}}_m^H \in
\mathbb{C}^{N \times N}$ in Substage 2. -/
def reducedWeightMatrixB {Nr Nc : ℕ} (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (wm : Fin Nr → ℂ) : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ :=
  reducedWeightMatrixA H wm * (reducedWeightMatrixA H wm)ᴴ
/-- Unfolding lemma for `reducedWeightMatrixB`. -/
theorem reducedWeightMatrixB_def {Nr Nc : ℕ} (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (wm : Fin Nr → ℂ) :
    reducedWeightMatrixB H wm = reducedWeightMatrixA H wm * (reducedWeightMatrixA H wm)ᴴ := by rfl
/-- The reduced Gram matrix $\tilde{\mathbf{B}}_m$ is Hermitian. -/
theorem isHermitian_reducedWeightMatrixB {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (wm : Fin Nr → ℂ) :
    (reducedWeightMatrixB H wm).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _
/-- The reduced Gram matrix $\tilde{\mathbf{B}}_m$ is positive semidefinite. -/
theorem posSemidef_reducedWeightMatrixB {Nr Nc : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (wm : Fin Nr → ℂ) :
    (reducedWeightMatrixB H wm).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _

/-- Zero-removed transmit power trace identity $P_{\mathrm{Tx}} = \sum_{m=1}^M
\mathrm{Tr}(\tilde{\mathbf{B}}_m \tilde{\mathbf{Q}})$. -/
theorem totalTransmitPower_eq_sum_trace_reducedB {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin M → Fin Nr → ℂ) :
    totalTransmitPower H (dmaWeightMatrix q) w = ∑ m : Fin M,
      (Matrix.trace (reducedWeightMatrixB H (w m) * vecOuter (activeDmaVec q))).re := by
  rw [totalTransmitPower_def]; exact Finset.sum_congr rfl fun m _ ↦ by
    rw [← trace_vecOuter_re, apertureVec_dmaWeightMatrix_eq_reducedA_mulVec,
      ← conjTranspose_mul_vecOuter_mul, Matrix.trace_mul_cycle, reducedWeightMatrixB_def]

/-- Full vectorized effective channel $\mathbf{c}_{k,m} = \mathbf{A}_m \boldsymbol{\gamma}_k$. -/
def fullChannelVecC {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (wm : Fin Nr → ℂ) :
    Fin Nr × (Fin Nr × Fin Nc) → ℂ := (fullKroneckerMatrix H wm) *ᵥ γk
/-- Unfolding lemma for `fullChannelVecC`. -/
theorem fullChannelVecC_def {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (wm : Fin Nr → ℂ) :
    fullChannelVecC γk H wm = (fullKroneckerMatrix H wm) *ᵥ γk := by rfl

/-- Reduced effective channel $\tilde{\mathbf{c}}_{k,m} = \tilde{\mathbf{A}}_m
\boldsymbol{\gamma}_k \in \mathbb{C}^N$. -/
def reducedChannelVecC {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (wm : Fin Nr → ℂ) :
    Fin Nr × Fin Nc → ℂ := (reducedWeightMatrixA H wm) *ᵥ γk
/-- Unfolding lemma for `reducedChannelVecC`. -/
theorem reducedChannelVecC_def {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (wm : Fin Nr → ℂ) :
    reducedChannelVecC γk H wm = (reducedWeightMatrixA H wm) *ᵥ γk := by rfl

/-- Reduced channel outer product $\tilde{\mathbf{C}}_{k,m} =
\tilde{\mathbf{c}}_{k,m}\tilde{\mathbf{c}}_{k,m}^H$. -/
def reducedChannelMatrixC {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (wm : Fin Nr → ℂ) :
    Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ := vecOuter (reducedChannelVecC γk H wm)
/-- Unfolding lemma for `reducedChannelMatrixC`. -/
theorem reducedChannelMatrixC_def {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (wm : Fin Nr → ℂ) :
    reducedChannelMatrixC γk H wm = vecOuter (reducedChannelVecC γk H wm) := by rfl
/-- The reduced channel matrix $\tilde{\mathbf{C}}_{k,m}$ is Hermitian. -/
theorem isHermitian_reducedChannelMatrixC {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (wm : Fin Nr → ℂ) :
    (reducedChannelMatrixC γk H wm).IsHermitian := isHermitian_vecOuter _
/-- The reduced channel matrix $\tilde{\mathbf{C}}_{k,m}$ is positive semidefinite. -/
theorem posSemidef_reducedChannelMatrixC {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (wm : Fin Nr → ℂ) :
    (reducedChannelMatrixC γk H wm).PosSemidef := posSemidef_vecOuter _

/-- Noiseless received signal reformulation $y_{k,m} =
\boldsymbol{\gamma}_k^H\mathbf{H}\mathbf{Q}\mathbf{w}_m = \mathbf{c}_{k,m}^H\mathbf{q}$. -/
theorem channelInner_apertureVec_eq_fullChannelVecC {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (wm : Fin Nr → ℂ) : channelInner γk (apertureVec H Q wm) =
      channelInner (fullChannelVecC γk H wm) (vecDmaMatrix Q) := by
  rw [apertureVec_eq_fullKronecker_mulVec, fullChannelVecC_def, channelInner_mulVec_left]

/-- Structural zero removal in the received signal:
$\boldsymbol{\gamma}_k^H\mathbf{H}\mathbf{Q}(q)\mathbf{w}_m =
\tilde{\mathbf{c}}_{k,m}^H\tilde{\mathbf{q}}$. -/
theorem channelInner_dmaWeight_eq_reducedChannelVecC {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (wm : Fin Nr → ℂ) : channelInner γk (apertureVec H (dmaWeightMatrix q) wm) =
      channelInner (reducedChannelVecC γk H wm) (activeDmaVec q) := by
  rw [apertureVec_dmaWeightMatrix_eq_reducedA_mulVec, reducedChannelVecC_def,
    channelInner_mulVec_left]

/-- Received power at User $k$ from stream $m$ expressed as
$\mathrm{Tr}(\tilde{\mathbf{C}}_{k,m}\tilde{\mathbf{Q}})$. -/
theorem receivedBeamPower_eq_trace_reducedC {Nr Nc : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (wm : Fin Nr → ℂ) : receivedBeamPower γk H (dmaWeightMatrix q) wm =
      (Matrix.trace (reducedChannelMatrixC γk H wm * vecOuter (activeDmaVec q))).re := by
  rw [receivedBeamPower_def, channelInner_dmaWeight_eq_reducedChannelVecC,
    reducedChannelMatrixC_def, trace_vecOuter_mul_vecOuter_re]

/-- Objective functional $\sum_{m=1}^M \mathrm{Tr}(\tilde{\mathbf{B}}_m \tilde{\mathbf{Q}})$ of
the Substage 2 SDP relaxation. -/
def substage2SdpObjective {Nr Nc M : ℕ} (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (w : Fin M → Fin Nr → ℂ) (QTilde : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) : ℝ :=
  ∑ m : Fin M, (Matrix.trace (reducedWeightMatrixB H (w m) * QTilde)).re
/-- Unfolding lemma for `substage2SdpObjective`. -/
theorem substage2SdpObjective_def {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (QTilde : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) : substage2SdpObjective H w QTilde =
      ∑ m : Fin M, (Matrix.trace (reducedWeightMatrixB H (w m) * QTilde)).re := by rfl

/-- Linearized SINR margin $\mathrm{Tr}(\tilde{\mathbf{C}}_{k,k}\tilde{\mathbf{Q}}) -
\delta_k\sum_{m \ne k}\mathrm{Tr}(\tilde{\mathbf{C}}_{k,m}\tilde{\mathbf{Q}}) -
\delta_k\sigma_k^2$ in Substage 2. -/
def substage2SinrMargin {Nr Nc M : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (QTilde : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (σk δk : ℝ) (k : Fin M) : ℝ :=
  (Matrix.trace (reducedChannelMatrixC γk H (w k) * QTilde)).re -
    δk * (∑ m ∈ Finset.univ.erase k,
      (Matrix.trace (reducedChannelMatrixC γk H (w m) * QTilde)).re) - δk * σk ^ 2
/-- Unfolding lemma for `substage2SinrMargin`. -/
theorem substage2SinrMargin_def {Nr Nc M : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (QTilde : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (σk δk : ℝ) (k : Fin M) :
    substage2SinrMargin γk H w QTilde σk δk k =
      (Matrix.trace (reducedChannelMatrixC γk H (w k) * QTilde)).re -
        δk * (∑ m ∈ Finset.univ.erase k,
          (Matrix.trace (reducedChannelMatrixC γk H (w m) * QTilde)).re) - δk * σk ^ 2 := by rfl

/-- Feasibility predicate for the Substage 2 SDP relaxation. -/
def IsSubstage2SdpFeasible {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (QTilde : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (σ δ : Fin M → ℝ) : Prop :=
  (∀ k : Fin M, 0 ≤ substage2SinrMargin (γ k) H w QTilde (σ k) (δ k) k) ∧ QTilde.PosSemidef
/-- Unfolding equivalence for `IsSubstage2SdpFeasible`. -/
@[simp] theorem isSubstage2SdpFeasible_iff {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (QTilde : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (σ δ : Fin M → ℝ) :
    IsSubstage2SdpFeasible γ H w QTilde σ δ ↔
      (∀ k : Fin M, 0 ≤ substage2SinrMargin (γ k) H w QTilde (σ k) (δ k) k) ∧
        QTilde.PosSemidef := by rfl

/-- On $\tilde{\mathbf{Q}} = \tilde{\mathbf{q}}\tilde{\mathbf{q}}^H$, `substage2SdpObjective`
equals `totalTransmitPower H (dmaWeightMatrix q) w`. -/
theorem substage2SdpObjective_vecOuter {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin M → Fin Nr → ℂ) :
    substage2SdpObjective H w (vecOuter (activeDmaVec q)) =
      totalTransmitPower H (dmaWeightMatrix q) w :=
  (totalTransmitPower_eq_sum_trace_reducedB H q w).symm

/-- On $\tilde{\mathbf{Q}} = \tilde{\mathbf{q}}\tilde{\mathbf{q}}^H$, `substage2SinrMargin`
reduces to $P_{\mathrm{Rx},k,k} - \delta_k \sum_{m \ne k} P_{\mathrm{Rx},k,m} - \delta_k\sigma_k^2$.
-/
theorem substage2SinrMargin_vecOuter {Nr Nc M : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin M → Fin Nr → ℂ) (σk δk : ℝ) (k : Fin M) :
    substage2SinrMargin γk H w (vecOuter (activeDmaVec q)) σk δk k =
      receivedBeamPower γk H (dmaWeightMatrix q) (w k) -
        δk * interferencePower γk H (dmaWeightMatrix q) w k - δk * σk ^ 2 := by
  rw [substage2SinrMargin_def, interferencePower_def]
  simp_rw [← receivedBeamPower_eq_trace_reducedC]

/-- For nonzero noise $\sigma_k \ne 0$, nonnegativity of `substage2SinrMargin` on rank-one
matrices is equivalent to $\mathrm{SINR}_k \ge \delta_k$. -/
theorem substage2SinrMargin_vecOuter_nonneg_iff {Nr Nc M : ℕ} (γk : Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin M → Fin Nr → ℂ) {σk : ℝ} (hσ : σk ≠ 0) (δk : ℝ) (k : Fin M) :
    0 ≤ substage2SinrMargin γk H w (vecOuter (activeDmaVec q)) σk δk k ↔
      δk ≤ userSinr γk H (dmaWeightMatrix q) w σk k := by
  have hdenom : 0 < interferencePower γk H (dmaWeightMatrix q) w k + σk ^ 2 :=
    add_pos_of_nonneg_of_pos (interferencePower_nonneg γk H (dmaWeightMatrix q) w k)
      (sq_pos_of_ne_zero hσ)
  rw [substage2SinrMargin_vecOuter, userSinr_def, le_div_iff₀ hdenom]
  constructor <;> intro h <;> linarith

/-- Equivalence between `SatisfiesSinrConstraint` and nonnegativity of all Substage 2 SINR margins
on $\tilde{\mathbf{Q}} = \tilde{\mathbf{q}}\tilde{\mathbf{q}}^H$ when $\sigma_k \ne 0$. -/
theorem satisfiesSinrConstraint_iff_substage2SinrMargin {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (q : Fin Nr → Fin Nc → ℂ) (w : Fin M → Fin Nr → ℂ) {σ : Fin M → ℝ} (hσ : ∀ k, σ k ≠ 0)
    (δ : Fin M → ℝ) :
    SatisfiesSinrConstraint γ H (dmaWeightMatrix q) w σ δ ↔ ∀ k : Fin M,
      0 ≤ substage2SinrMargin (γ k) H w (vecOuter (activeDmaVec q)) (σ k) (δ k) k := by
  rw [satisfiesSinrConstraint_iff]
  exact forall_congr' fun k ↦
    (substage2SinrMargin_vecOuter_nonneg_iff (γ k) H q w (hσ k) (δ k) k).symm

/-- A rank-one matrix `vecOuter (activeDmaVec q)` is Substage 2 SDP feasible iff `q` satisfies all
user SINR constraints for fixed `w`. -/
theorem isSubstage2SdpFeasible_vecOuter_iff {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    (w : Fin M → Fin Nr → ℂ) {σ : Fin M → ℝ} (hσ : ∀ k, σ k ≠ 0) (δ : Fin M → ℝ) :
    IsSubstage2SdpFeasible γ H w (vecOuter (activeDmaVec q)) σ δ ↔
      SatisfiesSinrConstraint γ H (dmaWeightMatrix q) w σ δ := by
  rw [isSubstage2SdpFeasible_iff, ← satisfiesSinrConstraint_iff_substage2SinrMargin γ H q w hσ δ]
  exact and_iff_left (posSemidef_vecOuter (activeDmaVec q))

/-- Global optimality of rank-one solutions to the Substage 2 SDP relaxation. -/
theorem substage2_rankOne_global_optimal {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (QTilde : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (q : Fin Nr → Fin Nc → ℂ)
    {σ : Fin M → ℝ} (hσ : ∀ k, σ k ≠ 0) (δ : Fin M → ℝ)
    (hFeas : IsSubstage2SdpFeasible γ H w QTilde σ δ)
    (hOpt : ∀ QTilde' : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ,
      IsSubstage2SdpFeasible γ H w QTilde' σ δ →
        substage2SdpObjective H w QTilde ≤ substage2SdpObjective H w QTilde')
    (hRankOne : QTilde = vecOuter (activeDmaVec q)) :
    SatisfiesSinrConstraint γ H (dmaWeightMatrix q) w σ δ ∧
      ∀ q' : Fin Nr → Fin Nc → ℂ, SatisfiesSinrConstraint γ H (dmaWeightMatrix q') w σ δ →
        totalTransmitPower H (dmaWeightMatrix q) w ≤
          totalTransmitPower H (dmaWeightMatrix q') w := by
  subst hRankOne
  refine ⟨(isSubstage2SdpFeasible_vecOuter_iff γ H q w hσ δ).mp hFeas, fun q' hq' ↦ ?_⟩
  have hle := hOpt (vecOuter (activeDmaVec q'))
    ((isSubstage2SdpFeasible_vecOuter_iff γ H q' w hσ δ).mpr hq')
  rwa [substage2SdpObjective_vecOuter, substage2SdpObjective_vecOuter] at hle

/-- Canonical `Optimization.SeparableHermitianSDP` formulation of the Substage 2 DMA weight
relaxation. -/
noncomputable def substage2Sdp {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (σ δ : Fin M → ℝ) :
    Optimization.SeparableHermitianSDP Unit (Fin M) (fun _ ↦ Fin Nr × Fin Nc) where
  cost _ := ∑ m : Fin M, reducedWeightMatrixB H (w m)
  constraint k _ := reducedChannelMatrixC (γ k) H (w k) -
    δ k • ∑ m ∈ Finset.univ.erase k, reducedChannelMatrixC (γ k) H (w m)
  rhs k := δ k * σ k ^ 2
/-- Cost matrix accessor for `substage2Sdp`. -/
theorem substage2Sdp_cost {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (σ δ : Fin M → ℝ) (u : Unit) :
    (substage2Sdp γ H w σ δ).cost u = ∑ m : Fin M, reducedWeightMatrixB H (w m) := by rfl
/-- Constraint matrix accessor for `substage2Sdp`. -/
theorem substage2Sdp_constraint {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (σ δ : Fin M → ℝ) (k : Fin M) (u : Unit) : (substage2Sdp γ H w σ δ).constraint k u =
      reducedChannelMatrixC (γ k) H (w k) -
        δ k • ∑ m ∈ Finset.univ.erase k, reducedChannelMatrixC (γ k) H (w m) := by rfl
/-- Right-hand side accessor for `substage2Sdp`. -/
theorem substage2Sdp_rhs {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (σ δ : Fin M → ℝ) (k : Fin M) : (substage2Sdp γ H w σ δ).rhs k = δ k * σ k ^ 2 := by rfl

/-- The cost matrix $\sum_{m=1}^M \tilde{\mathbf{B}}_m$ of `substage2Sdp` is PSD. -/
theorem substage2Sdp_cost_posSemidef {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (σ δ : Fin M → ℝ) (u : Unit) : ((substage2Sdp γ H w σ δ).cost u).PosSemidef := by
  rw [substage2Sdp_cost]
  exact Matrix.posSemidef_sum Finset.univ fun m _ ↦ posSemidef_reducedWeightMatrixB H (w m)

/-- Every cost and constraint matrix in `substage2Sdp` is Hermitian. -/
theorem substage2Sdp_isHermitian {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (σ δ : Fin M → ℝ) : (substage2Sdp γ H w σ δ).IsHermitian := by
  refine ⟨fun u ↦ (substage2Sdp_cost_posSemidef γ H w σ δ u).isHermitian, fun k u ↦ ?_⟩
  rw [substage2Sdp_constraint]
  exact (isHermitian_reducedChannelMatrixC (γ k) H (w k)).sub <|
    isHermitian_real_smul (δ k) (Matrix.posSemidef_sum (Finset.univ.erase k) fun m _ ↦
      posSemidef_reducedChannelMatrixC (γ k) H (w m)).isHermitian

/-- The primal objective of `substage2Sdp` coincides with `substage2SdpObjective`. -/
theorem substage2Sdp_primalObjective_eq {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (σ δ : Fin M → ℝ) (QTilde : Unit → Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) :
    (substage2Sdp γ H w σ δ).primalObjective QTilde = substage2SdpObjective H w (QTilde ()) := by
  rw [Optimization.SeparableHermitianSDP.primalObjective_def, Fintype.sum_unique,
    show (default : Unit) = () from rfl, substage2Sdp_cost, Matrix.hermTraceInner_sum_left,
    substage2SdpObjective_def]
  simp only [hermTraceInner_eq_trace_re]

/-- Primal feasibility of `QTilde` for `substage2Sdp` is equivalent to `IsSubstage2SdpFeasible`. -/
theorem substage2Sdp_isPrimalFeasible_iff {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (σ δ : Fin M → ℝ) (QTilde : Unit → Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) :
    (substage2Sdp γ H w σ δ).IsPrimalFeasible QTilde ↔
      IsSubstage2SdpFeasible γ H w (QTilde ()) σ δ := by
  rw [Optimization.SeparableHermitianSDP.isPrimalFeasible_iff, isSubstage2SdpFeasible_iff, and_comm]
  refine and_congr (forall_congr' fun k ↦ ?_) ⟨fun h ↦ h (), fun h _ ↦ h⟩
  rw [Fintype.sum_unique, show (default : Unit) = () from rfl, substage2Sdp_constraint,
    substage2Sdp_rhs, Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_smul_left,
    Matrix.hermTraceInner_sum_left, substage2SinrMargin_def]
  simp only [hermTraceInner_eq_trace_re]
  constructor <;> intro h <;> linarith

/-- Unconditional kernel inclusion for `substage2Sdp`. -/
theorem substage2Sdp_ker_le {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (σ δ : Fin M → ℝ) (k : Fin M) (u : Unit) :
    LinearMap.ker ((substage2Sdp γ H w σ δ).cost u).mulVecLin ≤
      LinearMap.ker ((substage2Sdp γ H w σ δ).constraint k u).mulVecLin := by
  intro v hv
  simp only [substage2Sdp_cost, substage2Sdp_constraint, LinearMap.mem_ker,
    Matrix.mulVecLin_apply] at hv ⊢
  have hquad : (star v ⬝ᵥ ((∑ m : Fin M, reducedWeightMatrixB H (w m)) *ᵥ v)).re = 0 := by
    rw [hv, dotProduct_zero, Complex.zero_re]
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at hquad
  have hsum_norm : ∑ m : Fin M, vecNormSq ((reducedWeightMatrixA H (w m))ᴴ *ᵥ v) = 0 := by
    rw [← hquad]; exact Finset.sum_congr rfl fun m _ ↦ by
      rw [reducedWeightMatrixB_def, dotProduct_mul_conjTranspose_self_mulVec,
        ← channelInner_eq_dotProduct, ← vecNormSq_eq_channelInner_self]
  have hzero_m (m : Fin M) : (reducedWeightMatrixA H (w m))ᴴ *ᵥ v = 0 :=
    eq_zero_of_vecNormSq_eq_zero <| le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ vecNormSq_nonneg ((reducedWeightMatrixA H (w j))ᴴ *ᵥ v))
        (Finset.mem_univ m)).trans_eq hsum_norm) (vecNormSq_nonneg _)
  have hC_zero (m : Fin M) : reducedChannelMatrixC (γ k) H (w m) *ᵥ v = 0 := by
    have hinner : star (reducedChannelVecC (γ k) H (w m)) ⬝ᵥ v = 0 := by
      rw [← channelInner_eq_dotProduct, reducedChannelVecC_def, channelInner_mulVec_left,
        hzero_m m, channelInner_def]; simp
    rw [reducedChannelMatrixC_def, vecOuter_def, Matrix.vecMulVec_mulVec, hinner,
      MulOpposite.op_zero, zero_smul]
  rw [Matrix.sub_mulVec, real_smul_mulVec, Matrix.sum_mulVec, hC_zero k,
    Finset.sum_eq_zero fun m _ ↦ hC_zero m, smul_zero, sub_zero]

/-- **Substage 2 SDP Optimal Attainment**: whenever `IsSubstage2SdpFeasible γ H w QTilde₀ σ δ`
holds, the Substage 2 SDP attains a global optimal PSD matrix `QTilde`. -/
theorem exists_substage2_sdp_optimal {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (w : Fin M → Fin Nr → ℂ)
    (QTilde₀ : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (σ δ : Fin M → ℝ)
    (hFeas : IsSubstage2SdpFeasible γ H w QTilde₀ σ δ) :
    ∃ QTilde : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ,
      IsSubstage2SdpFeasible γ H w QTilde σ δ ∧
        ∀ QTilde' : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ,
          IsSubstage2SdpFeasible γ H w QTilde' σ δ →
            substage2SdpObjective H w QTilde ≤ substage2SdpObjective H w QTilde' := by
  obtain ⟨Wstar, hWstar⟩ :=
    (substage2Sdp γ H w σ δ).exists_isPrimalOptimal_of_feasible_of_posSemidef_ker
      (substage2Sdp_isHermitian γ H w σ δ) (substage2Sdp_cost_posSemidef γ H w σ δ)
      (substage2Sdp_ker_le γ H w σ δ)
      ((substage2Sdp_isPrimalFeasible_iff γ H w σ δ (fun _ ↦ QTilde₀)).mpr hFeas)
  refine ⟨Wstar (), (substage2Sdp_isPrimalFeasible_iff γ H w σ δ Wstar).mp hWstar.1,
    fun QTilde' hQTilde' ↦ ?_⟩
  simpa only [substage2Sdp_primalObjective_eq] using
    hWstar.2 (fun _ ↦ QTilde') ((substage2Sdp_isPrimalFeasible_iff γ H w σ δ _).mpr hQTilde')

/-- **Substage 2 Exact Rank-1 Optimality for $M \le 3$ Users**: whenever $M \le 3$, `σ k ≠ 0`,
and `IsSubstage2SdpFeasible γ H w QTilde₀ σ δ` holds, Huang–Palomar rank reduction and EVD rank-1
extraction yield exact global optimal unrestricted DMA weights `q : Fin Nr → Fin Nc → ℂ`. -/
theorem exists_substage2_rankOne_optimal_of_card_le_three {Nr Nc M : ℕ}
    (γ : Fin M → Fin Nr × Fin Nc → ℂ) (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (w : Fin M → Fin Nr → ℂ) (QTilde₀ : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ)
    (σ δ : Fin M → ℝ) (hM : M ≤ 3) (hσ : ∀ k, σ k ≠ 0)
    (hFeas : IsSubstage2SdpFeasible γ H w QTilde₀ σ δ) :
    ∃ q : Fin Nr → Fin Nc → ℂ, SatisfiesSinrConstraint γ H (dmaWeightMatrix q) w σ δ ∧
      (∀ QTilde' : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ,
        IsSubstage2SdpFeasible γ H w QTilde' σ δ →
          substage2SdpObjective H w (vecOuter (activeDmaVec q)) ≤
            substage2SdpObjective H w QTilde') ∧
      (∀ q' : Fin Nr → Fin Nc → ℂ, SatisfiesSinrConstraint γ H (dmaWeightMatrix q') w σ δ →
        totalTransmitPower H (dmaWeightMatrix q) w ≤
          totalTransmitPower H (dmaWeightMatrix q') w) := by
  obtain ⟨Wopt, hWopt⟩ :=
    (substage2Sdp γ H w σ δ).exists_isPrimalOptimal_of_feasible_of_posSemidef_ker
      (substage2Sdp_isHermitian γ H w σ δ) (substage2Sdp_cost_posSemidef γ H w σ δ)
      (substage2Sdp_ker_le γ H w σ δ)
      ((substage2Sdp_isPrimalFeasible_iff γ H w σ δ (fun _ ↦ QTilde₀)).mpr hFeas)
  obtain ⟨Wstar, hWstar_opt, _, hWstar_rank⟩ :=
    (substage2Sdp γ H w σ δ).exists_isPrimalOptimal_rank_le_one_of_card_le_three
      hWopt (by simpa using hM)
  obtain ⟨qTilde, hqTilde⟩ :=
    exists_vecOuter_eq_of_posSemidef_of_rank_le_one (hWstar_opt.1.1 ()) (hWstar_rank ())
  let q : Fin Nr → Fin Nc → ℂ := unflattenDmaVec qTilde
  have hQ_eq : Wstar () = vecOuter (activeDmaVec q) := by simpa [q] using hqTilde
  have hFeas_q : IsSubstage2SdpFeasible γ H w (vecOuter (activeDmaVec q)) σ δ := by
    rw [← hQ_eq]; exact (substage2Sdp_isPrimalFeasible_iff γ H w σ δ Wstar).mp hWstar_opt.1
  have hOpt_q : ∀ QTilde' : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ,
      IsSubstage2SdpFeasible γ H w QTilde' σ δ →
        substage2SdpObjective H w (vecOuter (activeDmaVec q)) ≤
          substage2SdpObjective H w QTilde' := fun QTilde' hQTilde' ↦ by
    simpa only [substage2Sdp_primalObjective_eq, hQ_eq] using
      hWstar_opt.2 (fun _ ↦ QTilde') ((substage2Sdp_isPrimalFeasible_iff γ H w σ δ _).mpr hQTilde')
  obtain ⟨hSinr, hMinP⟩ := substage2_rankOne_global_optimal γ H w (vecOuter (activeDmaVec q)) q hσ δ
    hFeas_q hOpt_q rfl
  exact ⟨q, hSinr, hOpt_q, hMinP⟩

/-! ### Non-Vacuity Witness for Substage 1 and Substage 2 Rank-1 Optimality -/

private lemma apertureVec_ne_zero_of_sinr {Nr Nc M : ℕ} (γ : Fin M → Fin Nr × Fin Nc → ℂ)
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) {σ δ : Fin M → ℝ} (hδ : ∀ k, 0 < δ k)
    (hSinr : SatisfiesSinrConstraint γ H Q w σ δ) (k : Fin M) : apertureVec H Q (w k) ≠ 0 := by
  intro hx0; have hm := (satisfiesSinrConstraint_iff γ H Q w σ δ).mp hSinr k
  have hzero : receivedBeamPower (γ k) H Q (w k) = 0 := by
    rw [receivedBeamPower_def, hx0, channelInner_def]; simp
  rw [userSinr_def, hzero, zero_div] at hm; linarith [hδ k]

private lemma totalTransmitPower_pos_of_apertureVec_ne_zero {Nr Nc M : ℕ}
    (H : Matrix (Fin Nr × Fin Nc) (Fin Nr × Fin Nc) ℂ) (Q : Matrix (Fin Nr × Fin Nc) (Fin Nr) ℂ)
    (w : Fin M → Fin Nr → ℂ) {k : Fin M} (hk : apertureVec H Q (w k) ≠ 0) :
    0 < totalTransmitPower H Q w := by
  have hx_pos : 0 < vecNormSq (apertureVec H Q (w k)) := lt_of_le_of_ne (vecNormSq_nonneg _)
    fun h0 ↦ hk (eq_zero_of_vecNormSq_eq_zero h0.symm)
  have hle_tot : vecNormSq (apertureVec H Q (w k)) ≤ totalTransmitPower H Q w := by
    rw [totalTransmitPower_def]
    exact Finset.single_le_sum
      (fun (m : Fin M) _ ↦ vecNormSq_nonneg (apertureVec H Q (w m))) (Finset.mem_univ k)
  linarith

/-- Joint intended-domain non-vacuity witness on a concrete $2 \times 2$, $2$-user feasible near-
field DMA system (`exists_feasible_dma_system_fin_two`): both `exists_substage1_rankOne_optimal`
and `exists_substage2_rankOne_optimal_of_card_le_three` yield feasible, non-zero, exact rank-1,
strictly positive-power globally optimal beamformers. -/
theorem exists_substage1_substage2_witness_fin_two :
    ∃ (γ : Fin 2 → Fin 2 × Fin 2 → ℂ) (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (q qStar : Fin 2 → Fin 2 → ℂ) (w wStar : Fin 2 → Fin 2 → ℂ) (σ δ : Fin 2 → ℝ),
      (∀ k, σ k ≠ 0) ∧ (∀ k, 0 < δ k) ∧ γ 0 ≠ γ 1 ∧ IsFeasibleDmaBeamformer γ H q wStar σ δ ∧
      (∀ m : Fin 2, wStar m ≠ 0 ∧ (vecOuter (wStar m)).rank = 1) ∧
      0 < totalTransmitPower H (dmaWeightMatrix q) wStar ∧
      (∀ W' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
        IsSubstage1SdpFeasible γ H (dmaWeightMatrix q) W' σ δ →
          substage1SdpObjective H (dmaWeightMatrix q) (fun m ↦ vecOuter (wStar m)) ≤
            substage1SdpObjective H (dmaWeightMatrix q) W') ∧
      (∀ w' : Fin 2 → Fin 2 → ℂ, SatisfiesSinrConstraint γ H (dmaWeightMatrix q) w' σ δ →
        totalTransmitPower H (dmaWeightMatrix q) wStar ≤
          totalTransmitPower H (dmaWeightMatrix q) w') ∧
      SatisfiesSinrConstraint γ H (dmaWeightMatrix qStar) w σ δ ∧
      activeDmaVec qStar ≠ 0 ∧ (vecOuter (activeDmaVec qStar)).rank = 1 ∧
      0 < totalTransmitPower H (dmaWeightMatrix qStar) w ∧
      (∀ QTilde' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        IsSubstage2SdpFeasible γ H w QTilde' σ δ →
          substage2SdpObjective H w (vecOuter (activeDmaVec qStar)) ≤
            substage2SdpObjective H w QTilde') ∧
      (∀ q' : Fin 2 → Fin 2 → ℂ, SatisfiesSinrConstraint γ H (dmaWeightMatrix q') w σ δ →
        totalTransmitPower H (dmaWeightMatrix qStar) w ≤
          totalTransmitPower H (dmaWeightMatrix q') w) := by
  obtain ⟨γ, H, q, w, σ, δ, hσ, hδ_pos, hγ_ne, hFeas, _⟩ := exists_feasible_dma_system_fin_two
  obtain ⟨hSinr, hLor⟩ := (isFeasibleDmaBeamformer_iff γ H q w σ δ).mp hFeas
  obtain ⟨wStar, hwStar_sinr, hwStar_sdpOpt, hwStar_minP⟩ :=
    exists_substage1_rankOne_optimal γ H (dmaWeightMatrix q) (fun m ↦ vecOuter (w m))
      σ δ hσ (fun k ↦ (hδ_pos k).le)
      ((isSubstage1SdpFeasible_vecOuter_iff γ H (dmaWeightMatrix q) w hσ δ).mpr hSinr)
  have hx1_ne := apertureVec_ne_zero_of_sinr γ H (dmaWeightMatrix q) wStar hδ_pos hwStar_sinr
  have hwStar_ne : ∀ m : Fin 2, wStar m ≠ 0 := fun m hm0 ↦ hx1_ne m <| by
    rw [hm0, apertureVec_def, Matrix.mulVec_zero]
  obtain ⟨qStar, hqStar_sinr, hqStar_sdpOpt, hqStar_minP⟩ :=
    exists_substage2_rankOne_optimal_of_card_le_three γ H w (vecOuter (activeDmaVec q))
      σ δ (by norm_num) hσ
      ((isSubstage2SdpFeasible_vecOuter_iff γ H q w hσ δ).mpr hSinr)
  have hx2_ne := apertureVec_ne_zero_of_sinr γ H (dmaWeightMatrix qStar) w hδ_pos hqStar_sinr 0
  have hqStar_ne : activeDmaVec qStar ≠ 0 := fun hq0 ↦ hx2_ne <| by
    have hq_zero : qStar = 0 := by ext i l; exact congrFun hq0 (i, l)
    have hQ_zero : dmaWeightMatrix qStar = 0 := by ext p n; simp [hq_zero]
    rw [apertureVec_def, hQ_zero, Matrix.mul_zero, Matrix.zero_mulVec]
  exact ⟨γ, H, q, qStar, w, wStar, σ, δ, hσ, hδ_pos, hγ_ne,
    (isFeasibleDmaBeamformer_iff γ H q wStar σ δ).mpr ⟨hwStar_sinr, hLor⟩,
    fun m ↦ ⟨hwStar_ne m, rank_vecOuter_eq_one (hwStar_ne m)⟩,
    totalTransmitPower_pos_of_apertureVec_ne_zero H (dmaWeightMatrix q) wStar (hx1_ne 0),
    hwStar_sdpOpt, hwStar_minP, hqStar_sinr, hqStar_ne, rank_vecOuter_eq_one hqStar_ne,
    totalTransmitPower_pos_of_apertureVec_ne_zero H (dmaWeightMatrix qStar) w hx2_ne,
    hqStar_sdpOpt, hqStar_minP⟩

end Papers.arxiv_2505_08356

end
