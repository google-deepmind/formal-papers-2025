module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Chenghong Bian, Haotian Wu, Deniz
   Gündüz, "Realizing Fully-Connected Layers Over the Air via Reconfigurable Intelligent
   Surfaces", arXiv:2505.01170 (v2), https://arxiv.org/abs/2505.01170. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.TorusQuadraticMM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Over-the-Air Multi-RIS MIMO Channel Model and R2C/C2R Isometries

Formalization in Lean under standard Lean axioms of the multi-reconfigurable intelligent surface
(multi-RIS) MIMO channel model, block-matrix factorization, single-RIS and multi-RIS rank bounds,
rank-one line-of-sight (LoS) rank achievability, Rician fading model, and real-to-complex /
complex-to-real (R2C/C2R) Euclidean isometries:

1. **Digital complex fully-connected layer**:
   - `digitalFCLayer`, `digitalFCLayer_def`, `digitalFCLayer_apply`, `digitalFCLayer_zero_bias`.
2. **Multi-RIS MIMO channel model & block concatenation**:
   - `MultiRISSystem`: transmitter-to-RIS channels $\bar{H}_i \in \mathbb{C}^{m_i \times N}$ and
     RIS-to-receiver channels $\hat{H}_i \in \mathbb{C}^{N \times m_i}$.
   - `equalPartitionElements`, `sum_equalPartitionElements`.
   - `IsUnitModulusRIS`, `isUnitModulusRIS_def`, `isUnitModulusRIS_iff`, `isUnitModulusRIS_one`,
     `flatPhase`, `unflattenPhase`, `flatPhase_mem_unitTorus_iff`.
   - `MultiRISSystem.aggTxChannel`, `MultiRISSystem.aggRxChannel`, `risDiagMatrix`,
     `risDiagMatrix_eq_diagonal_flatPhase`, `MultiRISSystem.effectiveChannel`,
     `effectiveChannel_eq_agg_mul`.
3. **Single-RIS & Multi-RIS rank bounds and LoS rank achievability**:
   - `singleRIS_rank_le`, `singleRIS_precoded_rank_le`, `singleRIS_los_rank_le_one`,
     `singleRIS_los_rank_eq_one_iff`, `exists_unitModulus_singleRIS_rank_eq_one`.
   - `effectiveChannel_rank_le_min_agg`, `effectiveChannel_rank_le_sum_min`.
   - `IsRankOneLoSChannel`, `aggRxChannel_rank_eq_of_los`, `aggTxChannel_rank_eq_of_los`,
     `effectiveChannel_rank_le_of_los`, `exists_unitModulus_effectiveChannel_rank_eq_of_los`.
4. **Rician fading channel & R2C/C2R Euclidean isometry**:
   - `ricianChannel`, `ricianChannel_def`, `ricianChannel_zero`, `ricianChannel_power_weights`,
     `tendsto_ricianChannel_atTop`.
   - `r2cLinearEquiv`, `r2cEuclideanIsometry`, `norm_r2cEuclideanIsometry`.

## Source correspondence

- `AirFC_Conference.tex` (`arXiv:2505.01170v2`):
  - Section II.A, Eq. (1): `digitalFCLayer`.
  - Section II.A–B, Eq. (3): `MultiRISSystem`, `MultiRISSystem.aggTxChannel`,
    `MultiRISSystem.aggRxChannel`, `risDiagMatrix`, `MultiRISSystem.effectiveChannel`,
    `effectiveChannel_eq_agg_mul`.
  - Section II.B, Eq. (2) and repaired Eq. (4)–(6): `singleRIS_rank_le`,
    `singleRIS_precoded_rank_le`, `singleRIS_los_rank_le_one`, `singleRIS_los_rank_eq_one_iff`,
    `exists_unitModulus_singleRIS_rank_eq_one`, `effectiveChannel_rank_le_min_agg`,
    `effectiveChannel_rank_le_sum_min`, `IsRankOneLoSChannel`, `aggRxChannel_rank_eq_of_los`,
    `aggTxChannel_rank_eq_of_los`, `effectiveChannel_rank_le_of_los`,
    `exists_unitModulus_effectiveChannel_rank_eq_of_los`.
  - Section IV, Eq. (27) and Fig. 3: `ricianChannel`, `ricianChannel_power_weights`,
    `tendsto_ricianChannel_atTop`, `r2cLinearEquiv`, `r2cEuclideanIsometry`,
    `norm_r2cEuclideanIsometry`.
-/

@[expose] public section

open Filter Matrix PaperLib
open scoped Matrix Topology

namespace Papers.arxiv_2505_01170

section DigitalFCLayer

/-! ### 1. Digital complex fully-connected layer -/

/-- Digital complex fully-connected layer mapping $x \in \mathbb{C}^N$ to $W x + b$ for weight
matrix $W \in \mathbb{C}^{N \times N}$ and bias $b \in \mathbb{C}^N$. -/
def digitalFCLayer {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (b x : Fin N → ℂ) : Fin N → ℂ :=
  W *ᵥ x + b

/-- Definitional equation for `digitalFCLayer`. -/
theorem digitalFCLayer_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (b x : Fin N → ℂ) :
    digitalFCLayer W b x = W *ᵥ x + b :=
  rfl

/-- Entrywise evaluation of `digitalFCLayer`. -/
@[simp, grind =]
theorem digitalFCLayer_apply {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (b x : Fin N → ℂ)
    (i : Fin N) :
    digitalFCLayer W b x i = (W *ᵥ x) i + b i :=
  rfl

/-- With zero bias, `digitalFCLayer` reduces to matrix-vector multiplication $W x$. -/
@[simp, grind =]
theorem digitalFCLayer_zero_bias {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    digitalFCLayer W 0 x = W *ᵥ x := by
  rw [digitalFCLayer_def, add_zero]

end DigitalFCLayer

section MultiRISModel

/-! ### 2. Multi-RIS MIMO channel model and block concatenation -/

/-- Multi-RIS MIMO channel system with $N$ transmit/receive antennas and $L$ reconfigurable
intelligent surfaces, where surface $i$ has $m_i$ reflecting elements, transmitter-to-RIS channel
$\bar{H}_i \in \mathbb{C}^{m_i \times N}$, and RIS-to-receiver channel
$\hat{H}_i \in \mathbb{C}^{N \times m_i}$. -/
@[ext]
structure MultiRISSystem (N L : ℕ) (m : Fin L → ℕ) where
  /-- Transmitter-to-RIS $i$ complex baseband channel matrix $\bar{H}_i$. -/
  Hbar : ∀ i : Fin L, Matrix (Fin (m i)) (Fin N) ℂ
  /-- RIS $i$-to-receiver complex baseband channel matrix $\hat{H}_i$. -/
  Hhat : ∀ i : Fin L, Matrix (Fin N) (Fin (m i)) ℂ

/-- Equal-element RIS partition assigning $M_{\mathrm{sub}}$ reflecting elements to each of
the $L$ surfaces. -/
def equalPartitionElements (L Msub : ℕ) : Fin L → ℕ :=
  fun _ => Msub

/-- Definitional equation for `equalPartitionElements`. -/
theorem equalPartitionElements_def (L Msub : ℕ) :
    equalPartitionElements L Msub = fun _ => Msub :=
  rfl

/-- Entrywise evaluation of `equalPartitionElements`. -/
@[simp, grind =]
theorem equalPartitionElements_apply (L Msub : ℕ) (i : Fin L) :
    equalPartitionElements L Msub i = Msub :=
  rfl

/-- Total number of reflecting elements across $L$ surfaces of equal size $M_{\mathrm{sub}}$. -/
@[grind =]
theorem sum_equalPartitionElements (L Msub : ℕ) :
    (∑ i : Fin L, equalPartitionElements L Msub i) = L * Msub := by
  simp

/-- Unit-modulus constraint on a multi-RIS phase-shift configuration:
$\|\theta_{i,k}\| = 1$ for every surface $i$ and element $k$. -/
def IsUnitModulusRIS {L : ℕ} {m : Fin L → ℕ} (θ : ∀ i : Fin L, Fin (m i) → ℂ) : Prop :=
  ∀ i k, ‖θ i k‖ = 1

/-- Definitional equation for `IsUnitModulusRIS`. -/
theorem isUnitModulusRIS_def {L : ℕ} {m : Fin L → ℕ}
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    IsUnitModulusRIS θ = ∀ i k, ‖θ i k‖ = 1 :=
  rfl

/-- Membership characterization for `IsUnitModulusRIS`. -/
@[simp, grind =]
theorem isUnitModulusRIS_iff {L : ℕ} {m : Fin L → ℕ}
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    IsUnitModulusRIS θ ↔ ∀ i k, ‖θ i k‖ = 1 :=
  Iff.rfl

/-- The all-ones RIS phase-shift configuration satisfies `IsUnitModulusRIS`. -/
theorem isUnitModulusRIS_one {L : ℕ} {m : Fin L → ℕ} :
    IsUnitModulusRIS (m := m) (fun _ _ => (1 : ℂ)) :=
  fun _ _ => norm_one

/-- Flattens per-surface RIS phase shifts $\theta_{i,k}$ into a single vector indexed by
$(i, k) \in \Sigma i, \mathrm{Fin}\,m_i$. -/
def flatPhase {L : ℕ} {m : Fin L → ℕ} (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    ((i : Fin L) × Fin (m i)) → ℂ :=
  fun p => θ p.1 p.2

/-- Definitional equation for `flatPhase`. -/
theorem flatPhase_def {L : ℕ} {m : Fin L → ℕ} (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    flatPhase θ = fun p => θ p.1 p.2 :=
  rfl

/-- Entrywise evaluation of `flatPhase`. -/
@[simp, grind =]
theorem flatPhase_apply {L : ℕ} {m : Fin L → ℕ} (θ : ∀ i : Fin L, Fin (m i) → ℂ)
    (p : (i : Fin L) × Fin (m i)) :
    flatPhase θ p = θ p.1 p.2 :=
  rfl

/-- Unflattens a vector on $\Sigma i, \mathrm{Fin}\,m_i$ back into per-surface RIS phase shifts. -/
def unflattenPhase {L : ℕ} {m : Fin L → ℕ} (v : ((i : Fin L) × Fin (m i)) → ℂ) :
    ∀ i : Fin L, Fin (m i) → ℂ :=
  fun i k => v ⟨i, k⟩

/-- Definitional equation for `unflattenPhase`. -/
theorem unflattenPhase_def {L : ℕ} {m : Fin L → ℕ}
    (v : ((i : Fin L) × Fin (m i)) → ℂ) :
    unflattenPhase v = fun i k => v ⟨i, k⟩ :=
  rfl

/-- Entrywise evaluation of `unflattenPhase`. -/
@[simp, grind =]
theorem unflattenPhase_apply {L : ℕ} {m : Fin L → ℕ}
    (v : ((i : Fin L) × Fin (m i)) → ℂ) (i : Fin L) (k : Fin (m i)) :
    unflattenPhase v i k = v ⟨i, k⟩ :=
  rfl

/-- Unflattening `flatPhase θ` recovers `θ`. -/
@[simp, grind =]
theorem unflattenPhase_flatPhase {L : ℕ} {m : Fin L → ℕ}
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    unflattenPhase (flatPhase θ) = θ :=
  rfl

/-- Flattening `unflattenPhase v` recovers `v`. -/
@[simp, grind =]
theorem flatPhase_unflattenPhase {L : ℕ} {m : Fin L → ℕ}
    (v : ((i : Fin L) × Fin (m i)) → ℂ) :
    flatPhase (unflattenPhase v) = v :=
  rfl

/-- The flattened phase-shift vector `flatPhase θ` lies on `Optimization.unitTorus` if and only
if `θ` satisfies `IsUnitModulusRIS`. -/
theorem flatPhase_mem_unitTorus_iff {L : ℕ} {m : Fin L → ℕ}
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    flatPhase θ ∈ Optimization.unitTorus ((i : Fin L) × Fin (m i)) ↔ IsUnitModulusRIS θ := by
  rw [Optimization.mem_unitTorus_iff, isUnitModulusRIS_iff]
  exact ⟨fun h i k => h ⟨i, k⟩, fun h p => h p.1 p.2⟩

/-- Vertically concatenated transmitter-to-RIS channel matrix
$\bar{H} = [\bar{H}_1^T, \ldots, \bar{H}_L^T]^T \in \mathbb{C}^{(\sum_i m_i) \times N}$. -/
def MultiRISSystem.aggTxChannel {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m) :
    Matrix ((i : Fin L) × Fin (m i)) (Fin N) ℂ :=
  Matrix.of fun p c => sys.Hbar p.1 p.2 c

/-- Entrywise evaluation of `MultiRISSystem.aggTxChannel`. -/
@[simp, grind =]
theorem MultiRISSystem.aggTxChannel_apply {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (p : (i : Fin L) × Fin (m i)) (c : Fin N) :
    sys.aggTxChannel p c = sys.Hbar p.1 p.2 c :=
  rfl

/-- Horizontally concatenated RIS-to-receiver channel matrix
$\hat{H} = [\hat{H}_1, \ldots, \hat{H}_L] \in \mathbb{C}^{N \times (\sum_i m_i)}$. -/
def MultiRISSystem.aggRxChannel {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m) :
    Matrix (Fin N) ((i : Fin L) × Fin (m i)) ℂ :=
  Matrix.of fun r p => sys.Hhat p.1 r p.2

/-- Entrywise evaluation of `MultiRISSystem.aggRxChannel`. -/
@[simp, grind =]
theorem MultiRISSystem.aggRxChannel_apply {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (r : Fin N) (p : (i : Fin L) × Fin (m i)) :
    sys.aggRxChannel r p = sys.Hhat p.1 r p.2 :=
  rfl

/-- Block-diagonal RIS phase-shift matrix $\mathrm{diag}(\Theta_1, \ldots, \Theta_L)$ where
$\Theta_i = \mathrm{diag}(\theta_i)$. -/
def risDiagMatrix {L : ℕ} {m : Fin L → ℕ} (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    Matrix ((i : Fin L) × Fin (m i)) ((i : Fin L) × Fin (m i)) ℂ :=
  Matrix.blockDiagonal' (fun i => Matrix.diagonal (θ i))

/-- Definitional equation for `risDiagMatrix`. -/
theorem risDiagMatrix_def {L : ℕ} {m : Fin L → ℕ} (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    risDiagMatrix θ = Matrix.blockDiagonal' (fun i => Matrix.diagonal (θ i)) :=
  rfl

/-- The block-diagonal RIS phase-shift matrix equals `Matrix.diagonal (flatPhase θ)`. -/
@[simp, grind =]
theorem risDiagMatrix_eq_diagonal_flatPhase {L : ℕ} {m : Fin L → ℕ}
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    risDiagMatrix θ = Matrix.diagonal (flatPhase θ) :=
  Matrix.blockDiagonal'_diagonal θ

/-- Effective over-the-air multi-RIS channel
$H = \sum_{i=1}^L \hat{H}_i \Theta_i \bar{H}_i \in \mathbb{C}^{N \times N}$. -/
def MultiRISSystem.effectiveChannel {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i : Fin L, sys.Hhat i * Matrix.diagonal (θ i) * sys.Hbar i

/-- Definitional equation for `MultiRISSystem.effectiveChannel`. -/
theorem MultiRISSystem.effectiveChannel_def {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    sys.effectiveChannel θ = ∑ i : Fin L, sys.Hhat i * Matrix.diagonal (θ i) * sys.Hbar i :=
  rfl

/-- Block-matrix factorization of the effective multi-RIS channel:
$H = \hat{H}\,\mathrm{diag}(\Theta_1, \ldots, \Theta_L)\,\bar{H}$. -/
theorem effectiveChannel_eq_agg_mul {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    sys.effectiveChannel θ = sys.aggRxChannel * risDiagMatrix θ * sys.aggTxChannel := by
  rw [MultiRISSystem.effectiveChannel_def, risDiagMatrix_eq_diagonal_flatPhase]
  ext r c
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  rfl

end MultiRISModel

section RankBounds

/-! ### 3. Single-RIS and multi-RIS rank bounds and LoS rank achievability -/

private lemma eq_zero_of_rank_eq_zero {m n : Type*} [Fintype n]
    {A : Matrix m n ℂ} (hA : A.rank = 0) : A = 0 := by
  classical
  have hrange : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hA
  ext i j
  have hmem : A.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℂ (m → ℂ)) :=
    hrange ▸ LinearMap.mem_range_self A.mulVecLin (Pi.single j 1)
  have hzero : A *ᵥ Pi.single j (1 : ℂ) = 0 := (Submodule.mem_bot ℂ).mp hmem
  simpa [Matrix.mulVec_single_one] using congrFun hzero i

private lemma rank_add_le {m n : Type*} [Fintype n] (A B : Matrix m n ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private lemma rank_sum_le {ι m n : Type*} [Fintype n] (s : Finset ι) (A : ι → Matrix m n ℂ) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma exists_col_scale_of_rank_eq_one {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ)
    (hA : A.rank = 1) (k₀ : Fin M) (hk₀ : A.col k₀ ≠ 0) :
    ∃ c : Fin M → ℂ, c k₀ = 1 ∧ ∀ j, A.col j = c j • A.col k₀ := by
  let S : Submodule ℂ (Fin N → ℂ) := Submodule.span ℂ (Set.range A.col)
  let L : Submodule ℂ (Fin N → ℂ) := Submodule.span ℂ {A.col k₀}
  have hS : Module.finrank ℂ S = 1 := by
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact hA
  have hL : Module.finrank ℂ L = 1 := finrank_span_singleton hk₀
  have hLS : L ≤ S :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨k₀, rfl⟩))
  have heq : L = S := Submodule.eq_of_le_of_finrank_eq hLS (hL.trans hS.symm)
  have hmem : ∀ j, ∃ c : ℂ, A.col j = c • A.col k₀ := by
    intro j
    have hj : A.col j ∈ L := heq ▸ Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hj
    exact ⟨c, hc.symm⟩
  choose c hc using hmem
  refine ⟨c, ?_, hc⟩
  have hck₀ : (c k₀ - 1) • A.col k₀ = 0 := by
    rw [sub_smul, one_smul, ← hc k₀, sub_self]
  rcases smul_eq_zero.mp hck₀ with hzero | hcol
  · exact sub_eq_zero.mp hzero
  · exact absurd hcol hk₀

private lemma linearIndependent_star {L N : ℕ} {v : Fin L → Fin N → ℂ}
    (hv : LinearIndependent ℂ v) :
    LinearIndependent ℂ (fun i => star (v i)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg i
  have hg' : ∑ j : Fin L, star (g j) • v j = 0 := by
    ext n
    have hn := congrArg star (congrFun hg n)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hn
  exact star_eq_zero.mp (hv (fun j => star (g j)) hg' i)

private lemma rank_eq_card_of_col_eq_smul {N L : ℕ} {m : Fin L → ℕ}
    (A : Matrix (Fin N) ((i : Fin L) × Fin (m i)) ℂ)
    (w : Fin L → Fin N → ℂ) (c : ∀ i : Fin L, Fin (m i) → ℂ)
    (hcol : ∀ i k, A.col ⟨i, k⟩ = c i k • w i)
    (hw : LinearIndependent ℂ w) (hc : ∀ i, c i ≠ 0) :
    A.rank = L := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have hspan : Submodule.span ℂ (Set.range A.col) = Submodule.span ℂ (Set.range w) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨⟨i, k⟩, rfl⟩
      rw [hcol i k]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := Function.ne_iff.mp (hc i)
      have hmem : A.col ⟨i, k⟩ ∈ Submodule.span ℂ (Set.range A.col) :=
        Submodule.subset_span ⟨⟨i, k⟩, rfl⟩
      rw [hcol i k] at hmem
      have hu : w i = (c i k)⁻¹ • (c i k • w i) := by rw [inv_smul_smul₀ hk]
      rw [hu]
      exact Submodule.smul_mem _ _ hmem
  rw [hspan, finrank_span_eq_card hw, Fintype.card_fin]

/-- Single-RIS cascaded channel rank bound:
$\mathrm{rank}(H_2 \Theta H_1) \le \min(\mathrm{rank}(H_1), \mathrm{rank}(H_2))$. -/
theorem singleRIS_rank_le {N M : ℕ} (H₁ : Matrix (Fin M) (Fin N) ℂ)
    (H₂ : Matrix (Fin N) (Fin M) ℂ) (θ : Fin M → ℂ) :
    (H₂ * Matrix.diagonal θ * H₁).rank ≤ min H₁.rank H₂.rank := by
  refine le_min (Matrix.rank_mul_le_right (H₂ * Matrix.diagonal θ) H₁) ?_
  rw [Matrix.mul_assoc]
  exact Matrix.rank_mul_le_left H₂ (Matrix.diagonal θ * H₁)

/-- Precoded and combined single-RIS channel rank bound:
$\mathrm{rank}(F_2 H_2 \Theta H_1 F_1) \le \min(\mathrm{rank}(H_1), \mathrm{rank}(H_2))$. -/
theorem singleRIS_precoded_rank_le {N M : ℕ} (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ)
    (H₁ : Matrix (Fin M) (Fin N) ℂ) (H₂ : Matrix (Fin N) (Fin M) ℂ) (θ : Fin M → ℂ) :
    (F₂ * H₂ * Matrix.diagonal θ * H₁ * F₁).rank ≤ min H₁.rank H₂.rank := by
  have hassoc : F₂ * H₂ * Matrix.diagonal θ * H₁ * F₁ =
      F₂ * (H₂ * Matrix.diagonal θ * H₁) * F₁ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  exact ((Matrix.rank_mul_le_left _ F₁).trans (Matrix.rank_mul_le_right F₂ _)).trans
    (singleRIS_rank_le H₁ H₂ θ)

/-- Under rank-one LoS channels $\mathrm{rank}(H_1) = \mathrm{rank}(H_2) = 1$, a single-RIS
cascaded channel has rank at most $1$. -/
theorem singleRIS_los_rank_le_one {N M : ℕ} {H₁ : Matrix (Fin M) (Fin N) ℂ}
    {H₂ : Matrix (Fin N) (Fin M) ℂ} (h₁ : H₁.rank = 1) (h₂ : H₂.rank = 1) (θ : Fin M → ℂ) :
    (H₂ * Matrix.diagonal θ * H₁).rank ≤ 1 := by
  calc (H₂ * Matrix.diagonal θ * H₁).rank
      ≤ min H₁.rank H₂.rank := singleRIS_rank_le H₁ H₂ θ
    _ = 1 := by rw [h₁, h₂, min_self]

/-- Under rank-one LoS channels $\mathrm{rank}(H_1) = \mathrm{rank}(H_2) = 1$, the single-RIS
cascaded channel has rank $1$ if and only if $H_2 \Theta H_1 \ne 0$. -/
theorem singleRIS_los_rank_eq_one_iff {N M : ℕ} {H₁ : Matrix (Fin M) (Fin N) ℂ}
    {H₂ : Matrix (Fin N) (Fin M) ℂ} (h₁ : H₁.rank = 1) (h₂ : H₂.rank = 1) (θ : Fin M → ℂ) :
    (H₂ * Matrix.diagonal θ * H₁).rank = 1 ↔ H₂ * Matrix.diagonal θ * H₁ ≠ 0 := by
  refine ⟨fun hr hzero => ?_, fun hne => ?_⟩
  · rw [hzero, Matrix.rank_zero] at hr
    exact one_ne_zero hr.symm
  · have hle : (H₂ * Matrix.diagonal θ * H₁).rank ≤ 1 := singleRIS_los_rank_le_one h₁ h₂ θ
    by_contra hr
    have hzero : (H₂ * Matrix.diagonal θ * H₁).rank = 0 := by omega
    exact hne (eq_zero_of_rank_eq_zero hzero)

/-- If $\mathrm{rank}(H_1) = \mathrm{rank}(H_2) = 1$ and there is at least one RIS element $k$
with both $(H_2)_{:,k} \ne 0$ and $(H_1)_{k,:} \ne 0$, then some unit-modulus phase shift
$\theta$ achieves $\mathrm{rank}(H_2 \mathrm{diag}(\theta) H_1) = 1$. -/
theorem exists_unitModulus_singleRIS_rank_eq_one {N M : ℕ} {H₁ : Matrix (Fin M) (Fin N) ℂ}
    {H₂ : Matrix (Fin N) (Fin M) ℂ} (h₁ : H₁.rank = 1) (h₂ : H₂.rank = 1)
    (hsupp : ∃ k, H₂.col k ≠ 0 ∧ H₁.row k ≠ 0) :
    ∃ θ : Fin M → ℂ, (∀ k, ‖θ k‖ = 1) ∧ (H₂ * Matrix.diagonal θ * H₁).rank = 1 := by
  obtain ⟨k₀, hk₂, hk₁⟩ := hsupp
  obtain ⟨c₂, hc₂k₀, hc₂⟩ := exists_col_scale_of_rank_eq_one H₂ h₂ k₀ hk₂
  have h₁T : H₁ᵀ.rank = 1 := by rw [Matrix.rank_transpose, h₁]
  have hk₁T : H₁ᵀ.col k₀ ≠ 0 := by simpa [Matrix.col_transpose] using hk₁
  obtain ⟨c₁, hc₁k₀, hc₁⟩ := exists_col_scale_of_rank_eq_one H₁ᵀ h₁T k₀ hk₁T
  let θ : Fin M → ℂ := Optimization.unitPhaseAlign (fun j => star (c₂ j) * star (c₁ j))
  refine ⟨θ, Optimization.mem_unitTorus_iff.mp (Optimization.unitPhaseAlign_mem_unitTorus _), ?_⟩
  rw [singleRIS_los_rank_eq_one_iff h₁ h₂ θ]
  have hprod : ∀ j : Fin M, c₂ j * θ j * c₁ j = ((‖c₂ j‖ * ‖c₁ j‖ : ℝ) : ℂ) := by
    intro j
    have halign := congrArg star
      (Optimization.star_unitPhaseAlign_mul_self (fun i => star (c₂ i) * star (c₁ i)) j)
    have hre : star ((‖star (c₂ j) * star (c₁ j)‖ : ℝ) : ℂ) =
        ((‖c₂ j‖ * ‖c₁ j‖ : ℝ) : ℂ) := by
      simp
    rw [hre] at halign
    calc c₂ j * θ j * c₁ j
        = star (star (θ j) * (star (c₂ j) * star (c₁ j))) := by
          simp only [star_mul, star_star]
          ring
      _ = ((‖c₂ j‖ * ‖c₁ j‖ : ℝ) : ℂ) := halign
  let S : ℝ := ∑ j : Fin M, ‖c₂ j‖ * ‖c₁ j‖
  have hS_pos : 0 < S := by
    have hterm : ‖c₂ k₀‖ * ‖c₁ k₀‖ ≤ S := Finset.single_le_sum
      (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ k₀)
    have hk₀_one : ‖c₂ k₀‖ * ‖c₁ k₀‖ = 1 := by rw [hc₂k₀, hc₁k₀, norm_one, mul_one]
    linarith
  have hS_ne : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hk₂
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hk₁
  intro hzero
  have hentry : (H₂ * Matrix.diagonal θ * H₁) i₀ l₀ = 0 := by rw [hzero, Matrix.zero_apply]
  have hcalc : (H₂ * Matrix.diagonal θ * H₁) i₀ l₀ =
      (S : ℂ) * H₂.col k₀ i₀ * H₁.row k₀ l₀ := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hsum : (∑ j : Fin M, H₂ i₀ j * θ j * H₁ j l₀) =
        ∑ j : Fin M, (c₂ j * θ j * c₁ j) * (H₂.col k₀ i₀ * H₁.row k₀ l₀) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2ij : H₂ i₀ j = c₂ j * H₂.col k₀ i₀ := by
        simpa [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hc₂ j) i₀
      have h1jl : H₁ j l₀ = c₁ j * H₁.row k₀ l₀ := by
        have := congrFun (hc₁ j) l₀
        simpa [Matrix.col_transpose, Matrix.row_apply, Pi.smul_apply, smul_eq_mul] using this
      rw [h2ij, h1jl]
      ring
    rw [hsum, ← Finset.sum_mul]
    have hS_eq : (∑ j : Fin M, c₂ j * θ j * c₁ j) = (S : ℂ) := by
      simp_rw [hprod, ← Complex.ofReal_sum]
      rfl
    rw [hS_eq, mul_assoc]
  rw [hcalc] at hentry
  exact mul_ne_zero (mul_ne_zero hS_ne hi₀) hl₀ hentry

/-- Aggregated block-matrix rank inequality for the effective multi-RIS channel:
$\mathrm{rank}(H) \le \min(\mathrm{rank}(\hat{H}), \mathrm{rank}(\bar{H}))$. -/
theorem effectiveChannel_rank_le_min_agg {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    (sys.effectiveChannel θ).rank ≤ min sys.aggRxChannel.rank sys.aggTxChannel.rank := by
  rw [effectiveChannel_eq_agg_mul sys θ]
  refine le_min ?_ (Matrix.rank_mul_le_right _ _)
  rw [Matrix.mul_assoc]
  exact Matrix.rank_mul_le_left _ _

/-- Per-surface rank sum inequality for the effective multi-RIS channel:
$\mathrm{rank}(H) \le \sum_{i=1}^L \min(\mathrm{rank}(\hat{H}_i), \mathrm{rank}(\bar{H}_i))$. -/
theorem effectiveChannel_rank_le_sum_min {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    (sys.effectiveChannel θ).rank ≤ ∑ i : Fin L, min (sys.Hhat i).rank (sys.Hbar i).rank := by
  rw [MultiRISSystem.effectiveChannel_def]
  refine (rank_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [min_comm]
  exact singleRIS_rank_le (sys.Hbar i) (sys.Hhat i) (θ i)

/-- Rank-one line-of-sight (LoS) multi-RIS channel decomposition:
$\hat{H}_i = u_i a_i^H$ and $\bar{H}_i = b_i v_i^H$ for every surface $i \in \mathrm{Fin}\,L$. -/
def IsRankOneLoSChannel {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (u v : Fin L → Fin N → ℂ) (a b : ∀ i : Fin L, Fin (m i) → ℂ) : Prop :=
  (∀ i, sys.Hhat i = Matrix.vecMulVec (u i) (star (a i))) ∧
    (∀ i, sys.Hbar i = Matrix.vecMulVec (b i) (star (v i)))

/-- Definitional equation for `IsRankOneLoSChannel`. -/
theorem isRankOneLoSChannel_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (u v : Fin L → Fin N → ℂ) (a b : ∀ i : Fin L, Fin (m i) → ℂ) :
    IsRankOneLoSChannel sys u v a b =
      ((∀ i, sys.Hhat i = Matrix.vecMulVec (u i) (star (a i))) ∧
        (∀ i, sys.Hbar i = Matrix.vecMulVec (b i) (star (v i)))) :=
  rfl

/-- Characterization of `IsRankOneLoSChannel`. -/
@[simp, grind =]
theorem isRankOneLoSChannel_iff {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (u v : Fin L → Fin N → ℂ) (a b : ∀ i : Fin L, Fin (m i) → ℂ) :
    IsRankOneLoSChannel sys u v a b ↔
      (∀ i, sys.Hhat i = Matrix.vecMulVec (u i) (star (a i))) ∧
        (∀ i, sys.Hbar i = Matrix.vecMulVec (b i) (star (v i))) :=
  Iff.rfl

/-- Under rank-one LoS channels $\hat{H}_i = u_i a_i^H$ with linearly independent steering vectors
$u_1, \ldots, u_L$ and nonzero RIS response vectors $a_i \ne 0$, the horizontally concatenated
RIS-to-receiver channel $\hat{H}$ has rank $L$. -/
theorem aggRxChannel_rank_eq_of_los {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (u : Fin L → Fin N → ℂ) (a : ∀ i : Fin L, Fin (m i) → ℂ)
    (hhat : ∀ i, sys.Hhat i = Matrix.vecMulVec (u i) (star (a i)))
    (hu : LinearIndependent ℂ u) (ha : ∀ i, a i ≠ 0) :
    sys.aggRxChannel.rank = L := by
  refine rank_eq_card_of_col_eq_smul sys.aggRxChannel u (fun i k => star (a i k)) ?_ hu ?_
  · intro i k
    ext r
    simp [Matrix.col_apply, hhat i, Matrix.vecMulVec_apply, mul_comm]
  · intro i hzero
    apply ha i
    ext k
    exact star_eq_zero.mp (congrFun hzero k)

/-- Under rank-one LoS channels $\bar{H}_i = b_i v_i^H$ with linearly independent steering vectors
$v_1, \ldots, v_L$ and nonzero RIS response vectors $b_i \ne 0$, the vertically concatenated
transmitter-to-RIS channel $\bar{H}$ has rank $L$. -/
theorem aggTxChannel_rank_eq_of_los {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (v : Fin L → Fin N → ℂ) (b : ∀ i : Fin L, Fin (m i) → ℂ)
    (hbar : ∀ i, sys.Hbar i = Matrix.vecMulVec (b i) (star (v i)))
    (hv : LinearIndependent ℂ v) (hb : ∀ i, b i ≠ 0) :
    sys.aggTxChannel.rank = L := by
  rw [← Matrix.rank_transpose]
  refine rank_eq_card_of_col_eq_smul sys.aggTxChannelᵀ (fun i => star (v i)) b ?_
    (linearIndependent_star hv) hb
  · intro i k
    ext c
    simp [Matrix.col_apply, hbar i, Matrix.vecMulVec_apply]

/-- Under rank-one LoS channels with linearly independent steering vectors $u, v$ and nonzero RIS
responses $a_i, b_i$, the effective multi-RIS channel rank is at most $L$ for every phase-shift
configuration $\theta$. -/
theorem effectiveChannel_rank_le_of_los {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (u v : Fin L → Fin N → ℂ) (a b : ∀ i : Fin L, Fin (m i) → ℂ)
    (hlos : IsRankOneLoSChannel sys u v a b)
    (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    (sys.effectiveChannel θ).rank ≤ L := by
  have hrx : sys.aggRxChannel.rank = L := aggRxChannel_rank_eq_of_los sys u a hlos.1 hu ha
  have htx : sys.aggTxChannel.rank = L := aggTxChannel_rank_eq_of_los sys v b hlos.2 hv hb
  calc (sys.effectiveChannel θ).rank
      ≤ min sys.aggRxChannel.rank sys.aggTxChannel.rank := effectiveChannel_rank_le_min_agg sys θ
    _ = L := by rw [hrx, htx, min_self]

/-- Under rank-one LoS channels with linearly independent steering vectors $u, v$ and overlapping
nonzero element support $\exists k, a_{i,k} \ne 0 \wedge b_{i,k} \ne 0$ on every surface $i$,
there exists a unit-modulus RIS phase configuration $\theta$ achieving full LoS rank $L$. -/
theorem exists_unitModulus_effectiveChannel_rank_eq_of_los {N L : ℕ} {m : Fin L → ℕ}
    (sys : MultiRISSystem N L m) (u v : Fin L → Fin N → ℂ) (a b : ∀ i : Fin L, Fin (m i) → ℂ)
    (hlos : IsRankOneLoSChannel sys u v a b)
    (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hsupp : ∀ i, ∃ k, a i k ≠ 0 ∧ b i k ≠ 0) :
    ∃ θ : ∀ i : Fin L, Fin (m i) → ℂ,
      IsUnitModulusRIS θ ∧ (sys.effectiveChannel θ).rank = L := by
  have hle : ∀ θ, (sys.effectiveChannel θ).rank ≤ L :=
    effectiveChannel_rank_le_of_los sys u v a b hlos hu hv ha hb
  let θ : ∀ i : Fin L, Fin (m i) → ℂ :=
    fun i => Optimization.unitPhaseAlign (fun k => a i k * star (b i k))
  refine ⟨θ, fun i =>
    Optimization.mem_unitTorus_iff.mp (Optimization.unitPhaseAlign_mem_unitTorus _),
    le_antisymm (hle θ) ?_⟩
  let α : Fin L → ℂ := fun i => ∑ k : Fin (m i), star (a i k) * θ i k * b i k
  have hα : ∀ i, α i ≠ 0 := by
    intro i
    have hterm : ∀ k : Fin (m i),
        star (a i k) * θ i k * b i k = ((‖a i k‖ * ‖b i k‖ : ℝ) : ℂ) := by
      intro k
      have halign := congrArg star
        (Optimization.star_unitPhaseAlign_mul_self (fun j => a i j * star (b i j)) k)
      have hre : star ((‖a i k * star (b i k)‖ : ℝ) : ℂ) = ((‖a i k‖ * ‖b i k‖ : ℝ) : ℂ) := by
        simp
      rw [hre] at halign
      calc star (a i k) * θ i k * b i k
          = star (star (θ i k) * (a i k * star (b i k))) := by
            simp only [star_mul, star_star]
            ring
        _ = ((‖a i k‖ * ‖b i k‖ : ℝ) : ℂ) := halign
    have hsum : α i = ((∑ k : Fin (m i), ‖a i k‖ * ‖b i k‖ : ℝ) : ℂ) := by
      simp_rw [α, hterm, ← Complex.ofReal_sum]
    rw [hsum, Complex.ofReal_ne_zero]
    obtain ⟨k₀, hak₀, hbk₀⟩ := hsupp i
    have hk₀_pos : 0 < ‖a i k₀‖ * ‖b i k₀‖ :=
      mul_pos (norm_pos_iff.mpr hak₀) (norm_pos_iff.mpr hbk₀)
    have hle_sum : ‖a i k₀‖ * ‖b i k₀‖ ≤ ∑ k : Fin (m i), ‖a i k‖ * ‖b i k‖ :=
      Finset.single_le_sum (fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ k₀)
    linarith
  let U : Matrix (Fin N) (Fin L) ℂ := Matrix.of fun r i => u i r
  let D : Matrix (Fin L) (Fin L) ℂ := Matrix.diagonal α
  let V : Matrix (Fin L) (Fin N) ℂ := Matrix.of fun i c => star (v i c)
  have hfac : sys.effectiveChannel θ = U * D * V := by
    ext r c
    rw [MultiRISSystem.effectiveChannel_def]
    simp only [Matrix.sum_apply, Matrix.mul_apply, hlos.1, hlos.2, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      U, D, V, Matrix.of_apply, Pi.star_apply, α]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hV_surj : Function.Surjective V.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (linearIndependent_star hv).rank_matrix
  have hrange :
      LinearMap.range U.mulVecLin ≤ LinearMap.range (sys.effectiveChannel θ).mulVecLin := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hV_surj (fun i => (α i)⁻¹ * y i)
    refine ⟨x, ?_⟩
    change (sys.effectiveChannel θ) *ᵥ x = U *ᵥ y
    rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx]
    congr 1
    ext i
    simp only [D, Matrix.mulVec_diagonal]
    rw [← mul_assoc, mul_inv_cancel₀ (hα i), one_mul]
  have hU_rank : U.rank = L := by
    rw [← Matrix.rank_transpose]
    have hUT : Uᵀ.row = u := rfl
    have hcard := hu.rank_matrix
    rw [← hUT, Fintype.card_fin] at hcard
    exact hcard
  calc L = U.rank := hU_rank.symm
    _ ≤ (sys.effectiveChannel θ).rank := Submodule.finrank_mono hrange

end RankBounds

section RicianAndR2C

/-! ### 4. Rician fading channel and R2C/C2R Euclidean isometry -/

/-- Rician fading channel model combining a deterministic line-of-sight (LoS) component
$G_{\mathrm{LoS}}$ and a scattered non-line-of-sight (NLoS) component $G_{\mathrm{NLoS}}$ with
Rician $K$-factor $K \ge 0$:
$G = \sqrt{\frac{K}{K + 1}}\,G_{\mathrm{LoS}} + \sqrt{\frac{1}{K + 1}}\,G_{\mathrm{NLoS}}$. -/
noncomputable def ricianChannel {p q : Type*} (K : ℝ) (G_LoS G_NLoS : Matrix p q ℂ) :
    Matrix p q ℂ :=
  (√(K / (K + 1)) : ℂ) • G_LoS + (√(1 / (K + 1)) : ℂ) • G_NLoS

/-- Definitional equation for `ricianChannel`. -/
theorem ricianChannel_def {p q : Type*} (K : ℝ) (G_LoS G_NLoS : Matrix p q ℂ) :
    ricianChannel K G_LoS G_NLoS =
      (√(K / (K + 1)) : ℂ) • G_LoS + (√(1 / (K + 1)) : ℂ) • G_NLoS :=
  rfl

/-- At Rician factor $K = 0$ (pure Rayleigh/NLoS fading), `ricianChannel` reduces to
$G_{\mathrm{NLoS}}$. -/
@[simp, grind =]
theorem ricianChannel_zero {p q : Type*} (G_LoS G_NLoS : Matrix p q ℂ) :
    ricianChannel 0 G_LoS G_NLoS = G_NLoS := by
  simp [ricianChannel_def]

/-- Power-conservation identity for Rician fading weights: for $K \ge 0$, the squared LoS and
NLoS amplitude weights sum to $1$. -/
theorem ricianChannel_power_weights {K : ℝ} (hK : 0 ≤ K) :
    (√(K / (K + 1))) ^ 2 + (√(1 / (K + 1))) ^ 2 = 1 := by
  have h1 : 0 ≤ K / (K + 1) := by positivity
  have h2 : 0 ≤ 1 / (K + 1) := by positivity
  have hne : K + 1 ≠ 0 := by linarith
  rw [Real.sq_sqrt h1, Real.sq_sqrt h2]
  field_simp

/-- High-$K$ deterministic LoS limit: as $K \to \infty$, `ricianChannel K G_LoS G_NLoS` converges
to $G_{\mathrm{LoS}}$ in the product topology on matrices. -/
theorem tendsto_ricianChannel_atTop {p q : Type*} (G_LoS G_NLoS : Matrix p q ℂ) :
    Filter.Tendsto (fun K => ricianChannel K G_LoS G_NLoS) Filter.atTop (nhds G_LoS) := by
  have hinv : Filter.Tendsto (fun K : ℝ => 1 / (K + 1)) Filter.atTop (nhds 0) := by
    have hcomp : Filter.Tendsto (fun K : ℝ => (K + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right Filter.atTop 1 tendsto_id)
    simpa only [one_div] using hcomp
  have hratio : Filter.Tendsto (fun K : ℝ => K / (K + 1)) Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun K : ℝ => 1 - 1 / (K + 1)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with K hK
    have hne : K + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hw1 : Filter.Tendsto (fun K : ℝ => (√(K / (K + 1)) : ℂ)) Filter.atTop (nhds 1) := by
    have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hratio.sqrt
    simpa only [Function.comp_def, Real.sqrt_one, Complex.ofReal_one] using hcomp
  have hw2 : Filter.Tendsto (fun K : ℝ => (√(1 / (K + 1)) : ℂ)) Filter.atTop (nhds 0) := by
    have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hinv.sqrt
    simpa only [Function.comp_def, Real.sqrt_zero, Complex.ofReal_zero] using hcomp
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hentry := (hw1.mul_const (G_LoS i j)).add (hw2.mul_const (G_NLoS i j))
  simpa [ricianChannel_def] using hentry

/-- Real-to-complex (R2C) and complex-to-real (C2R) $\mathbb{R}$-linear equivalence between
$\mathbb{R}^{2n}$ and $\mathbb{C}^n$, pairing coordinates $(i, n + i)$ via `finProdFinEquiv`. -/
def r2cLinearEquiv (n : ℕ) : (Fin (2 * n) → ℝ) ≃ₗ[ℝ] (Fin n → ℂ) where
  toFun x i := ⟨x (finProdFinEquiv (0, i)), x (finProdFinEquiv (1, i))⟩
  invFun z j :=
    if (finProdFinEquiv.symm j).1 = 0 then (z (finProdFinEquiv.symm j).2).re
    else (z (finProdFinEquiv.symm j).2).im
  left_inv x := by
    ext j
    rcases hp : finProdFinEquiv.symm j with ⟨a, i⟩
    have hj : j = finProdFinEquiv (a, i) := (Equiv.symm_apply_eq finProdFinEquiv).mp hp
    fin_cases a <;> simp [hj]
  right_inv z := funext fun i => Complex.ext (by simp) (by simp)
  map_add' x y := funext fun i => Complex.ext rfl rfl
  map_smul' c x := funext fun i => Complex.ext (by simp) (by simp)

/-- Entrywise evaluation of `r2cLinearEquiv`. -/
@[simp, grind =]
theorem r2cLinearEquiv_apply (n : ℕ) (x : Fin (2 * n) → ℝ) (i : Fin n) :
    r2cLinearEquiv n x i = ⟨x (finProdFinEquiv (0, i)), x (finProdFinEquiv (1, i))⟩ :=
  rfl

/-- Entrywise evaluation of `(r2cLinearEquiv n).symm` (the C2R linear map). -/
@[simp, grind =]
theorem r2cLinearEquiv_symm_apply (n : ℕ) (z : Fin n → ℂ) (j : Fin (2 * n)) :
    (r2cLinearEquiv n).symm z j =
      if (finProdFinEquiv.symm j).1 = 0 then (z (finProdFinEquiv.symm j).2).re
      else (z (finProdFinEquiv.symm j).2).im :=
  rfl

/-- Real-to-complex (R2C) and complex-to-real (C2R) $\mathbb{R}$-linear isometry equivalence
between `EuclideanSpace ℝ (Fin (2 * n))` and `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def r2cEuclideanIsometry (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
  { toFun := fun x => WithLp.toLp 2 (r2cLinearEquiv n (WithLp.ofLp x))
    invFun := fun z => WithLp.toLp 2 ((r2cLinearEquiv n).symm (WithLp.ofLp z))
    left_inv := fun x => WithLp.ofLp_injective (p := 2) ((r2cLinearEquiv n).left_inv x.ofLp)
    right_inv := fun z => WithLp.ofLp_injective (p := 2) ((r2cLinearEquiv n).right_inv z.ofLp)
    map_add' :=
      fun x y => WithLp.ofLp_injective (p := 2) ((r2cLinearEquiv n).map_add x.ofLp y.ofLp)
    map_smul' :=
      fun c x => WithLp.ofLp_injective (p := 2) ((r2cLinearEquiv n).map_smul c x.ofLp)
    norm_map' := fun x => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      have hsum : (∑ i : Fin n,
          ‖(WithLp.toLp 2 (r2cLinearEquiv n (WithLp.ofLp x))) i‖ ^ 2) =
            ∑ i : Fin n, ∑ a : Fin 2, x (finProdFinEquiv (a, i)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change x (finProdFinEquiv (0, i)) * x (finProdFinEquiv (0, i)) +
          x (finProdFinEquiv (1, i)) * x (finProdFinEquiv (1, i)) =
          ∑ a : Fin 2, x (finProdFinEquiv (a, i)) ^ 2
        rw [Fin.sum_univ_two, sq, sq]
      change (∑ i : Fin n,
          ‖(WithLp.toLp 2 (r2cLinearEquiv n (WithLp.ofLp x))) i‖ ^ 2) =
            ∑ j : Fin (2 * n), x j ^ 2
      rw [hsum, ← Fintype.sum_prod_type_right (fun p : Fin 2 × Fin n => x (finProdFinEquiv p) ^ 2)]
      exact Equiv.sum_comp finProdFinEquiv (fun j => x j ^ 2) }

/-- The R2C mapping `r2cEuclideanIsometry` preserves the Euclidean $\ell_2$ norm. -/
@[grind =]
theorem norm_r2cEuclideanIsometry (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖r2cEuclideanIsometry n x‖ = ‖x‖ :=
  (r2cEuclideanIsometry n).norm_map x

/-- The C2R inverse mapping `(r2cEuclideanIsometry n).symm` preserves the Euclidean $\ell_2$
norm. -/
@[grind =]
theorem norm_r2cEuclideanIsometry_symm (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    ‖(r2cEuclideanIsometry n).symm z‖ = ‖z‖ :=
  (r2cEuclideanIsometry n).symm.norm_map z

end RicianAndR2C

end Papers.arxiv_2505_01170
