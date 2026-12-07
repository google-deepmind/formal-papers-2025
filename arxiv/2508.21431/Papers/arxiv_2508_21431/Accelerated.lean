module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Huang, Jinming Xu, Jiming Chen, Karl
   Henrik Johansson, "An Optimistic Gradient Tracking Method for Distributed Minimax
   Optimization", arXiv:2508.21431 (v1), https://arxiv.org/abs/2508.21431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21431.Contraction
public import PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.ChebyshevProtocol

/-!
# Accelerated DOGT Protocol, Spectral Contraction, and Repaired Communication Complexity

This module formalizes the Accelerated Distributed Optimistic Gradient Tracking (ADOGT) protocol,
its equivalence with the Liu–Morse polynomial mixing operator, the Chebyshev first-kind symmetric
alternative, and the repaired linear convergence and communication-complexity theorems from Yan
Huang, Jinming Xu, Jiming Chen, and Karl Henrik Johansson, *An Optimistic Gradient Tracking Method
for Distributed Minimax Optimization* (`arXiv:2508.21431v1`), proved under standard Lean axioms.

## Main declarations

- **Accelerated consensus and ADOGT equivalence**: `accConsensusIter`,
  `accConsensusIter_eq_kronIdMap_liuMorseMatrix`, `adogtLiuMorseMatrix`, `adogtChebyshevMatrix`,
  `adogtState`, `adogtZ`, `adogtZPrev`, `adogtR`, `adogtZ_eq_dogtZ`, `adogtZPrev_eq_dogtZPrev`,
  `adogtR_eq_dogtR`, `nodeAvg_adogtR`, `nodeAvg_adogtZ_succ`,
  `norm_adogtZ_cons_sq_le_dogtLyapunov`, `norm_adogtZ_sub_constVec_sq_le_dogtLyapunov`.
- **Spectral contraction and step-size bridges**: `spectralGapSq_adogtLiuMorseMatrix_le_half`,
  `spectralGapSq_adogtLiuMorseMatrix_le_div`, `spectralGapSq_adogtChebyshevMatrix_le_half`,
  `spectralGapSq_adogtChebyshevMatrix_le_div`, `isValidDOGTStepsize_of_spectralGapSq_le_half`,
  `isValidDOGTStepsize_of_spectralGapSq_le_div_kappa`.
- **Repaired convergence and communication complexity**: `thm_acc_dogt_liuMorse_constT`,
  `thm_acc_dogt_liuMorse_logKappa`, `thm_acc_dogt_chebyshev_constT`,
  `thm_acc_dogt_chebyshev_logKappa`, `thm_acc_dogt_liuMorse_constT_of_hasConsensusGap`,
  `thm_acc_dogt_chebyshev_constT_of_hasConsensusGap`,
  `thm_acc_dogt_liuMorse_logKappa_of_hasConsensusGap`,
  `thm_acc_dogt_chebyshev_logKappa_of_hasConsensusGap`.
-/

public section

namespace Papers.arxiv_2508_21431

open scoped BigOperators

/-! ### 1. Accelerated Consensus Protocol and ADOGT Matrix Equivalence -/

section AcceleratedConsensus

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Accelerated two-step gossip consensus iteration on stacked node vectors with mixing matrix `W`
and momentum parameter `η`, initialized at `θ_{-1} = θ_0 = θ`. -/
@[expose] noncomputable def accConsensusIter (W : Matrix ι ι ℝ) (η : ℝ)
    (θ : PiLp 2 fun _ : ι ↦ E) : ℕ → PiLp 2 fun _ : ι ↦ E
  | 0 => θ
  | 1 => (1 + η) • Matrix.kronIdMap W θ - η • θ
  | t + 2 =>
      (1 + η) • Matrix.kronIdMap W (accConsensusIter W η θ (t + 1)) -
        η • accConsensusIter W η θ t

/-- Zero-step accelerated consensus returns the initial stacked vector. -/
@[simp] theorem accConsensusIter_zero (W : Matrix ι ι ℝ) (η : ℝ) (θ : PiLp 2 fun _ : ι ↦ E) :
    accConsensusIter W η θ 0 = θ := rfl

/-- One-step accelerated consensus update `(1 + η) • (W ⊗ I) θ - η • θ`. -/
@[simp] theorem accConsensusIter_one (W : Matrix ι ι ℝ) (η : ℝ) (θ : PiLp 2 fun _ : ι ↦ E) :
    accConsensusIter W η θ 1 = (1 + η) • Matrix.kronIdMap W θ - η • θ := rfl

/-- Two-step recurrence for `accConsensusIter`. -/
theorem accConsensusIter_add_two (W : Matrix ι ι ℝ) (η : ℝ) (θ : PiLp 2 fun _ : ι ↦ E) (t : ℕ) :
    accConsensusIter W η θ (t + 2) =
      (1 + η) • Matrix.kronIdMap W (accConsensusIter W η θ (t + 1)) -
        η • accConsensusIter W η θ t := rfl

/-- Nodewise expansion of the first accelerated consensus step. -/
theorem accConsensusIter_one_apply (W : Matrix ι ι ℝ) (η : ℝ) (θ : PiLp 2 fun _ : ι ↦ E)
    (i : ι) : accConsensusIter W η θ 1 i = (1 + η) • (∑ j, W i j • θ j) - η • θ i := by
  simp [accConsensusIter_one, Matrix.kronIdMap_apply]

/-- Nodewise expansion of the general two-step accelerated consensus update. -/
theorem accConsensusIter_add_two_apply (W : Matrix ι ι ℝ) (η : ℝ) (θ : PiLp 2 fun _ : ι ↦ E)
    (t : ℕ) (i : ι) :
    accConsensusIter W η θ (t + 2) i =
      (1 + η) • (∑ j, W i j • accConsensusIter W η θ (t + 1) j) -
        η • accConsensusIter W η θ t i := by
  simp [accConsensusIter_add_two, Matrix.kronIdMap_apply]

/-- Exact equivalence between `t` steps of the accelerated consensus vector recursion and the
Kronecker lift of the Liu–Morse polynomial mixing matrix `Matrix.liuMorseMatrix W η t`. -/
theorem accConsensusIter_eq_kronIdMap_liuMorseMatrix [DecidableEq ι]
    (W : Matrix ι ι ℝ) (η : ℝ) (θ : PiLp 2 fun _ : ι ↦ E) (t : ℕ) :
    accConsensusIter W η θ t = Matrix.kronIdMap (Matrix.liuMorseMatrix W η t) θ := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | _ | n
    · rw [accConsensusIter_zero, Matrix.liuMorseMatrix_zero, Matrix.kronIdMap_id,
        LinearMap.id_apply]
    · rw [accConsensusIter_one, Matrix.liuMorseMatrix_one, Matrix.kronIdMap_sub,
        Matrix.kronIdMap_smul, Matrix.kronIdMap_smul, Matrix.kronIdMap_id,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply]
    · rw [accConsensusIter_add_two, ih (n + 1) (by omega), ih n (by omega),
        Matrix.liuMorseMatrix_add_two, Matrix.kronIdMap_sub, Matrix.kronIdMap_smul,
        Matrix.kronIdMap_smul, Matrix.kronIdMap_mul, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply]

end AcceleratedConsensus

section ADOGTMatrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Effective `T`-step Liu–Morse mixing matrix `M_T` used by ADOGT with Chebyshev momentum
`Polynomial.chebyshevGossipMomentum (spectralGapSq W)`. -/
@[expose] noncomputable def adogtLiuMorseMatrix (W : Matrix ι ι ℝ) (T : ℕ) : Matrix ι ι ℝ :=
  Matrix.liuMorseMatrix W (Polynomial.chebyshevGossipMomentum (spectralGapSq W)) T

/-- Definitional expansion of `adogtLiuMorseMatrix`. -/
theorem adogtLiuMorseMatrix_def (W : Matrix ι ι ℝ) (T : ℕ) :
    adogtLiuMorseMatrix W T =
      Matrix.liuMorseMatrix W (Polynomial.chebyshevGossipMomentum (spectralGapSq W)) T := rfl

/-- Zero-round Liu–Morse ADOGT matrix equals the identity matrix. -/
@[simp] theorem adogtLiuMorseMatrix_zero (W : Matrix ι ι ℝ) : adogtLiuMorseMatrix W 0 = 1 :=
  Matrix.liuMorseMatrix_zero W _

/-- One-round Liu–Morse ADOGT matrix expansion. -/
theorem adogtLiuMorseMatrix_one (W : Matrix ι ι ℝ) :
    adogtLiuMorseMatrix W 1 =
      (1 + Polynomial.chebyshevGossipMomentum (spectralGapSq W)) • W -
        Polynomial.chebyshevGossipMomentum (spectralGapSq W) • 1 :=
  Matrix.liuMorseMatrix_one W _

/-- Three-term recurrence for `adogtLiuMorseMatrix`. -/
theorem adogtLiuMorseMatrix_add_two (W : Matrix ι ι ℝ) (t : ℕ) :
    adogtLiuMorseMatrix W (t + 2) =
      (1 + Polynomial.chebyshevGossipMomentum (spectralGapSq W)) •
          (W * adogtLiuMorseMatrix W (t + 1)) -
        Polynomial.chebyshevGossipMomentum (spectralGapSq W) • adogtLiuMorseMatrix W t :=
  Matrix.liuMorseMatrix_add_two W _ t

/-- The Liu–Morse ADOGT matrix preserves `Matrix.IsBalancedConsensus`. -/
theorem isBalancedConsensus_adogtLiuMorseMatrix {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (T : ℕ) : (adogtLiuMorseMatrix W T).IsBalancedConsensus :=
  hW.liuMorseMatrix _ T

/-- Symmetry of `adogtLiuMorseMatrix` when `W` is symmetric. -/
theorem isSymm_adogtLiuMorseMatrix {W : Matrix ι ι ℝ} (hSym : W.IsSymm) (T : ℕ) :
    (adogtLiuMorseMatrix W T).IsSymm :=
  Matrix.isSymm_liuMorseMatrix hSym _ T

/-- Effective `T`-step Chebyshev first-kind accelerated mixing matrix tuned to the spectral
radius `Real.sqrt (spectralGapSq W)` on the disagreement subspace. -/
@[expose] noncomputable def adogtChebyshevMatrix (W : Matrix ι ι ℝ) (T : ℕ) : Matrix ι ι ℝ :=
  Matrix.chebyshevGossipMatrix W (Real.sqrt (spectralGapSq W)) T

/-- Definitional expansion of `adogtChebyshevMatrix`. -/
theorem adogtChebyshevMatrix_def (W : Matrix ι ι ℝ) (T : ℕ) :
    adogtChebyshevMatrix W T =
      Matrix.chebyshevGossipMatrix W (Real.sqrt (spectralGapSq W)) T := rfl

/-- Zero-round Chebyshev ADOGT matrix equals the identity matrix. -/
@[simp] theorem adogtChebyshevMatrix_zero (W : Matrix ι ι ℝ) : adogtChebyshevMatrix W 0 = 1 :=
  Matrix.chebyshevGossipMatrix_zero W _

/-- One-round Chebyshev ADOGT matrix equals `W`. -/
@[simp] theorem adogtChebyshevMatrix_one (W : Matrix ι ι ℝ) : adogtChebyshevMatrix W 1 = W :=
  Matrix.chebyshevGossipMatrix_one W _

private lemma sqrt_spectralGapSq_eq (W : Matrix ι ι ℝ) :
    Real.sqrt (spectralGapSq W) =
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - Matrix.completeConsensus ι)‖ := by
  rw [spectralGapSq_def, Real.sqrt_sq (norm_nonneg _)]

private lemma sqrt_spectralGapSq_lt_one {W : Matrix ι ι ℝ} (hρ : spectralGapSq W < 1) :
    Real.sqrt (spectralGapSq W) < 1 :=
  (Real.sqrt_lt_sqrt (spectralGapSq_nonneg W) hρ).trans_eq Real.sqrt_one

/-- The Chebyshev first-kind ADOGT matrix preserves `Matrix.IsBalancedConsensus` whenever
`spectralGapSq W < 1`. -/
theorem isBalancedConsensus_adogtChebyshevMatrix {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hρ : spectralGapSq W < 1) (T : ℕ) :
    (adogtChebyshevMatrix W T).IsBalancedConsensus :=
  hW.chebyshevGossipMatrix (Real.sqrt_nonneg _) (sqrt_spectralGapSq_lt_one hρ) T

/-- Symmetry of `adogtChebyshevMatrix` when `W` is symmetric. -/
theorem isSymm_adogtChebyshevMatrix {W : Matrix ι ι ℝ} (hSym : W.IsSymm) (T : ℕ) :
    (adogtChebyshevMatrix W T).IsSymm :=
  Matrix.isSymm_chebyshevGossipMatrix hSym _ T

end ADOGTMatrices

section ADOGTRecursion

variable {ι E₁ E₂ : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
variable (W : Matrix ι ι ℝ) (T : ℕ)
variable (gx : ι → E₁ → E₂ → E₁) (gy : ι → E₁ → E₂ → E₂)
variable (γ : ℝ) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂)

/-- Joint recursive state `(Z_k, Z_{k-1}, R_k)` of ADOGT obtained by replacing each single-round
gossip communication step of DOGT with `T` steps of `accConsensusIter`. -/
@[expose] noncomputable def adogtState :
    ℕ → (PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) ×
        (PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) ×
        (PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂)
  | 0 => (z0, z0, stackedGrad gx gy z0)
  | k + 1 =>
    let η := Polynomial.chebyshevGossipMomentum (spectralGapSq W)
    let st := adogtState k
    let znext := accConsensusIter W η
      (st.1 - γ • (st.2.2 + stackedGrad gx gy st.1 - stackedGrad gx gy st.2.1)) T
    let rnext := accConsensusIter W η
      (st.2.2 + stackedGrad gx gy znext - stackedGrad gx gy st.1) T
    (znext, st.1, rnext)

/-- Joint primal-dual ADOGT iterate `Z_k`. -/
@[expose] noncomputable def adogtZ (k : ℕ) : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂ :=
  (adogtState W T gx gy γ z0 k).1

/-- Previous joint ADOGT iterate `Z_{k-1}`, with `Z_{-1} = z0` at `k = 0`. -/
@[expose] noncomputable def adogtZPrev (k : ℕ) : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂ :=
  (adogtState W T gx gy γ z0 k).2.1

/-- Joint gradient-tracking ADOGT iterate `R_k`. -/
@[expose] noncomputable def adogtR (k : ℕ) : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂ :=
  (adogtState W T gx gy γ z0 k).2.2

/-- Initial joint ADOGT iterate equals `z0`. -/
@[simp] theorem adogtZ_zero : adogtZ W T gx gy γ z0 0 = z0 := rfl

/-- Initial previous joint ADOGT iterate equals `z0`. -/
@[simp] theorem adogtZPrev_zero : adogtZPrev W T gx gy γ z0 0 = z0 := rfl

/-- Initial joint gradient-tracking ADOGT iterate equals `stackedGrad gx gy z0`. -/
@[simp] theorem adogtR_zero : adogtR W T gx gy γ z0 0 = stackedGrad gx gy z0 := rfl

/-- At `k + 1`, `adogtZPrev` equals `adogtZ` at `k`. -/
@[simp] theorem adogtZPrev_succ (k : ℕ) :
    adogtZPrev W T gx gy γ z0 (k + 1) = adogtZ W T gx gy γ z0 k := rfl

/-- One-step ADOGT update for the joint primal-dual iterate `Z_{k+1}`. -/
theorem adogtZ_succ (k : ℕ) :
    adogtZ W T gx gy γ z0 (k + 1) =
      accConsensusIter W (Polynomial.chebyshevGossipMomentum (spectralGapSq W))
        (adogtZ W T gx gy γ z0 k -
          γ • (adogtR W T gx gy γ z0 k +
            stackedGrad gx gy (adogtZ W T gx gy γ z0 k) -
            stackedGrad gx gy (adogtZPrev W T gx gy γ z0 k))) T := rfl

/-- One-step ADOGT update for the joint gradient-tracking iterate `R_{k+1}`. -/
theorem adogtR_succ (k : ℕ) :
    adogtR W T gx gy γ z0 (k + 1) =
      accConsensusIter W (Polynomial.chebyshevGossipMomentum (spectralGapSq W))
        (adogtR W T gx gy γ z0 k +
          stackedGrad gx gy (adogtZ W T gx gy γ z0 (k + 1)) -
          stackedGrad gx gy (adogtZ W T gx gy γ z0 k)) T := rfl

private lemma adogt_eq_dogt_all (k : ℕ) :
    adogtZ W T gx gy γ z0 k = dogtZ (adogtLiuMorseMatrix W T) gx gy γ z0 k ∧
      adogtZPrev W T gx gy γ z0 k = dogtZPrev (adogtLiuMorseMatrix W T) gx gy γ z0 k ∧
      adogtR W T gx gy γ z0 k = dogtR (adogtLiuMorseMatrix W T) gx gy γ z0 k := by
  induction k with
  | zero =>
    exact ⟨by rw [adogtZ_zero, dogtZ_zero], by rw [adogtZPrev_zero, dogtZPrev_zero],
      by rw [adogtR_zero, dogtR_zero]⟩
  | succ k ih =>
    rcases ih with ⟨hz, hzp, hr⟩
    have hz_succ :
        adogtZ W T gx gy γ z0 (k + 1) = dogtZ (adogtLiuMorseMatrix W T) gx gy γ z0 (k + 1) := by
      rw [adogtZ_succ, dogtZ_succ, accConsensusIter_eq_kronIdMap_liuMorseMatrix,
        ← adogtLiuMorseMatrix_def, hz, hzp, hr]
    refine ⟨hz_succ, by rw [adogtZPrev_succ, dogtZPrev_succ, hz], ?_⟩
    rw [adogtR_succ, dogtR_succ, accConsensusIter_eq_kronIdMap_liuMorseMatrix,
      ← adogtLiuMorseMatrix_def, hz_succ, hz, hr]

/-- The ADOGT primal-dual iterates coincide with the DOGT iterates driven by
`adogtLiuMorseMatrix W T`. -/
theorem adogtZ_eq_dogtZ (k : ℕ) :
    adogtZ W T gx gy γ z0 k = dogtZ (adogtLiuMorseMatrix W T) gx gy γ z0 k :=
  (adogt_eq_dogt_all W T gx gy γ z0 k).1

/-- The previous ADOGT iterates coincide with `dogtZPrev` driven by
`adogtLiuMorseMatrix W T`. -/
theorem adogtZPrev_eq_dogtZPrev (k : ℕ) :
    adogtZPrev W T gx gy γ z0 k = dogtZPrev (adogtLiuMorseMatrix W T) gx gy γ z0 k :=
  (adogt_eq_dogt_all W T gx gy γ z0 k).2.1

/-- The ADOGT gradient-tracking iterates coincide with `dogtR` driven by
`adogtLiuMorseMatrix W T`. -/
theorem adogtR_eq_dogtR (k : ℕ) :
    adogtR W T gx gy γ z0 k = dogtR (adogtLiuMorseMatrix W T) gx gy γ z0 k :=
  (adogt_eq_dogt_all W T gx gy γ z0 k).2.2

section Conservation

variable {W T gx gy γ z0}

/-- Gradient-tracking average conservation for the protocol-level ADOGT iterates. -/
theorem nodeAvg_adogtR (hW : W.IsBalancedConsensus) (k : ℕ) :
    nodeAvg (adogtR W T gx gy γ z0 k) =
      nodeAvg (stackedGrad gx gy (adogtZ W T gx gy γ z0 k)) := by
  rw [adogtR_eq_dogtR, adogtZ_eq_dogtZ]
  exact nodeAvg_dogtR (isBalancedConsensus_adogtLiuMorseMatrix hW T) k

/-- Average iterate recursion for the protocol-level ADOGT iterates. -/
theorem nodeAvg_adogtZ_succ (hW : W.IsBalancedConsensus) (k : ℕ) :
    nodeAvg (adogtZ W T gx gy γ z0 (k + 1)) =
      nodeAvg (adogtZ W T gx gy γ z0 k) -
        γ • (2 • nodeAvg (stackedGrad gx gy (adogtZ W T gx gy γ z0 k)) -
          nodeAvg (stackedGrad gx gy (adogtZPrev W T gx gy γ z0 k))) := by
  rw [adogtZ_eq_dogtZ, adogtZ_eq_dogtZ, adogtZPrev_eq_dogtZPrev]
  exact nodeAvg_dogtZ_succ (isBalancedConsensus_adogtLiuMorseMatrix hW T) k

/-- Weighted squared consensus error of the protocol-level ADOGT iterates is controlled by the
Lyapunov potential of `adogtLiuMorseMatrix W T`. -/
theorem norm_adogtZ_cons_sq_le_dogtLyapunov [Nonempty ι] {μ L : ℝ}
    (hρM : spectralGapSq (adogtLiuMorseMatrix W T) < 1) (hμ : 0 < μ) (hγ : 0 < γ)
    (zStar : JointSpace E₁ E₂) (k : ℕ) :
    lyapC1 ι (adogtLiuMorseMatrix W T) μ L γ *
        ‖adogtZ W T gx gy γ z0 k - constVec (nodeAvg (adogtZ W T gx gy γ z0 k))‖ ^ 2 ≤
      dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar k := by
  rw [adogtZ_eq_dogtZ]
  exact norm_cons_sq_le_dogtLyapunov hρM hμ hγ z0 zStar k

/-- Full stacked iterate residual of protocol-level ADOGT iterates `adogtZ W T gx gy γ z0 k`
relative to `constVec zStar` is bounded by
`4 * (Fintype.card ι : ℝ) * dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar k`. -/
theorem norm_adogtZ_sub_constVec_sq_le_dogtLyapunov [Nonempty ι] {μ L : ℝ}
    {f : ι → E₁ → E₂ → ℝ} (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hρM : spectralGapSq (adogtLiuMorseMatrix W T) < 1) (hμ : 0 < μ) (hγ : 0 < γ)
    (hγL : γ * L ≤ 1 / 64) (zStar : JointSpace E₁ E₂) (k : ℕ) :
    ‖adogtZ W T gx gy γ z0 k - constVec zStar‖ ^ 2 ≤
      4 * (Fintype.card ι : ℝ) *
        dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar k := by
  rw [adogtZ_eq_dogtZ]
  exact norm_dogtZ_sub_constVec_sq_le_dogtLyapunov hLip hρM hμ hγ hγL z0 zStar k

end Conservation

end ADOGTRecursion

/-! ### 2. Spectral Contraction and Admissible Step-Size Bridges -/

section SpectralAndStepsizeBridges

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Constant-round squared spectral gap bound `spectralGapSq (adogtLiuMorseMatrix W T) ≤ 1 / 2`
for symmetric PSD balanced consensus matrices at `T ≥ 2 / √(1 - √(spectralGapSq W))`. -/
theorem spectralGapSq_adogtLiuMorseMatrix_le_half {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hPSD : W.PosSemidef) (hρ : spectralGapSq W < 1) {T : ℕ}
    (hT : 2 / Real.sqrt (1 - Real.sqrt (spectralGapSq W)) ≤ (T : ℝ)) :
    spectralGapSq (adogtLiuMorseMatrix W T) ≤ 1 / 2 := by
  rw [spectralGapSq_def, adogtLiuMorseMatrix_def, spectralGapSq_def]
  exact Matrix.l2OpNorm_sq_liuMorseMatrix_sub_completeConsensus_le_half hW hPSD
    (by rwa [← spectralGapSq_def]) (by rwa [← sqrt_spectralGapSq_eq])

/-- Target `1 / (16 * K)` squared spectral gap contraction for the Liu–Morse ADOGT matrix on
symmetric PSD balanced consensus matrices. -/
theorem spectralGapSq_adogtLiuMorseMatrix_le_div {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hPSD : W.PosSemidef) (hρ : spectralGapSq W < 1)
    {K : ℝ} (hK : 1 ≤ K) {T : ℕ}
    (hT1 : 2 / Real.sqrt (1 - Real.sqrt (spectralGapSq W)) ≤ (T : ℝ))
    (hT2 : Real.log (64 * K) / Real.sqrt (1 - Real.sqrt (spectralGapSq W)) ≤ (T : ℝ)) :
    spectralGapSq (adogtLiuMorseMatrix W T) ≤ 1 / (16 * K) := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hε : 0 < 1 / (16 * K) := by positivity
  have h4 : 4 / (1 / (16 * K)) = 64 * K := by field_simp [hK_pos.ne']; ring
  rw [spectralGapSq_def, adogtLiuMorseMatrix_def, spectralGapSq_def]
  exact Matrix.l2OpNorm_sq_liuMorseMatrix_sub_completeConsensus_le_of_eps hW hPSD
    (by rwa [← spectralGapSq_def]) hε (by rwa [← sqrt_spectralGapSq_eq])
    (by rwa [h4, ← sqrt_spectralGapSq_eq])

/-- Constant-round squared spectral gap bound `spectralGapSq (adogtChebyshevMatrix W T) ≤ 1 / 2`
for any symmetric balanced consensus matrix `W` (without requiring positive semidefiniteness). -/
theorem spectralGapSq_adogtChebyshevMatrix_le_half {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hSym : W.IsSymm) (hρ : spectralGapSq W < 1) {T : ℕ}
    (hT : Real.log (2 * Real.sqrt 2) / Real.sqrt (1 - Real.sqrt (spectralGapSq W)) ≤ (T : ℝ)) :
    spectralGapSq (adogtChebyshevMatrix W T) ≤ 1 / 2 := by
  rw [spectralGapSq_def, adogtChebyshevMatrix_def, sqrt_spectralGapSq_eq]
  exact Matrix.l2OpNorm_sq_chebyshevGossipMatrix_sub_completeConsensus_le_half hW hSym
    (by rwa [← spectralGapSq_def]) (by rwa [← sqrt_spectralGapSq_eq])

/-- Target `1 / (16 * K)` squared spectral gap contraction for the Chebyshev first-kind ADOGT
matrix on any symmetric balanced consensus matrix `W` (without positive semidefiniteness). -/
theorem spectralGapSq_adogtChebyshevMatrix_le_div {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (hSym : W.IsSymm) (hρ : spectralGapSq W < 1)
    {K : ℝ} (hK : 1 ≤ K) {T : ℕ}
    (hT : Real.log (64 * K) / (2 * Real.sqrt (1 - Real.sqrt (spectralGapSq W))) ≤ (T : ℝ)) :
    spectralGapSq (adogtChebyshevMatrix W T) ≤ 1 / (16 * K) := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hε : 0 < 1 / (16 * K) := by positivity
  have h4 : 4 / (1 / (16 * K)) = 64 * K := by field_simp [hK_pos.ne']; ring
  rw [spectralGapSq_def, adogtChebyshevMatrix_def, sqrt_spectralGapSq_eq]
  exact Matrix.l2OpNorm_sq_chebyshevGossipMatrix_sub_completeConsensus_le_of_eps hW hSym
    (by rwa [← spectralGapSq_def]) hε (by rwa [h4, ← sqrt_spectralGapSq_eq])

private lemma isValidDOGTStepsize_of_spectralGapSq_le_half_max {M : Matrix ι ι ℝ} {μ L γ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hρ : spectralGapSq M ≤ 1 / 2)
    (hγ : 0 < γ) (hγ_le : γ ≤ 1 / (512 * L * max 1 (L / μ) ^ ((1 : ℝ) / 3))) :
    IsValidDOGTStepsize M μ L γ := by
  set K := max 1 (L / μ)
  have hK1 : 1 ≤ K := le_max_left 1 (L / μ)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hK_ge : L / μ ≤ K := le_max_right 1 (L / μ)
  have hK13_ge : 1 ≤ K ^ ((1 : ℝ) / 3) := Real.one_le_rpow hK1 (by norm_num)
  have hK13_pos : 0 < K ^ ((1 : ℝ) / 3) := lt_of_lt_of_le zero_lt_one hK13_ge
  have hρ0 : 0 ≤ spectralGapSq M := spectralGapSq_nonneg M
  have hq : 1 / 2 ≤ 1 - spectralGapSq M := by linarith only [hρ]
  have hγL_K : γ * L ≤ 1 / (512 * K ^ ((1 : ℝ) / 3)) := by
    calc γ * L ≤ 1 / (512 * L * K ^ ((1 : ℝ) / 3)) * L := by gcongr
      _ = 1 / (512 * K ^ ((1 : ℝ) / 3)) := by field_simp [hL.ne', hK13_pos.ne']
  have hγL_512 : γ * L ≤ 1 / 512 :=
    hγL_K.trans (by calc 1 / (512 * K ^ ((1 : ℝ) / 3)) ≤ 1 / (512 * 1) := by gcongr
      _ = 1 / 512 := by norm_num)
  rw [isValidDOGTStepsize_iff]
  refine ⟨hγ, by linarith only [hγL_512], ?_, ?_⟩
  · have hsqrt_half : (1 / 512 : ℝ) * Real.sqrt (1 / 2) ≤ (1 / 2 : ℝ) ^ 2 / 144 :=
      le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num)
        (by norm_num)
    calc γ * L * Real.sqrt (spectralGapSq M) ≤ (1 / 512) * Real.sqrt (1 / 2) := by gcongr
      _ ≤ (1 / 2) ^ 2 / 144 := hsqrt_half
      _ ≤ (1 - spectralGapSq M) ^ 2 / 144 := by gcongr
  · have hK13_cube : (K ^ ((1 : ℝ) / 3)) ^ 3 = K := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hK_pos.le]; norm_num
    have hcube : (γ * L) ^ 3 ≤ 1 / (512 ^ 3 * K) := by
      calc (γ * L) ^ 3 ≤ (1 / (512 * K ^ ((1 : ℝ) / 3))) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hγL_K 3
        _ = 1 / (512 ^ 3 * (K ^ ((1 : ℝ) / 3)) ^ 3) := by ring
        _ = 1 / (512 ^ 3 * K) := by rw [hK13_cube]
    calc (γ * L) ^ 3 * (L / μ) * spectralGapSq M
        ≤ (1 / (512 ^ 3 * K)) * K * (1 / 2) := by gcongr
      _ = 1 / (2 * 512 ^ 3) := by field_simp [hK_pos.ne']
      _ ≤ (1 / 2) ^ 4 / 524288 := by norm_num
      _ ≤ (1 - spectralGapSq M) ^ 4 / 524288 := by gcongr

/-- Step-size admissibility bridge when `spectralGapSq M ≤ 1 / 2` and `μ ≤ L`: every positive
step size `γ ≤ 1 / (512 * L * (L / μ) ^ (1 / 3))` satisfies `IsValidDOGTStepsize M μ L γ`. -/
theorem isValidDOGTStepsize_of_spectralGapSq_le_half {M : Matrix ι ι ℝ} {μ L γ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : spectralGapSq M ≤ 1 / 2)
    (hγ : 0 < γ) (hγ_le : γ ≤ 1 / (512 * L * (L / μ) ^ ((1 : ℝ) / 3))) :
    IsValidDOGTStepsize M μ L γ := by
  have hmax : max 1 (L / μ) = L / μ := max_eq_right ((one_le_div hμ).mpr hμL)
  exact isValidDOGTStepsize_of_spectralGapSq_le_half_max hμ (lt_of_lt_of_le hμ hμL) hρ hγ
    (by rwa [hmax])

private lemma isValidDOGTStepsize_of_spectralGapSq_le_div_max {M : Matrix ι ι ℝ} {μ L γ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hρ : spectralGapSq M ≤ 1 / (16 * max 1 (L / μ)))
    (hγ : 0 < γ) (hγ_le : γ ≤ 1 / (64 * L)) :
    IsValidDOGTStepsize M μ L γ := by
  set K := max 1 (L / μ)
  have hK1 : 1 ≤ K := le_max_left 1 (L / μ)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hK_ge : L / μ ≤ K := le_max_right 1 (L / μ)
  have hρ0 : 0 ≤ spectralGapSq M := spectralGapSq_nonneg M
  have hρ16 : spectralGapSq M ≤ 1 / 16 :=
    hρ.trans (by calc 1 / (16 * K) ≤ 1 / (16 * 1) := by gcongr
      _ = 1 / 16 := by norm_num)
  have hq : 15 / 16 ≤ 1 - spectralGapSq M := by linarith only [hρ16]
  have hγL : γ * L ≤ 1 / 64 := by
    calc γ * L ≤ 1 / (64 * L) * L := by gcongr
      _ = 1 / 64 := by field_simp [hL.ne']
  rw [isValidDOGTStepsize_iff]
  refine ⟨hγ, hγL, ?_, ?_⟩
  · have hsqrt16 : Real.sqrt (spectralGapSq M) ≤ 1 / 4 := by
      calc Real.sqrt (spectralGapSq M) ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hρ16
        _ = Real.sqrt ((1 / 4 : ℝ) ^ 2) := by norm_num
        _ = 1 / 4 := Real.sqrt_sq (by norm_num)
    calc γ * L * Real.sqrt (spectralGapSq M) ≤ (1 / 64) * (1 / 4) := by gcongr
      _ ≤ (15 / 16) ^ 2 / 144 := by norm_num
      _ ≤ (1 - spectralGapSq M) ^ 2 / 144 := by gcongr
  · calc (γ * L) ^ 3 * (L / μ) * spectralGapSq M
        ≤ (1 / 64) ^ 3 * K * (1 / (16 * K)) := by gcongr
      _ = 1 / (64 ^ 3 * 16) := by field_simp [hK_pos.ne']
      _ ≤ (15 / 16) ^ 4 / 524288 := by norm_num
      _ ≤ (1 - spectralGapSq M) ^ 4 / 524288 := by gcongr

/-- Step-size admissibility bridge when `spectralGapSq M ≤ 1 / (16 * (L / μ))` and `μ ≤ L`:
every positive step size `γ ≤ 1 / (64 * L)` satisfies `IsValidDOGTStepsize M μ L γ`. -/
theorem isValidDOGTStepsize_of_spectralGapSq_le_div_kappa {M : Matrix ι ι ℝ} {μ L γ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : spectralGapSq M ≤ 1 / (16 * (L / μ)))
    (hγ : 0 < γ) (hγ_le : γ ≤ 1 / (64 * L)) :
    IsValidDOGTStepsize M μ L γ := by
  have hmax : max 1 (L / μ) = L / μ := max_eq_right ((one_le_div hμ).mpr hμL)
  exact isValidDOGTStepsize_of_spectralGapSq_le_div_max hμ (lt_of_lt_of_le hμ hμL)
    (by rwa [hmax]) hγ hγ_le

end SpectralAndStepsizeBridges

/-! ### 3. Repaired Linear Convergence and Communication Complexity of ADOGT -/

section RepairedTheoremTwo

private lemma dogtLyapunov_eq_zero_of_subsingleton {ι E₁ E₂ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [Subsingleton (JointSpace E₁ E₂)]
    (W : Matrix ι ι ℝ) (gx : ι → E₁ → E₂ → E₁) (gy : ι → E₁ → E₂ → E₂)
    (μ L γ : ℝ) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂)
    (zStar : JointSpace E₁ E₂) (k : ℕ) :
    dogtLyapunov W gx gy μ L γ z0 zStar k = 0 := by
  have h0 : ∀ u : JointSpace E₁ E₂, ‖u‖ = 0 := fun u ↦ by rw [Subsingleton.elim u 0, norm_zero]
  have h1 : ∀ X : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂, ‖X‖ = 0 := fun X ↦ by
    have hX : X = 0 := by ext i; exact Subsingleton.elim _ _
    rw [hX, norm_zero]
  rw [dogtLyapunov_def]; simp [h0, h1]

private lemma nat_ceil_mul_le_of_nonneg {a x : ℝ} (ha : 0 ≤ a) :
    (⌈a * x⌉₊ : ℝ) ≤ a * max 0 x + 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos ha hx), Nat.cast_zero,
      max_eq_left hx, mul_zero]; norm_num
  · rw [max_eq_right hx.le]; exact (Nat.ceil_lt_add_one (mul_nonneg ha hx.le)).le

private lemma cast_mul_le_of_le {K T : ℕ} {A B : ℝ} (hK : (K : ℝ) ≤ A) (hT : (T : ℝ) ≤ B) :
    (K * T : ℝ) ≤ A * B :=
  mul_le_mul hK hT (Nat.cast_nonneg T) ((Nat.cast_nonneg K).trans hK)

variable {ι E₁ E₂ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

private lemma rem_iter_complexity_of_inv_rate_le {μ L γ ε C : ℝ} {M : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hM : M.IsBalancedConsensus) (hρM : spectralGapSq M < 1)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hstep : IsValidDOGTStepsize M μ L γ) (hε : 0 < ε)
    (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (hrate : 1 / dogtContractionRate M μ γ ≤ C) :
    dogtLyapunov M gx gy μ L γ z0 zStar
      ⌈C * Real.log (dogtLyapunov M gx gy μ L γ z0 zStar 0 / ε)⌉₊ ≤ ε := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hα_pos := dogtContractionRate_pos hρM (hSC i₀).pos (isValidDOGTStepsize_iff.mp hstep).1
  refine rem_iter_complexity_dogt hSC hLip hM hρM hzStar hstep hε z0 _ ?_
  by_cases hlog : 0 ≤ Real.log (dogtLyapunov M gx gy μ L γ z0 zStar 0 / ε)
  · calc Real.log (dogtLyapunov M gx gy μ L γ z0 zStar 0 / ε) / dogtContractionRate M μ γ
        = (1 / dogtContractionRate M μ γ) *
            Real.log (dogtLyapunov M gx gy μ L γ z0 zStar 0 / ε) := by ring
      _ ≤ C * Real.log (dogtLyapunov M gx gy μ L γ z0 zStar 0 / ε) :=
          mul_le_mul_of_nonneg_right hrate hlog
      _ ≤ _ := Nat.le_ceil _
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hlog) hα_pos.le).trans (Nat.cast_nonneg _)

private lemma dogt_complexity_of_spectralGapSq_le_half {μ L ε B : ℝ} {M : Matrix ι ι ℝ} {T : ℕ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hM : M.IsBalancedConsensus) (hρM : spectralGapSq M ≤ 1 / 2)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hε : 0 < ε) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (hT : (T : ℝ) ≤ B + 1) :
    let γ := 1 / (512 * L * max 1 (L / μ) ^ ((1 : ℝ) / 3))
    let Ψ₀ := dogtLyapunov M gx gy μ L γ z0 zStar 0
    let K := ⌈(2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) * Real.log (Ψ₀ / ε)⌉₊
    (∀ k : ℕ, dogtLyapunov M gx gy μ L γ z0 zStar k ≤
        (1 - dogtContractionRate M μ γ) ^ k * Ψ₀) ∧
      dogtLyapunov M gx gy μ L γ z0 zStar K ≤ ε ∧
      (K * T : ℝ) ≤ ((2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) *
        max 0 (Real.log (Ψ₀ / ε)) + 1) * (B + 1) := by
  dsimp only
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hμ : 0 < μ := (hSC i₀).pos
  have hL : 0 < L := (hLip i₀).pos
  have hρM_lt : spectralGapSq M < 1 := by linarith only [hρM]
  set κ' := max 1 (L / μ)
  have hκ'_pos : 0 < κ' := lt_of_lt_of_le zero_lt_one (le_max_left 1 (L / μ))
  have hκ'13_pos : 0 < κ' ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hκ'_pos _
  set γ := 1 / (512 * L * κ' ^ ((1 : ℝ) / 3))
  have hγ_pos : 0 < γ := by positivity
  have hstep : IsValidDOGTStepsize M μ L γ :=
    isValidDOGTStepsize_of_spectralGapSq_le_half_max hμ hL hρM hγ_pos le_rfl
  refine ⟨fun k ↦ thm_dogt hSC hLip hM hρM_lt hzStar hstep z0 k, ?_, ?_⟩
  · by_cases hsub : Subsingleton (JointSpace E₁ E₂)
    · rw [dogtLyapunov_eq_zero_of_subsingleton]; exact hε.le
    · have : Nontrivial (JointSpace E₁ E₂) := not_subsingleton_iff_nontrivial.mp hsub
      have hmax : κ' = L / μ :=
        max_eq_right ((one_le_div hμ).mpr (mu_le_L_of_nontrivial (hSC i₀) (hLip i₀)))
      have hκ_pos : 0 < L / μ := div_pos hL hμ
      have hκ13_pos : 0 < (L / μ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hκ_pos _
      have hκ43 : (L / μ) ^ ((4 : ℝ) / 3) = (L / μ) * (L / μ) ^ ((1 : ℝ) / 3) := by
        conv_lhs => rw [show ((4 : ℝ) / 3) = 1 + (1 : ℝ) / 3 by norm_num]
        rw [Real.rpow_add hκ_pos, Real.rpow_one]
      have hrate_inv : 1 / dogtContractionRate M μ γ ≤
          2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16 := by
        have h1 := one_div_dogtContractionRate_le hρM_lt hμ hγ_pos
        have hterm1 : 4 / (3 * γ * μ) = 2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) := by
          dsimp only [γ]; rw [hmax, hκ43]; field_simp [hL.ne', hμ.ne', hκ13_pos.ne']; ring
        have hterm2 : 8 / (1 - spectralGapSq M) ≤ 16 := by
          have hq : 1 / 2 ≤ 1 - spectralGapSq M := by linarith only [hρM]
          calc 8 / (1 - spectralGapSq M) ≤ 8 / (1 / 2) := by gcongr
            _ = 16 := by norm_num
        linarith only [h1, hterm1, hterm2]
      exact rem_iter_complexity_of_inv_rate_le hSC hLip hM hρM_lt hzStar hstep hε z0 hrate_inv
  · have hcoeff : 0 ≤ 2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16 := by
      have : 0 ≤ (L / μ) ^ ((4 : ℝ) / 3) := Real.rpow_nonneg (div_nonneg hL.le hμ.le) _
      positivity
    exact cast_mul_le_of_le (nat_ceil_mul_le_of_nonneg hcoeff) hT

private lemma dogt_complexity_of_spectralGapSq_le_div_kappa {μ L ε B : ℝ} {M : Matrix ι ι ℝ}
    {T : ℕ} {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hM : M.IsBalancedConsensus) (hρM : spectralGapSq M ≤ 1 / (16 * max 1 (L / μ)))
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hε : 0 < ε) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) (hT : (T : ℝ) ≤ B + 1) :
    let γ := 1 / (64 * L)
    let Ψ₀ := dogtLyapunov M gx gy μ L γ z0 zStar 0
    let K := ⌈(256 / 3 * (L / μ) + 128 / 15) * Real.log (Ψ₀ / ε)⌉₊
    min (3 * μ / (256 * L)) (15 / 128) ≤ dogtContractionRate M μ γ ∧
      (∀ k : ℕ, dogtLyapunov M gx gy μ L γ z0 zStar k ≤
        (1 - dogtContractionRate M μ γ) ^ k * Ψ₀) ∧
      dogtLyapunov M gx gy μ L γ z0 zStar K ≤ ε ∧
      (K * T : ℝ) ≤
        ((256 / 3 * (L / μ) + 128 / 15) * max 0 (Real.log (Ψ₀ / ε)) + 1) * (B + 1) := by
  dsimp only
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hμ : 0 < μ := (hSC i₀).pos
  have hL : 0 < L := (hLip i₀).pos
  have hK1 : 1 ≤ max 1 (L / μ) := le_max_left 1 (L / μ)
  have hρ16 : spectralGapSq M ≤ 1 / 16 :=
    hρM.trans (by calc 1 / (16 * max 1 (L / μ)) ≤ 1 / (16 * 1) := by gcongr
      _ = 1 / 16 := by norm_num)
  have hρM_lt : spectralGapSq M < 1 := by linarith only [hρ16]
  set γ := 1 / (64 * L)
  have hγ_pos : 0 < γ := by positivity
  have hstep : IsValidDOGTStepsize M μ L γ :=
    isValidDOGTStepsize_of_spectralGapSq_le_div_max hμ hL hρM hγ_pos le_rfl
  refine ⟨?_, fun k ↦ thm_dogt hSC hLip hM hρM_lt hzStar hstep z0 k, ?_, ?_⟩
  · rw [dogtContractionRate_def]
    have hleft : 3 * γ * μ / 4 = 3 * μ / (256 * L) := by
      dsimp only [γ]; field_simp [hL.ne']; ring
    rw [hleft]; exact min_le_min le_rfl (by linarith only [hρ16])
  · have hrate_inv : 1 / dogtContractionRate M μ γ ≤ 256 / 3 * (L / μ) + 128 / 15 := by
      have h1 := one_div_dogtContractionRate_le hρM_lt hμ hγ_pos
      have hterm1 : 4 / (3 * γ * μ) = 256 / 3 * (L / μ) := by
        dsimp only [γ]; field_simp [hL.ne', hμ.ne']; ring
      have hterm2 : 8 / (1 - spectralGapSq M) ≤ 128 / 15 := by
        have hq : 15 / 16 ≤ 1 - spectralGapSq M := by linarith only [hρ16]
        calc 8 / (1 - spectralGapSq M) ≤ 8 / (15 / 16) := by gcongr
          _ = 128 / 15 := by norm_num
      linarith only [h1, hterm1, hterm2]
    exact rem_iter_complexity_of_inv_rate_le hSC hLip hM hρM_lt hzStar hstep hε z0 hrate_inv
  · exact cast_mul_le_of_le (nat_ceil_mul_le_of_nonneg (by positivity)) hT

/-- Repaired ADOGT convergence theorem for symmetric PSD balanced consensus matrices under
constant inner gossip rounds `T = ⌈2 / √(1 - √(spectralGapSq W))⌉₊`, achieving linear contraction,
`O(κ ^ (4 / 3) * log (Ψ₀ / ε))` outer iterations, and
`O(κ ^ (4 / 3) * log (Ψ₀ / ε) / √(1 - √(spectralGapSq W)))` total communication rounds. -/
theorem thm_acc_dogt_liuMorse_constT {μ L ε : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) (hPSD : W.PosSemidef) (hρ : spectralGapSq W < 1)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hε : 0 < ε) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) :
    let T := ⌈2 / Real.sqrt (1 - Real.sqrt (spectralGapSq W))⌉₊
    let γ := 1 / (512 * L * max 1 (L / μ) ^ ((1 : ℝ) / 3))
    let Ψ₀ := dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar 0
    let K := ⌈(2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) * Real.log (Ψ₀ / ε)⌉₊
    (∀ k : ℕ, dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar k ≤
        (1 - dogtContractionRate (adogtLiuMorseMatrix W T) μ γ) ^ k * Ψ₀) ∧
      dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar K ≤ ε ∧
      (K * T : ℝ) ≤
        ((2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) * max 0 (Real.log (Ψ₀ / ε)) + 1) *
          (2 / Real.sqrt (1 - Real.sqrt (spectralGapSq W)) + 1) := by
  set B := 2 / Real.sqrt (1 - Real.sqrt (spectralGapSq W))
  have hs_pos : 0 < Real.sqrt (1 - Real.sqrt (spectralGapSq W)) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (sqrt_spectralGapSq_lt_one hρ))
  exact dogt_complexity_of_spectralGapSq_le_half hSC hLip
    (isBalancedConsensus_adogtLiuMorseMatrix hW ⌈B⌉₊)
    (spectralGapSq_adogtLiuMorseMatrix_le_half hW hPSD hρ (Nat.le_ceil B))
    hzStar hε z0 (Nat.ceil_lt_add_one (by positivity : 0 ≤ B)).le

/-- Repaired ADOGT convergence theorem for symmetric PSD balanced consensus matrices with
`O(log κ / √(1 - √(spectralGapSq W)))` inner Liu–Morse rounds, recovering the optimal
`O(κ * log (Ψ₀ / ε))` outer iteration complexity and
`O(κ * log κ * log (Ψ₀ / ε) / √(1 - √(spectralGapSq W)))` communication complexity. -/
theorem thm_acc_dogt_liuMorse_logKappa {μ L ε : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) (hPSD : W.PosSemidef) (hρ : spectralGapSq W < 1)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hε : 0 < ε) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) :
    let T := ⌈max 2 (Real.log (64 * max 1 (L / μ))) /
        Real.sqrt (1 - Real.sqrt (spectralGapSq W))⌉₊
    let γ := 1 / (64 * L)
    let Ψ₀ := dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar 0
    let K := ⌈(256 / 3 * (L / μ) + 128 / 15) * Real.log (Ψ₀ / ε)⌉₊
    min (3 * μ / (256 * L)) (15 / 128) ≤ dogtContractionRate (adogtLiuMorseMatrix W T) μ γ ∧
      (∀ k : ℕ, dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar k ≤
        (1 - dogtContractionRate (adogtLiuMorseMatrix W T) μ γ) ^ k * Ψ₀) ∧
      dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar K ≤ ε ∧
      (K * T : ℝ) ≤
        ((256 / 3 * (L / μ) + 128 / 15) * max 0 (Real.log (Ψ₀ / ε)) + 1) *
          (max 2 (Real.log (64 * max 1 (L / μ))) /
            Real.sqrt (1 - Real.sqrt (spectralGapSq W)) + 1) := by
  set s := Real.sqrt (1 - Real.sqrt (spectralGapSq W))
  set B := max 2 (Real.log (64 * max 1 (L / μ))) / s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr (sqrt_spectralGapSq_lt_one hρ))
  have hB_nn : 0 ≤ B := div_nonneg (le_trans (by norm_num) (le_max_left 2 _)) hs_pos.le
  have hT1 : 2 / s ≤ (⌈B⌉₊ : ℝ) :=
    (div_le_div_of_nonneg_right (le_max_left 2 _) hs_pos.le).trans (Nat.le_ceil B)
  have hT2 : Real.log (64 * max 1 (L / μ)) / s ≤ (⌈B⌉₊ : ℝ) :=
    (div_le_div_of_nonneg_right (le_max_right 2 _) hs_pos.le).trans (Nat.le_ceil B)
  exact dogt_complexity_of_spectralGapSq_le_div_kappa hSC hLip
    (isBalancedConsensus_adogtLiuMorseMatrix hW ⌈B⌉₊)
    (spectralGapSq_adogtLiuMorseMatrix_le_div hW hPSD hρ (le_max_left 1 (L / μ)) hT1 hT2)
    hzStar hε z0 (Nat.ceil_lt_add_one hB_nn).le

/-- Repaired ADOGT convergence theorem for arbitrary symmetric balanced consensus matrices
(without positive semidefiniteness) using constant-round Chebyshev first-kind accelerated gossip
`T = ⌈log (2 * √2) / √(1 - √(spectralGapSq W))⌉₊`. -/
theorem thm_acc_dogt_chebyshev_constT {μ L ε : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) (hSym : W.IsSymm) (hρ : spectralGapSq W < 1)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hε : 0 < ε) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) :
    let T := ⌈Real.log (2 * Real.sqrt 2) / Real.sqrt (1 - Real.sqrt (spectralGapSq W))⌉₊
    let γ := 1 / (512 * L * max 1 (L / μ) ^ ((1 : ℝ) / 3))
    let Ψ₀ := dogtLyapunov (adogtChebyshevMatrix W T) gx gy μ L γ z0 zStar 0
    let K := ⌈(2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) * Real.log (Ψ₀ / ε)⌉₊
    (∀ k : ℕ, dogtLyapunov (adogtChebyshevMatrix W T) gx gy μ L γ z0 zStar k ≤
        (1 - dogtContractionRate (adogtChebyshevMatrix W T) μ γ) ^ k * Ψ₀) ∧
      dogtLyapunov (adogtChebyshevMatrix W T) gx gy μ L γ z0 zStar K ≤ ε ∧
      (K * T : ℝ) ≤
        ((2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) * max 0 (Real.log (Ψ₀ / ε)) + 1) *
          (Real.log (2 * Real.sqrt 2) / Real.sqrt (1 - Real.sqrt (spectralGapSq W)) + 1) := by
  set B := Real.log (2 * Real.sqrt 2) / Real.sqrt (1 - Real.sqrt (spectralGapSq W))
  have hs_pos : 0 < Real.sqrt (1 - Real.sqrt (spectralGapSq W)) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (sqrt_spectralGapSq_lt_one hρ))
  have hlog_nn : 0 ≤ Real.log (2 * Real.sqrt 2) := by
    refine Real.log_nonneg ?_
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith only [hsqrt2]
  exact dogt_complexity_of_spectralGapSq_le_half hSC hLip
    (isBalancedConsensus_adogtChebyshevMatrix hW hρ ⌈B⌉₊)
    (spectralGapSq_adogtChebyshevMatrix_le_half hW hSym hρ (Nat.le_ceil B))
    hzStar hε z0 (Nat.ceil_lt_add_one (div_nonneg hlog_nn hs_pos.le)).le

/-- Repaired ADOGT convergence theorem for arbitrary symmetric balanced consensus matrices
(without positive semidefiniteness) using Chebyshev first-kind accelerated gossip with
`T = ⌈log (64 * max 1 (L / μ)) / (2 * √(1 - √(spectralGapSq W)))⌉₊`, recovering the optimal
`O(κ * log (Ψ₀ / ε))` outer iteration complexity. -/
theorem thm_acc_dogt_chebyshev_logKappa {μ L ε : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : W.IsBalancedConsensus) (hSym : W.IsSymm) (hρ : spectralGapSq W < 1)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hε : 0 < ε) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) :
    let T := ⌈Real.log (64 * max 1 (L / μ)) /
        (2 * Real.sqrt (1 - Real.sqrt (spectralGapSq W)))⌉₊
    let γ := 1 / (64 * L)
    let Ψ₀ := dogtLyapunov (adogtChebyshevMatrix W T) gx gy μ L γ z0 zStar 0
    let K := ⌈(256 / 3 * (L / μ) + 128 / 15) * Real.log (Ψ₀ / ε)⌉₊
    min (3 * μ / (256 * L)) (15 / 128) ≤ dogtContractionRate (adogtChebyshevMatrix W T) μ γ ∧
      (∀ k : ℕ, dogtLyapunov (adogtChebyshevMatrix W T) gx gy μ L γ z0 zStar k ≤
        (1 - dogtContractionRate (adogtChebyshevMatrix W T) μ γ) ^ k * Ψ₀) ∧
      dogtLyapunov (adogtChebyshevMatrix W T) gx gy μ L γ z0 zStar K ≤ ε ∧
      (K * T : ℝ) ≤
        ((256 / 3 * (L / μ) + 128 / 15) * max 0 (Real.log (Ψ₀ / ε)) + 1) *
          (Real.log (64 * max 1 (L / μ)) /
            (2 * Real.sqrt (1 - Real.sqrt (spectralGapSq W))) + 1) := by
  set B := Real.log (64 * max 1 (L / μ)) / (2 * Real.sqrt (1 - Real.sqrt (spectralGapSq W)))
  have hs_pos : 0 < Real.sqrt (1 - Real.sqrt (spectralGapSq W)) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (sqrt_spectralGapSq_lt_one hρ))
  have hlog_nn : 0 ≤ Real.log (64 * max 1 (L / μ)) :=
    Real.log_nonneg (by linarith only [le_max_left 1 (L / μ)])
  exact dogt_complexity_of_spectralGapSq_le_div_kappa hSC hLip
    (isBalancedConsensus_adogtChebyshevMatrix hW hρ ⌈B⌉₊)
    (spectralGapSq_adogtChebyshevMatrix_le_div hW hSym hρ (le_max_left 1 (L / μ)) (Nat.le_ceil B))
    hzStar hε z0 (Nat.ceil_lt_add_one (div_nonneg hlog_nn (by positivity))).le

/-- Specialization of `thm_acc_dogt_liuMorse_logKappa` to PSD doubly stochastic mixing matrices
satisfying `HasConsensusGap W`. -/
theorem thm_acc_dogt_liuMorse_logKappa_of_hasConsensusGap {μ L ε : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : HasConsensusGap W) (hPSD : W.PosSemidef)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hε : 0 < ε) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) :
    let T := ⌈max 2 (Real.log (64 * max 1 (L / μ))) /
        Real.sqrt (1 - Real.sqrt (spectralGapSq W))⌉₊
    let γ := 1 / (64 * L)
    let Ψ₀ := dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar 0
    let K := ⌈(256 / 3 * (L / μ) + 128 / 15) * Real.log (Ψ₀ / ε)⌉₊
    min (3 * μ / (256 * L)) (15 / 128) ≤ dogtContractionRate (adogtLiuMorseMatrix W T) μ γ ∧
      (∀ k : ℕ, dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar k ≤
        (1 - dogtContractionRate (adogtLiuMorseMatrix W T) μ γ) ^ k * Ψ₀) ∧
      dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar K ≤ ε ∧
      (K * T : ℝ) ≤
        ((256 / 3 * (L / μ) + 128 / 15) * max 0 (Real.log (Ψ₀ / ε)) + 1) *
          (max 2 (Real.log (64 * max 1 (L / μ))) /
            Real.sqrt (1 - Real.sqrt (spectralGapSq W)) + 1) :=
  thm_acc_dogt_liuMorse_logKappa hSC hLip hW.isBalancedConsensus hPSD hW.spectralGapSq_lt_one
    hzStar hε z0

/-- Specialization of `thm_acc_dogt_chebyshev_logKappa` to symmetric doubly stochastic mixing
matrices satisfying `HasConsensusGap W`. -/
theorem thm_acc_dogt_chebyshev_logKappa_of_hasConsensusGap {μ L ε : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : HasConsensusGap W) (hSym : W.IsSymm)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hε : 0 < ε) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) :
    let T := ⌈Real.log (64 * max 1 (L / μ)) /
        (2 * Real.sqrt (1 - Real.sqrt (spectralGapSq W)))⌉₊
    let γ := 1 / (64 * L)
    let Ψ₀ := dogtLyapunov (adogtChebyshevMatrix W T) gx gy μ L γ z0 zStar 0
    let K := ⌈(256 / 3 * (L / μ) + 128 / 15) * Real.log (Ψ₀ / ε)⌉₊
    min (3 * μ / (256 * L)) (15 / 128) ≤ dogtContractionRate (adogtChebyshevMatrix W T) μ γ ∧
      (∀ k : ℕ, dogtLyapunov (adogtChebyshevMatrix W T) gx gy μ L γ z0 zStar k ≤
        (1 - dogtContractionRate (adogtChebyshevMatrix W T) μ γ) ^ k * Ψ₀) ∧
      dogtLyapunov (adogtChebyshevMatrix W T) gx gy μ L γ z0 zStar K ≤ ε ∧
      (K * T : ℝ) ≤
        ((256 / 3 * (L / μ) + 128 / 15) * max 0 (Real.log (Ψ₀ / ε)) + 1) *
          (Real.log (64 * max 1 (L / μ)) /
            (2 * Real.sqrt (1 - Real.sqrt (spectralGapSq W))) + 1) :=
  thm_acc_dogt_chebyshev_logKappa hSC hLip hW.isBalancedConsensus hSym hW.spectralGapSq_lt_one
    hzStar hε z0

/-- Specialization of `thm_acc_dogt_liuMorse_constT` to PSD doubly stochastic mixing matrices
satisfying `HasConsensusGap W`. -/
theorem thm_acc_dogt_liuMorse_constT_of_hasConsensusGap {μ L ε : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : HasConsensusGap W) (hPSD : W.PosSemidef)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hε : 0 < ε) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) :
    let T := ⌈2 / Real.sqrt (1 - Real.sqrt (spectralGapSq W))⌉₊
    let γ := 1 / (512 * L * max 1 (L / μ) ^ ((1 : ℝ) / 3))
    let Ψ₀ := dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar 0
    let K := ⌈(2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) * Real.log (Ψ₀ / ε)⌉₊
    (∀ k : ℕ, dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar k ≤
        (1 - dogtContractionRate (adogtLiuMorseMatrix W T) μ γ) ^ k * Ψ₀) ∧
      dogtLyapunov (adogtLiuMorseMatrix W T) gx gy μ L γ z0 zStar K ≤ ε ∧
      (K * T : ℝ) ≤
        ((2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) * max 0 (Real.log (Ψ₀ / ε)) + 1) *
          (2 / Real.sqrt (1 - Real.sqrt (spectralGapSq W)) + 1) :=
  thm_acc_dogt_liuMorse_constT hSC hLip hW.isBalancedConsensus hPSD hW.spectralGapSq_lt_one
    hzStar hε z0

/-- Specialization of `thm_acc_dogt_chebyshev_constT` to symmetric doubly stochastic mixing
matrices satisfying `HasConsensusGap W`. -/
theorem thm_acc_dogt_chebyshev_constT_of_hasConsensusGap {μ L ε : ℝ} {W : Matrix ι ι ℝ}
    {f : ι → E₁ → E₂ → ℝ} {gx : ι → E₁ → E₂ → E₁} {gy : ι → E₁ → E₂ → E₂}
    (hSC : ∀ i, IsStronglyConvexConcave μ (f i))
    (hLip : ∀ i, HasJointLipschitzGrad L (f i) (gx i) (gy i))
    (hW : HasConsensusGap W) (hSym : W.IsSymm)
    {zStar : JointSpace E₁ E₂} (hzStar : avgSaddleGrad gx gy zStar = 0)
    (hε : 0 < ε) (z0 : PiLp 2 fun _ : ι ↦ JointSpace E₁ E₂) :
    let T := ⌈Real.log (2 * Real.sqrt 2) / Real.sqrt (1 - Real.sqrt (spectralGapSq W))⌉₊
    let γ := 1 / (512 * L * max 1 (L / μ) ^ ((1 : ℝ) / 3))
    let Ψ₀ := dogtLyapunov (adogtChebyshevMatrix W T) gx gy μ L γ z0 zStar 0
    let K := ⌈(2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) * Real.log (Ψ₀ / ε)⌉₊
    (∀ k : ℕ, dogtLyapunov (adogtChebyshevMatrix W T) gx gy μ L γ z0 zStar k ≤
        (1 - dogtContractionRate (adogtChebyshevMatrix W T) μ γ) ^ k * Ψ₀) ∧
      dogtLyapunov (adogtChebyshevMatrix W T) gx gy μ L γ z0 zStar K ≤ ε ∧
      (K * T : ℝ) ≤
        ((2048 / 3 * (L / μ) ^ ((4 : ℝ) / 3) + 16) * max 0 (Real.log (Ψ₀ / ε)) + 1) *
          (Real.log (2 * Real.sqrt 2) / Real.sqrt (1 - Real.sqrt (spectralGapSq W)) + 1) :=
  thm_acc_dogt_chebyshev_constT hSC hLip hW.isBalancedConsensus hSym hW.spectralGapSq_lt_one
    hzStar hε z0

end RepairedTheoremTwo

end Papers.arxiv_2508_21431

end
