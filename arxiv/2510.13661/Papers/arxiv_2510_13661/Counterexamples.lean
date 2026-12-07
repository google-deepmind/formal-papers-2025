module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Information-Theoretic Security via Euclidean
   Geometry", arXiv:2510.13661 (v2), https://arxiv.org/abs/2510.13661. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2510_13661.BinaryWiretapChannel

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Concrete Wiretap Channel Counterexamples and Interior-Regime Witness

Explicit finite-alphabet discrete memoryless wiretap channel (DM-WTC) instances accompanying
Emmanouil M. Athanasakos, Nicholas Kalouptsidis, and Hariprasad Manjunath, *Local
Information-Theoretic Security via Euclidean Geometry* (`arXiv:2510.13661v2`), under standard Lean
axioms:

1. **BSWC `max` vs. `min` counterexample**: on `Bool` with uniform input, $\mathrm{BSC}(1/10)$,
   $\mathrm{BSC}(1/4)$, $R = 1/2$, and $\Theta = 1/20$, all standing positivity,
   positive-definiteness, and strict feasibility hypotheses hold while $C_{\mathrm{SIC}} = 16/125$
   disagrees with both the bounded LP supremum $8/25$ and $\max(C_R, C_\Theta) = 8/25$.
2. **Non-commuting 3-symbol counterexample**: on `Fin 3` with uniform input and symmetric doubly
   stochastic channels `ncBobChannel` and `ncEveChannel`, $V \Lambda \neq \Lambda V$,
   $\Lambda \succ_{\mathcal{S}^{\perp}} 0$, strict spectral feasibility holds at $R = 1,
   \Theta = 421/3136$, and for *every* $\Lambda$-orthonormal generalized eigenbasis of
   $(V, \Lambda)$ on $\mathcal{S}^{\perp}$ the point $(49/304, 0)$ is bounded-LP feasible yet
   violates the dual SDP LMI, giving $\mathrm{lpMinOpt} \le 49/304 < 169/784 \le C_{\mathrm{SIC}}$.
3. **Commuting 3-symbol interior-regime witness**: on `Fin 3` with commuting channels
   `commBobChannel` and `commEveChannel`, $\mathcal{V}_{\mathrm{inter}} = \{(7/48, 5/3)\}$ strictly
   attains $C_{\mathrm{SIC}} = 17/48 < 1/2 = \min(\lambda_{\max}^{\perp}(V) R,
   \eta_{\mathrm{loc}}^{\mathrm{sec}} \Theta)$ at $R = 1, \Theta = 1/8$.

## Main declarations

- **Part 1**: `bswcBobChannel`, `bswcEveChannel`, `bswc_standing_hypotheses`,
  `bswc_maxEig_and_feasibility_ineq`, `bswc_approxLocalSecrecyCapacity_eq`,
  `bswc_max_boundedLP_ne_approxLocalSecrecyCapacity`, `bswc_max_boundedLP_ne_for_any_genEigenBasis`,
  `bswc_max_regimes_ne_approxLocalSecrecyCapacity`.
- **Part 2**: `ncBobChannel`, `ncEveChannel`, `ncGenEigVal`, `ncGenEigVec`,
  `nc_channels_marginals_and_noncommute`, `nc_genEigenBasis_properties`, `nc_isPosDefOnPerturb_eve`,
  `nc_maxEig_and_feasibility_ineq`, `nc_diagLP_not_sdpDualFeasible`,
  `nc_diagLP_basis_independent_and_capacity_gap`.
- **Part 3**: `commPerturbBasis`, `commBobChannel`, `commEveChannel`,
  `comm_channels_hypotheses_and_eigenbasis`, `comm_lpInterVertices_eq_singleton`,
  `comm_interior_regime_strict_witness`.

## Source correspondence

- Section V-C Theorem 8 (`thm:general_lp_for_multipliers`, `eq:lp_general_obj_final_v3`) and Lemma 9
  (`thm:lp_feasibility_condition_final_v2`, `ath_SIC_EIT_v12.tex:837-865`), Section V-D Theorem 10
  (`thm_c_lic_regimes`, `eq:clic_max_over_regimes_v2`, `ath_SIC_EIT_v12.tex:876-899`), Section V-E
  Theorem 11 (`thm:commuting_matrices_unified`, `ath_SIC_EIT_v12.tex:903-928`), Section VI-B
  Figures 6–7 (`fig:clic_bswc_regimes_final`, `fig:BSWC_KKT_Verification_final_sec6_full`,
  `ath_SIC_EIT_v12.tex:1004-1038`), and Appendices E and G (`ath_SIC_EIT_v12.tex:1488-1521`,
  `1585-1652`).

## Formalization notes

See `Papers/arxiv_2510_13661/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
regarding (1) minimization vs. maximization in Section V-C Theorem 8
(`thm:general_lp_for_multipliers`, `eq:lp_general_obj_final_v3`) and Section V-D Theorem 10
(`thm_c_lic_regimes`, `eq:clic_max_over_regimes_v2`), and (2) non-equivalence of the dual SDP LMI
and generalized-eigenvector diagonal LP constraints when $V \Lambda \neq \Lambda V$ (Section V-C
Theorem 8 and Appendix E, `ath_SIC_EIT_v12.tex:1506-1518`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace
open InformationTheory Matrix Set

namespace Papers.arxiv_2510_13661

/-! ### Shared Private Helpers -/

section PrivateHelpers

private lemma toReal_uniformFintype_fin3 (x : Fin 3) :
    (PMF.uniformFintype (Fin 3) x).toReal = 1 / 3 := by
  rw [PMF.uniformFintype_apply, Fintype.card_fin]; norm_num

private lemma sqrt_two_inv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma sqrt_six_inv_sq : ((Real.sqrt 6)⁻¹) ^ 2 = 1 / 6 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num

private lemma sup_fin2_eq (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma symm_fin3_dtm_props {W : DiscreteChannel (Fin 3) (Fin 3)}
    (hsymm : ∀ x y, W x y = W y x) :
    (∀ y, (channelOutputPMF (PMF.uniformFintype (Fin 3)) W y).toReal = 1 / 3) ∧
      dtm (PMF.uniformFintype (Fin 3)) W = Matrix.of (fun y x ↦ (W x y).toReal) ∧
      dtmGram (PMF.uniformFintype (Fin 3)) W =
        Matrix.of (fun y x ↦ (W x y).toReal) * Matrix.of (fun y x ↦ (W x y).toReal) := by
  have hout : ∀ y, (channelOutputPMF (PMF.uniformFintype (Fin 3)) W y).toReal = 1 / 3 := fun y ↦ by
    rw [toReal_channelOutputPMF_apply]
    have htr : ∀ x, (W x y).toReal = (W y x).toReal := fun x ↦ by rw [hsymm x y]
    simp_rw [toReal_uniformFintype_fin3, htr, ← Finset.mul_sum, (W y).sum_toReal_eq_one, mul_one]
  have hdtm : dtm (PMF.uniformFintype (Fin 3)) W = Matrix.of (fun y x ↦ (W x y).toReal) := by
    ext y x; rw [dtm_apply, hout y, toReal_uniformFintype_fin3, Matrix.of_apply]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)).ne']
  refine ⟨hout, hdtm, ?_⟩
  rw [dtmGram_def, hdtm]; congr 1; ext i j
  rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, hsymm i j]

private lemma ofReal_sum_fin3_eq_one {f : Fin 3 → ℝ} (hf0 : 0 ≤ f 0) (hf1 : 0 ≤ f 1)
    (hf2 : 0 ≤ f 2) (hsum : f 0 + f 1 + f 2 = 1) :
    (∑ y : Fin 3, ENNReal.ofReal (f y)) = 1 := by
  rw [Fin.sum_univ_three, ← ENNReal.ofReal_add hf0 hf1,
    ← ENNReal.ofReal_add (add_nonneg hf0 hf1) hf2, hsum, ENNReal.ofReal_one]

private lemma fin3_ortho_sqrtVec_iff (L : Fin 3 → ℝ) :
    L ⬝ᵥ sqrtVec (PMF.uniformFintype (Fin 3)) = 0 ↔ L 0 + L 1 + L 2 = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, sqrtVec_apply, toReal_uniformFintype_fin3]
  have hs : Real.sqrt (1 / 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact ⟨fun h ↦ mul_right_cancel₀ hs (by linarith),
    fun h ↦ by rw [← add_mul, ← add_mul, h, zero_mul]⟩

private lemma dtmGram_fin3_eig {W : DiscreteChannel (Fin 3) (Fin 3)}
    (hsymm : ∀ x y, W x y = W y x) {v : Fin 3 → ℝ} {μ : ℝ}
    (hv : Matrix.of (fun y x ↦ (W x y).toReal) *ᵥ v = μ • v) :
    dtmGram (PMF.uniformFintype (Fin 3)) W *ᵥ v = (μ ^ 2) • v := by
  rw [(symm_fin3_dtm_props hsymm).2.2, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv,
    smul_smul, sq]

private lemma mulVec_comb2 {A : Matrix (Fin 3) (Fin 3) ℝ} {v w1 w2 r1 r2 : Fin 3 → ℝ}
    {α β : ℝ} (hv : v = α • w1 + β • w2) (h1 : A *ᵥ w1 = r1) (h2 : A *ᵥ w2 = r2) :
    A *ᵥ v = α • r1 + β • r2 := by
  rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2]

private lemma fin2_diag_quad {A : Matrix (Fin 3) (Fin 3) ℝ} {u : Fin 2 → Fin 3 → ℝ}
    {d0 d1 : ℝ} (h00 : u 0 ⬝ᵥ (A *ᵥ u 0) = d0) (h01 : u 0 ⬝ᵥ (A *ᵥ u 1) = 0)
    (h10 : u 1 ⬝ᵥ (A *ᵥ u 0) = 0) (h11 : u 1 ⬝ᵥ (A *ᵥ u 1) = d1) (c0 c1 : ℝ) :
    (c0 • u 0 + c1 • u 1) ⬝ᵥ (A *ᵥ (c0 • u 0 + c1 • u 1)) = d0 * c0 ^ 2 + d1 * c1 ^ 2 := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_add, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, h00, h01, h10, h11]
  simp only [smul_eq_mul]; ring

private lemma isPosDef_of_onb {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    {pX : PMF X} {Λ : Matrix X X ℝ} {e : ι → X → ℝ} {d : ι → ℝ}
    (honb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (hspan : ∀ L, L ⬝ᵥ sqrtVec pX = 0 → L = ∑ j, (L ⬝ᵥ e j) • e j)
    (heig : ∀ j, Λ *ᵥ e j = d j • e j) (hd : ∀ j, 0 < d j) :
    IsPosDefOnPerturb pX Λ := by
  rw [isPosDefOnPerturb_iff]; intro L hLo hLne
  have hne : ∃ j, L ⬝ᵥ e j ≠ 0 := by
    by_contra! h0; exact hLne (by rw [hspan L hLo]; simp [h0])
  obtain ⟨j₀, hj₀⟩ := hne
  have hq : L ⬝ᵥ (Λ *ᵥ L) = ∑ i, d i * (L ⬝ᵥ e i) ^ 2 := by
    conv_lhs => rw [hspan L hLo]
    rw [Matrix.mulVec_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
    simp_rw [Matrix.mulVec_smul, heig, smul_smul, dotProduct_smul, honb, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  rw [hq]
  exact lt_of_lt_of_le (mul_pos (hd j₀) (sq_pos_of_ne_zero hj₀))
    (Finset.single_le_sum (f := fun j ↦ d j * (L ⬝ᵥ e j) ^ 2)
      (fun j _ ↦ mul_nonneg (hd j).le (sq_nonneg _)) (Finset.mem_univ j₀))

end PrivateHelpers

/-! ### Part 1: BSWC Counterexample for `max` vs. `min` in Multiplier LP and Regimes -/

section BSWCCounterexample

/-- Bob's legitimate binary symmetric channel $\mathrm{BSC}(1/10)$ on `Bool`. -/
def bswcBobChannel : DiscreteChannel Bool Bool :=
  binarySymmetricChannel (1 / 10) (by norm_num) (by norm_num)

/-- Definitional unfolding of `bswcBobChannel`. -/
theorem bswcBobChannel_def :
    bswcBobChannel = binarySymmetricChannel (1 / 10) (by norm_num) (by norm_num) := by rfl

/-- Eve's eavesdropper binary symmetric channel $\mathrm{BSC}(1/4)$ on `Bool`. -/
def bswcEveChannel : DiscreteChannel Bool Bool :=
  binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)

/-- Definitional unfolding of `bswcEveChannel`. -/
theorem bswcEveChannel_def :
    bswcEveChannel = binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) := by rfl

/-- Simultaneous verification of all standing positivity and positive-definiteness assumptions and
explicit Gram eigenvalues $16/25$ and $1/4$ on `bswcPerturbVec` for `(bswcBobChannel,
bswcEveChannel)` under uniform input on `Bool`. -/
theorem bswc_standing_hypotheses :
    let pX := PMF.uniformFintype Bool
    let V := dtmGram pX bswcBobChannel; let Λ := dtmGram pX bswcEveChannel
    (∀ x : Bool, 0 < (pX x).toReal) ∧
    (∀ y : Bool, 0 < (channelOutputPMF pX bswcBobChannel y).toReal) ∧
    (∀ z : Bool, 0 < (channelOutputPMF pX bswcEveChannel z).toReal) ∧
    IsPosDefOnPerturb pX Λ ∧ V *ᵥ bswcPerturbVec = (16 / 25 : ℝ) • bswcPerturbVec ∧
    Λ *ᵥ bswcPerturbVec = (1 / 4 : ℝ) • bswcPerturbVec :=
  ⟨toReal_uniformFintype_bool_pos,
    fun y ↦ by
      rw [bswcBobChannel_def, channelOutputPMF_uniform_bsc]
      exact toReal_uniformFintype_bool_pos y,
    fun z ↦ by
      rw [bswcEveChannel_def, channelOutputPMF_uniform_bsc]
      exact toReal_uniformFintype_bool_pos z,
    by
      rw [bswcEveChannel_def]
      exact (isPosDefOnPerturb_uniform_bsc_iff (1 / 4) (by norm_num) (by norm_num)).mpr
        (by norm_num),
    by
      rw [bswcBobChannel_def, dtmGram_uniform_bsc_mulVec_bswcPerturbVec]
      norm_num,
    by
      rw [bswcEveChannel_def, dtmGram_uniform_bsc_mulVec_bswcPerturbVec]
      norm_num⟩

/-- Restricted spectral values $\lambda_{\max}^{\perp}(V) = 16/25$,
$d_{\max}^{\perp}(V, \Lambda) = 64/25$, and the strict feasibility inequality
$\lambda_{\max}^{\perp}(V) > (\Theta / R)\, d_{\max}^{\perp}(V, \Lambda)$ at $R = 1/2,
\Theta = 1/20$ for `(bswcBobChannel, bswcEveChannel)`. -/
theorem bswc_maxEig_and_feasibility_ineq :
    let pX := PMF.uniformFintype Bool
    let V := dtmGram pX bswcBobChannel; let Λ := dtmGram pX bswcEveChannel
    maxEigOnPerturb pX V = 16 / 25 ∧ maxGenEigOnPerturb pX V Λ = 64 / 25 ∧
    maxEigOnPerturb pX V > ((1 / 20 : ℝ) / (1 / 2)) * maxGenEigOnPerturb pX V Λ := by
  have h1 : maxEigOnPerturb (PMF.uniformFintype Bool)
      (dtmGram (PMF.uniformFintype Bool) bswcBobChannel) = 16 / 25 := by
    rw [bswcBobChannel_def, maxEigOnPerturb_uniform_bsc]
    norm_num
  have h2 : maxGenEigOnPerturb (PMF.uniformFintype Bool)
      (dtmGram (PMF.uniformFintype Bool) bswcBobChannel)
      (dtmGram (PMF.uniformFintype Bool) bswcEveChannel) = 64 / 25 := by
    rw [bswcBobChannel_def, bswcEveChannel_def,
      maxGenEigOnPerturb_uniform_bsc (1 / 10) (by norm_num) (by norm_num)
        (1 / 4) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Exact approximate local secrecy capacity $C_{\mathrm{SIC}} = 16/125$ of `(bswcBobChannel,
bswcEveChannel)` at $R = 1/2, \Theta = 1/20$ for every perturbation scale $\epsilon \neq 0$. -/
theorem bswc_approxLocalSecrecyCapacity_eq {ε : ℝ} (hε : ε ≠ 0) :
    approxLocalSecrecyCapacity Bool (PMF.uniformFintype Bool)
      (dtmGram (PMF.uniformFintype Bool) bswcBobChannel)
      (dtmGram (PMF.uniformFintype Bool) bswcEveChannel) ε (1 / 2) (1 / 20) = 16 / 125 := by
  rw [bswcBobChannel_def, bswcEveChannel_def,
    approxLocalSecrecyCapacity_uniform_bsc Bool (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) hε (by norm_num) (by norm_num)]
  norm_num

/-- Disproof of the `max` objective sense in the upper-bounded multiplier LP on `(bswcBobChannel,
bswcEveChannel)` at $R = 1/2, \Theta = 1/20, C_{\max} = 8/25$: $(\rho, \nu) = (16/25, 0)$ is
feasible and attains objective supremum $8/25 \neq 16/125 = C_{\mathrm{SIC}}$. -/
theorem bswc_max_boundedLP_ne_approxLocalSecrecyCapacity :
    let pX := PMF.uniformFintype Bool
    let V := dtmGram pX bswcBobChannel; let Λ := dtmGram pX bswcEveChannel
    let a : Fin 1 → ℝ := fun _ ↦ 1 / 4; let b : Fin 1 → ℝ := fun _ ↦ 16 / 25
    IsPaperBoundedLPFeasible a b (1 / 2) (1 / 20) (8 / 25) (16 / 25) 0 ∧
    sSup {v : ℝ | ∃ ρ ν : ℝ, IsPaperBoundedLPFeasible a b (1 / 2) (1 / 20) (8 / 25) ρ ν ∧
      v = ρ * (1 / 2) + ν * (1 / 20)} = 8 / 25 ∧
    sSup {v : ℝ | ∃ ρ ν : ℝ, IsPaperBoundedLPFeasible a b (1 / 2) (1 / 20) (8 / 25) ρ ν ∧
      v = ρ * (1 / 2) + ν * (1 / 20)} ≠
      approxLocalSecrecyCapacity Bool pX V Λ 1 (1 / 2) (1 / 20) := by
  set a : Fin 1 → ℝ := fun _ ↦ 1 / 4; set b : Fin 1 → ℝ := fun _ ↦ 16 / 25
  set S : Set ℝ := {v | ∃ ρ ν, IsPaperBoundedLPFeasible a b (1 / 2) (1 / 20) (8 / 25) ρ ν ∧
    v = ρ * (1 / 2) + ν * (1 / 20)}
  have hfeas : IsPaperBoundedLPFeasible a b (1 / 2) (1 / 20) (8 / 25) (16 / 25) 0 := by
    rw [isPaperBoundedLPFeasible_iff]; exact ⟨by norm_num, by norm_num, fun _ ↦ by norm_num,
      by norm_num⟩
  have hmem : (8 / 25 : ℝ) ∈ S := ⟨16 / 25, 0, hfeas, by norm_num⟩
  have hbd : ∀ v ∈ S, v ≤ 8 / 25 := fun _ ⟨_, _, hf, hv⟩ ↦
    hv ▸ ((isPaperBoundedLPFeasible_iff _ _ _ _ _ _ _).mp hf).2.2.2
  have hsup : sSup S = 8 / 25 := le_antisymm (csSup_le ⟨_, hmem⟩ hbd) (le_csSup ⟨_, hbd⟩ hmem)
  exact ⟨hfeas, hsup, by rw [hsup, bswc_approxLocalSecrecyCapacity_eq one_ne_zero]; norm_num⟩

/-- Basis-independent form of the BSWC `max`-LP counterexample: for *any* $\Lambda$-unit generalized
eigenbasis `(d, u)` of `(V, Λ)` on $\mathcal{S}^{\perp}$, the upper-bounded LP supremum with
$\lambda_j = \|\mathbf{u}_j\|_2^{-2}$ equals $8/25 \neq 16/125 = C_{\mathrm{SIC}}$. -/
theorem bswc_max_boundedLP_ne_for_any_genEigenBasis (d : Fin 1 → ℝ) (u : Fin 1 → Bool → ℝ)
    (heig : ∀ i, IsGenEigenOnPerturb (PMF.uniformFintype Bool)
      (dtmGram (PMF.uniformFintype Bool) bswcBobChannel)
      (dtmGram (PMF.uniformFintype Bool) bswcEveChannel) (d i) (u i))
    (hΛ1 : ∀ i j, u i ⬝ᵥ (dtmGram (PMF.uniformFintype Bool) bswcEveChannel *ᵥ u j) =
      if i = j then 1 else 0) :
    let pX := PMF.uniformFintype Bool
    let V := dtmGram pX bswcBobChannel; let Λ := dtmGram pX bswcEveChannel
    let lam : Fin 1 → ℝ := fun j ↦ (u j ⬝ᵥ u j)⁻¹
    sSup {v : ℝ | ∃ ρ ν : ℝ, IsPaperBoundedLPFeasible lam (fun j ↦ d j * lam j)
      (1 / 2) (1 / 20) (maxEigOnPerturb pX V * (1 / 2)) ρ ν ∧
      v = ρ * (1 / 2) + ν * (1 / 20)} = 8 / 25 ∧
    sSup {v : ℝ | ∃ ρ ν : ℝ, IsPaperBoundedLPFeasible lam (fun j ↦ d j * lam j)
      (1 / 2) (1 / 20) (maxEigOnPerturb pX V * (1 / 2)) ρ ν ∧
      v = ρ * (1 / 2) + ν * (1 / 20)} ≠
      approxLocalSecrecyCapacity Bool pX V Λ 1 (1 / 2) (1 / 20) := by
  obtain ⟨_, _, _, _, hVτ, hΛτ⟩ := bswc_standing_hypotheses
  obtain ⟨hmaxV, _, _⟩ := bswc_maxEig_and_feasibility_ineq
  have hu0 := eq_dotProduct_smul_bswcPerturbVec (heig 0).1
  have hΛ00 : u 0 ⬝ᵥ (dtmGram (PMF.uniformFintype Bool) bswcEveChannel *ᵥ u 0) = 1 := by
    simpa using hΛ1 0 0
  have hcsq : (u 0 ⬝ᵥ bswcPerturbVec) ^ 2 = 4 := by
    rw [hu0, Matrix.mulVec_smul, hΛτ, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      bswcPerturbVec_dotProduct_self, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hΛ00
    nlinarith
  have hu_sq : u 0 ⬝ᵥ u 0 = 4 := by
    rw [hu0, smul_dotProduct, dotProduct_smul, bswcPerturbVec_dotProduct_self, smul_eq_mul,
      smul_eq_mul]
    nlinarith
  have hd0 : d 0 = 64 / 25 := by
    have heq := (heig 0).2.2 (u 0) (heig 0).1
    rw [hΛ00, mul_one, hu0, Matrix.mulVec_smul, hVτ, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, bswcPerturbVec_dotProduct_self, smul_eq_mul, smul_eq_mul, smul_eq_mul] at heq
    nlinarith
  have hlam_eq : (fun j : Fin 1 ↦ (u j ⬝ᵥ u j)⁻¹) = fun _ ↦ (1 / 4 : ℝ) := by
    funext j; rw [Subsingleton.elim j 0, hu_sq]; norm_num
  have hb_eq : (fun j : Fin 1 ↦ d j * (u j ⬝ᵥ u j)⁻¹) = fun _ ↦ (16 / 25 : ℝ) := by
    funext j; rw [Subsingleton.elim j 0, hd0, hu_sq]; norm_num
  dsimp only; rw [hb_eq, hlam_eq, hmaxV, show (16 / 25 : ℝ) * (1 / 2) = 8 / 25 by norm_num]
  exact ⟨bswc_max_boundedLP_ne_approxLocalSecrecyCapacity.2.1,
    bswc_max_boundedLP_ne_approxLocalSecrecyCapacity.2.2⟩

/-- Disproof of the `max` regime aggregation and verification of `min` on `(bswcBobChannel,
bswcEveChannel)`: with $C_R = 8/25$, $C_\Theta = 16/125$, and empty interior vertex set,
$\max(C_R, C_\Theta) = 8/25 \neq 16/125 = C_{\mathrm{SIC}} = \min(C_R, C_\Theta)$. -/
theorem bswc_max_regimes_ne_approxLocalSecrecyCapacity :
    let pX := PMF.uniformFintype Bool
    let V := dtmGram pX bswcBobChannel; let Λ := dtmGram pX bswcEveChannel
    let Cmax := maxEigOnPerturb pX V * (1 / 2)
    let C_R := min (maxEigOnPerturb pX V * (1 / 2)) Cmax
    let C_Θ := min (maxGenEigOnPerturb pX V Λ * (1 / 20)) Cmax
    lpInterVertices (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) (fun _ : Fin 1 ↦ (16 / 25 : ℝ)) = ∅ ∧
    max C_R C_Θ = 8 / 25 ∧
    max C_R C_Θ ≠ approxLocalSecrecyCapacity Bool pX V Λ 1 (1 / 2) (1 / 20) ∧
    min C_R C_Θ = approxLocalSecrecyCapacity Bool pX V Λ 1 (1 / 2) (1 / 20) := by
  obtain ⟨hmaxV, hmaxG, _⟩ := bswc_maxEig_and_feasibility_ineq
  have hcap := bswc_approxLocalSecrecyCapacity_eq one_ne_zero
  refine ⟨lpInterVertices_eq_empty_of_subsingleton _ _, ?_, ?_, ?_⟩ <;>
    simp only [hmaxV, hmaxG, hcap] <;> norm_num

end BSWCCounterexample

/-! ### Shared 3-Symbol Orthonormal Perturbation Basis on `Fin 3` -/

section Fin3Basis

/-- Standard orthonormal basis $\mathbf{e}_0 = \frac{1}{\sqrt{2}}(1, -1, 0)$,
$\mathbf{e}_1 = \frac{1}{\sqrt{6}}(1, 1, -2)$ of $\mathcal{S}^{\perp}$ on `Fin 3`. -/
def commPerturbBasis : Fin 2 → Fin 3 → ℝ :=
  ![(Real.sqrt 2)⁻¹ • ![1, -1, 0], (Real.sqrt 6)⁻¹ • ![1, 1, -2]]

/-- Definitional unfolding of `commPerturbBasis`. -/
theorem commPerturbBasis_def :
    commPerturbBasis = ![(Real.sqrt 2)⁻¹ • ![1, -1, 0], (Real.sqrt 6)⁻¹ • ![1, 1, -2]] := by rfl

private lemma commPerturbBasis_orth (j : Fin 2) :
    commPerturbBasis j ⬝ᵥ sqrtVec (PMF.uniformFintype (Fin 3)) = 0 := by
  rw [fin3_ortho_sqrtVec_iff]; fin_cases j
  · simp [commPerturbBasis]
  · simp [commPerturbBasis]; ring

private lemma commPerturbBasis_onb (i j : Fin 2) :
    commPerturbBasis i ⬝ᵥ commPerturbBasis j = if i = j then 1 else 0 := by
  have h2 := sqrt_two_inv_sq; have h6 := sqrt_six_inv_sq
  fin_cases i <;> fin_cases j <;>
    simp only [commPerturbBasis, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, dotProduct, Fin.sum_univ_three, Pi.smul_apply,
      smul_eq_mul, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      ↓reduceIte, zero_ne_one, one_ne_zero] <;> nlinarith

private lemma commPerturbBasis_span {L : Fin 3 → ℝ}
    (hL : L ⬝ᵥ sqrtVec (PMF.uniformFintype (Fin 3)) = 0) :
    L = ∑ j : Fin 2, (L ⬝ᵥ commPerturbBasis j) • commPerturbBasis j := by
  have hsum := (fin3_ortho_sqrtVec_iff L).mp hL
  have h2 := sqrt_two_inv_sq; have h6 := sqrt_six_inv_sq
  funext x; fin_cases x <;>
    simp [Fin.sum_univ_two, commPerturbBasis, dotProduct, Fin.sum_univ_three] <;>
    ring_nf <;> simp only [h2, h6] <;> linarith

private lemma maxEigOnPerturb_fin3_commBasis {V : Matrix (Fin 3) (Fin 3) ℝ} {d : Fin 2 → ℝ}
    (hV : ∀ j, V *ᵥ commPerturbBasis j = d j • commPerturbBasis j) :
    maxEigOnPerturb (PMF.uniformFintype (Fin 3)) V = max (d 0) (d 1) := by
  have h := lpRateCap_eq_maxEigOnPerturb_mul_of_commute (1 : ℝ) commPerturbBasis_orth
    commPerturbBasis_onb (fun L hL ↦ commPerturbBasis_span hL) hV
  rw [lpRateCap_def, sup_fin2_eq] at h; linarith

end Fin3Basis

/-! ### Part 2: Non-Commuting 3-Symbol Counterexample (LMI vs. Diagonal LP) -/

section NonCommutingCounterexample

/-- Bob's symmetric doubly stochastic 3-symbol channel with rows `(7/12, 1/12, 4/12)`,
`(1/12, 7/12, 4/12)`, and `(4/12, 4/12, 4/12)`. -/
def ncBobChannel (x : Fin 3) : PMF (Fin 3) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal
    (if x = 0 then if y = 0 then 7 / 12 else if y = 1 then 1 / 12 else 4 / 12
     else if x = 1 then if y = 0 then 1 / 12 else if y = 1 then 7 / 12 else 4 / 12 else 4 / 12))
    (by fin_cases x <;> refine ofReal_sum_fin3_eq_one ?_ ?_ ?_ ?_ <;> simp <;> norm_num)

/-- Pointwise evaluation of `ncBobChannel`. -/
@[simp, grind =]
theorem ncBobChannel_apply (x y : Fin 3) :
    ncBobChannel x y = ENNReal.ofReal
      (if x = 0 then if y = 0 then 7 / 12 else if y = 1 then 1 / 12 else 4 / 12
       else if x = 1 then if y = 0 then 1 / 12 else if y = 1 then 7 / 12 else 4 / 12
       else 4 / 12) := by rfl

/-- Real-valued transition probabilities of `ncBobChannel`. -/
theorem toReal_ncBobChannel_apply (x y : Fin 3) :
    (ncBobChannel x y).toReal =
      (if x = 0 then if y = 0 then 7 / 12 else if y = 1 then 1 / 12 else 4 / 12
       else if x = 1 then if y = 0 then 1 / 12 else if y = 1 then 7 / 12 else 4 / 12
       else 4 / 12) := by
  rw [ncBobChannel_apply, ENNReal.toReal_ofReal]; fin_cases x <;> fin_cases y <;> simp <;> norm_num

/-- Eve's symmetric doubly stochastic 3-symbol channel with rows `(13/24, 4/24, 7/24)`,
`(4/24, 16/24, 4/24)`, and `(7/24, 4/24, 13/24)`. -/
def ncEveChannel (x : Fin 3) : PMF (Fin 3) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal
    (if x = 0 then if y = 0 then 13 / 24 else if y = 1 then 4 / 24 else 7 / 24
     else if x = 1 then if y = 0 then 4 / 24 else if y = 1 then 16 / 24 else 4 / 24
     else if y = 0 then 7 / 24 else if y = 1 then 4 / 24 else 13 / 24))
    (by fin_cases x <;> refine ofReal_sum_fin3_eq_one ?_ ?_ ?_ ?_ <;> simp <;> norm_num)

/-- Pointwise evaluation of `ncEveChannel`. -/
@[simp, grind =]
theorem ncEveChannel_apply (x y : Fin 3) :
    ncEveChannel x y = ENNReal.ofReal
      (if x = 0 then if y = 0 then 13 / 24 else if y = 1 then 4 / 24 else 7 / 24
       else if x = 1 then if y = 0 then 4 / 24 else if y = 1 then 16 / 24 else 4 / 24
       else if y = 0 then 7 / 24 else if y = 1 then 4 / 24 else 13 / 24) := by rfl

/-- Real-valued transition probabilities of `ncEveChannel`. -/
theorem toReal_ncEveChannel_apply (x y : Fin 3) :
    (ncEveChannel x y).toReal =
      (if x = 0 then if y = 0 then 13 / 24 else if y = 1 then 4 / 24 else 7 / 24
       else if x = 1 then if y = 0 then 4 / 24 else if y = 1 then 16 / 24 else 4 / 24
       else if y = 0 then 7 / 24 else if y = 1 then 4 / 24 else 13 / 24) := by
  rw [ncEveChannel_apply, ENNReal.toReal_ofReal]; fin_cases x <;> fin_cases y <;> simp <;> norm_num

/-- Generalized eigenvalues $d_0 = 7/4, d_1 = 0$ of `(V, Λ)` on $\mathcal{S}^{\perp}$. -/
def ncGenEigVal : Fin 2 → ℝ := ![7 / 4, 0]

/-- Definitional unfolding of `ncGenEigVal`. -/
theorem ncGenEigVal_def : ncGenEigVal = ![7 / 4, 0] := by rfl

/-- $\Lambda$-orthonormal generalized eigenvectors $\mathbf{u}_0 = \sqrt{2/7}\,(5, -2, -3)$ and
$\mathbf{u}_1 = \sqrt{32/21}\,(1, 1, -2)$ of `(V, Λ)` on $\mathcal{S}^{\perp}$. -/
def ncGenEigVec : Fin 2 → Fin 3 → ℝ :=
  ![Real.sqrt (2 / 7) • ![5, -2, -3], Real.sqrt (32 / 21) • ![1, 1, -2]]

/-- Definitional unfolding of `ncGenEigVec`. -/
theorem ncGenEigVec_def :
    ncGenEigVec =
      ![Real.sqrt (2 / 7) • ![5, -2, -3], Real.sqrt (32 / 21) • ![1, 1, -2]] := by rfl

private lemma ncBob_symm (x y : Fin 3) : ncBobChannel x y = ncBobChannel y x := by
  fin_cases x <;> fin_cases y <;> simp

private lemma ncEve_symm (x y : Fin 3) : ncEveChannel x y = ncEveChannel y x := by
  fin_cases x <;> fin_cases y <;> simp

private lemma ncBob_gram_eigs :
    let V := dtmGram (PMF.uniformFintype (Fin 3)) ncBobChannel
    V *ᵥ (![1, -1, 0] : Fin 3 → ℝ) = (1 / 4 : ℝ) • ![1, -1, 0] ∧
      V *ᵥ (![1, 1, -2] : Fin 3 → ℝ) = 0 := by
  refine ⟨?_, ?_⟩
  · convert dtmGram_fin3_eig ncBob_symm (v := ![1, -1, 0]) (μ := 1 / 2)
      (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num) using 2
    norm_num
  · simpa using dtmGram_fin3_eig ncBob_symm (v := ![1, 1, -2]) (μ := 0)
      (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num)

private lemma ncEve_gram_eigs :
    let Λ := dtmGram (PMF.uniformFintype (Fin 3)) ncEveChannel
    Λ *ᵥ (![1, 0, -1] : Fin 3 → ℝ) = (1 / 16 : ℝ) • ![1, 0, -1] ∧
      Λ *ᵥ (![1, -2, 1] : Fin 3 → ℝ) = (1 / 4 : ℝ) • ![1, -2, 1] := by
  refine ⟨?_, ?_⟩
  · convert dtmGram_fin3_eig ncEve_symm (v := ![1, 0, -1]) (μ := 1 / 4)
      (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num) using 2
    norm_num
  · convert dtmGram_fin3_eig ncEve_symm (v := ![1, -2, 1]) (μ := 1 / 2)
      (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num) using 2
    norm_num

/-- Strict positivity of input and output marginals, equality of the DTMs with the transition
matrices, and non-commutativity $V \Lambda \neq \Lambda V$ for `(ncBobChannel, ncEveChannel)`. -/
theorem nc_channels_marginals_and_noncommute :
    let pX := PMF.uniformFintype (Fin 3)
    let V := dtmGram pX ncBobChannel; let Λ := dtmGram pX ncEveChannel
    (∀ x : Fin 3, 0 < (pX x).toReal) ∧
    (∀ y : Fin 3, 0 < (channelOutputPMF pX ncBobChannel y).toReal) ∧
    (∀ z : Fin 3, 0 < (channelOutputPMF pX ncEveChannel z).toReal) ∧
    dtm pX ncBobChannel = Matrix.of (fun y x ↦ (ncBobChannel x y).toReal) ∧
    dtm pX ncEveChannel = Matrix.of (fun z x ↦ (ncEveChannel x z).toReal) ∧
    V * Λ ≠ Λ * V := by
  have hB := symm_fin3_dtm_props ncBob_symm; have hE := symm_fin3_dtm_props ncEve_symm
  refine ⟨fun x ↦ by rw [toReal_uniformFintype_fin3]; norm_num,
    fun y ↦ by rw [hB.1 y]; norm_num, fun z ↦ by rw [hE.1 z]; norm_num, hB.2.1, hE.2.1, ?_⟩
  intro hcomm
  obtain ⟨hV1, hV2⟩ := ncBob_gram_eigs; obtain ⟨hΛ1, hΛ2⟩ := ncEve_gram_eigs
  have hΛv2 : dtmGram (PMF.uniformFintype (Fin 3)) ncEveChannel *ᵥ (![1, 1, -2] : Fin 3 → ℝ) =
      (-9 / 64 : ℝ) • ![1, -1, 0] + (7 / 64 : ℝ) • ![1, 1, -2] := by
    rw [mulVec_comb2 (α := 3 / 2) (β := -1 / 2)
      (by ext i; fin_cases i <;> simp <;> norm_num) hΛ1 hΛ2]
    ext i; fin_cases i <;> simp <;> norm_num
  have hlhs : ((dtmGram (PMF.uniformFintype (Fin 3)) ncBobChannel *
      dtmGram (PMF.uniformFintype (Fin 3)) ncEveChannel) *ᵥ (![1, 1, -2] : Fin 3 → ℝ)) 0 =
      -9 / 256 := by
    rw [← Matrix.mulVec_mulVec, hΛv2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hV1, hV2]; simp; norm_num
  have hrhs : ((dtmGram (PMF.uniformFintype (Fin 3)) ncEveChannel *
      dtmGram (PMF.uniformFintype (Fin 3)) ncBobChannel) *ᵥ (![1, 1, -2] : Fin 3 → ℝ)) 0 = 0 := by
    rw [← Matrix.mulVec_mulVec, hV2, Matrix.mulVec_zero]; rfl
  rw [hcomm, hrhs] at hlhs; norm_num at hlhs

/-- Complete $\Lambda$-orthonormal generalized eigenbasis properties and inverse squared Euclidean
norms $\lambda_0 = 7/76, \lambda_1 = 7/64$ of `(ncGenEigVal, ncGenEigVec)` for `(ncBobChannel,
ncEveChannel)`. -/
theorem nc_genEigenBasis_properties :
    let pX := PMF.uniformFintype (Fin 3)
    let V := dtmGram pX ncBobChannel; let Λ := dtmGram pX ncEveChannel
    (∀ i, ncGenEigVec i ⬝ᵥ sqrtVec pX = 0) ∧ (∀ i, ncGenEigVec i ≠ 0) ∧
    (∀ i j, ncGenEigVec i ⬝ᵥ (Λ *ᵥ ncGenEigVec j) = if i = j then 1 else 0) ∧
    (∀ i j, ncGenEigVec i ⬝ᵥ (V *ᵥ ncGenEigVec j) = if i = j then ncGenEigVal i else 0) ∧
    (∀ i, IsGenEigenOnPerturb pX V Λ (ncGenEigVal i) (ncGenEigVec i)) ∧
    (∀ L : Fin 3 → ℝ, L ⬝ᵥ sqrtVec pX = 0 → ∃ c : Fin 2 → ℝ, L = ∑ i, c i • ncGenEigVec i) ∧
    (ncGenEigVec 0 ⬝ᵥ ncGenEigVec 0)⁻¹ = 7 / 76 ∧
    (ncGenEigVec 1 ⬝ᵥ ncGenEigVec 1)⁻¹ = 7 / 64 := by
  obtain ⟨hV1, hV2⟩ := ncBob_gram_eigs; obtain ⟨hΛ1, hΛ2⟩ := ncEve_gram_eigs
  let pX := PMF.uniformFintype (Fin 3)
  let V := dtmGram pX ncBobChannel; let Λ := dtmGram pX ncEveChannel
  have hVr0 : V *ᵥ (![5, -2, -3] : Fin 3 → ℝ) = (7 / 8 : ℝ) • ![1, -1, 0] := by
    rw [mulVec_comb2 (α := 7 / 2) (β := 3 / 2)
      (by ext i; fin_cases i <;> simp <;> norm_num) hV1 hV2]
    ext i; fin_cases i <;> simp <;> norm_num
  have hΛr0 : Λ *ᵥ (![5, -2, -3] : Fin 3 → ℝ) = (1 / 2 : ℝ) • ![1, -1, 0] := by
    rw [mulVec_comb2 (α := 4) (β := 1) (by ext i; fin_cases i <;> simp <;> norm_num) hΛ1 hΛ2]
    ext i; fin_cases i <;> simp <;> norm_num
  have hΛr1 : Λ *ᵥ (![1, 1, -2] : Fin 3 → ℝ) = ![-1 / 32, 8 / 32, -7 / 32] := by
    rw [mulVec_comb2 (α := 3 / 2) (β := -1 / 2)
      (by ext i; fin_cases i <;> simp <;> norm_num) hΛ1 hΛ2]
    ext i; fin_cases i <;> simp <;> norm_num
  have hs0 : Real.sqrt (2 / 7 : ℝ) ^ 2 = 2 / 7 := Real.sq_sqrt (by norm_num)
  have hs1 : Real.sqrt (32 / 21 : ℝ) ^ 2 = 32 / 21 := Real.sq_sqrt (by norm_num)
  have horth : ∀ i, ncGenEigVec i ⬝ᵥ sqrtVec pX = 0 := fun i ↦ by
    rw [fin3_ortho_sqrtVec_iff]; fin_cases i <;> simp [ncGenEigVec] <;> ring
  have hΛij : ∀ i j, ncGenEigVec i ⬝ᵥ (Λ *ᵥ ncGenEigVec j) = if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [ncGenEigVec, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.mulVec_smul, hΛr0, hΛr1, smul_eq_mul, dotProduct,
        Fin.sum_univ_three, Pi.smul_apply, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, ↓reduceIte, zero_ne_one, one_ne_zero] <;> nlinarith
  have hVij : ∀ i j, ncGenEigVec i ⬝ᵥ (V *ᵥ ncGenEigVec j) =
      if i = j then ncGenEigVal i else 0 := fun i j ↦ by
    have hV2' : V *ᵥ (![1, 1, -2] : Fin 3 → ℝ) = 0 := hV2
    fin_cases i <;> fin_cases j <;>
      simp only [ncGenEigVec, ncGenEigVal, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.mulVec_smul, hVr0, hV2', smul_eq_mul,
        dotProduct, Fin.sum_univ_three, Pi.smul_apply, Pi.zero_apply, Fin.isValue,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ↓reduceIte, zero_ne_one,
        one_ne_zero] <;> nlinarith
  have hne : ∀ i, ncGenEigVec i ≠ 0 := fun i h0 ↦ by have h1 := hΛij i i; simp [h0] at h1
  have heig : ∀ i, IsGenEigenOnPerturb pX V Λ (ncGenEigVal i) (ncGenEigVec i) := fun i ↦ by
    have hVr0' : dtmGram (PMF.uniformFintype (Fin 3)) ncBobChannel *ᵥ (![5, -2, -3] : Fin 3 → ℝ) =
        (7 / 8 : ℝ) • ![1, -1, 0] := hVr0
    have hΛr0' : dtmGram (PMF.uniformFintype (Fin 3)) ncEveChannel *ᵥ (![5, -2, -3] : Fin 3 → ℝ) =
        (1 / 2 : ℝ) • ![1, -1, 0] := hΛr0
    rw [isGenEigenOnPerturb_iff_mulVec (dtmGram_isHermitian _ _) (dtmGram_isHermitian _ _)
      (dtmGram_mulVec_sqrtVec _ _ nc_channels_marginals_and_noncommute.2.1)
      (dtmGram_mulVec_sqrtVec _ _ nc_channels_marginals_and_noncommute.2.2.1)]
    refine ⟨horth i, hne i, ?_⟩; fin_cases i
    · simp only [ncGenEigVec, ncGenEigVal, Fin.zero_eta, Matrix.cons_val_zero, Matrix.mulVec_smul,
        hVr0', hΛr0']
      ext x; fin_cases x <;> simp <;> ring
    · simp only [ncGenEigVec, ncGenEigVal, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.mulVec_smul, hV2, smul_zero, zero_smul]
  have hspan : ∀ L : Fin 3 → ℝ, L ⬝ᵥ sqrtVec pX = 0 →
      ∃ c : Fin 2 → ℝ, L = ∑ i, c i • ncGenEigVec i := fun L hLo ↦ by
    have hsum := (fin3_ortho_sqrtVec_iff L).mp hLo
    have hs0_ne : Real.sqrt (2 / 7 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs1_ne : Real.sqrt (32 / 21 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    refine ⟨![((L 0 - L 1) / 7) / Real.sqrt (2 / 7),
      ((-L 2 / 2 - (3 / 14) * (L 0 - L 1)) / Real.sqrt (32 / 21))], ?_⟩
    rw [Fin.sum_univ_two]; funext x
    fin_cases x <;> dsimp [ncGenEigVec] <;> field_simp [hs0_ne, hs1_ne] <;> linarith
  have hsq0 : ncGenEigVec 0 ⬝ᵥ ncGenEigVec 0 = 76 / 7 := by
    simp only [ncGenEigVec, Matrix.cons_val_zero, dotProduct, Fin.sum_univ_three, Pi.smul_apply,
      smul_eq_mul, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; nlinarith
  have hsq1 : ncGenEigVec 1 ⬝ᵥ ncGenEigVec 1 = 64 / 7 := by
    simp only [ncGenEigVec, Matrix.cons_val_one, Matrix.cons_val_fin_one, dotProduct,
      Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; nlinarith
  exact ⟨horth, hne, hΛij, hVij, heig, hspan, by rw [hsq0]; norm_num, by rw [hsq1]; norm_num⟩

/-- Positive definiteness of Eve's Gram matrix `dtmGram (PMF.uniformFintype (Fin 3)) ncEveChannel`
on the perturbation subspace $\mathcal{S}^{\perp}$. -/
theorem nc_isPosDefOnPerturb_eve :
    IsPosDefOnPerturb (PMF.uniformFintype (Fin 3))
      (dtmGram (PMF.uniformFintype (Fin 3)) ncEveChannel) := by
  obtain ⟨_, _, hΛij, _, _, hspan, _, _⟩ := nc_genEigenBasis_properties
  rw [isPosDefOnPerturb_iff]; intro L hLo hLne
  obtain ⟨c, rfl⟩ := hspan L hLo
  have hne : c 0 ^ 2 + c 1 ^ 2 ≠ 0 := fun h0 ↦ hLne (by
    have hc0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    have hc1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    simp [Fin.sum_univ_two, hc0, hc1])
  rw [Fin.sum_univ_two, fin2_diag_quad (by simpa using hΛij 0 0) (by simpa using hΛij 0 1)
    (by simpa using hΛij 1 0) (by simpa using hΛij 1 1)]
  linarith [lt_of_le_of_ne (by positivity : 0 ≤ c 0 ^ 2 + c 1 ^ 2) (Ne.symm hne)]

/-- Restricted spectral values $\lambda_{\max}^{\perp}(V) = 1/4$,
$d_{\max}^{\perp}(V, \Lambda) = 7/4$, and strict feasibility inequality
$\lambda_{\max}^{\perp}(V) > (\Theta / R)\, d_{\max}^{\perp}(V, \Lambda)$ at $R = 1,
\Theta = 421/3136$ for `(ncBobChannel, ncEveChannel)`. -/
theorem nc_maxEig_and_feasibility_ineq :
    let pX := PMF.uniformFintype (Fin 3)
    let V := dtmGram pX ncBobChannel; let Λ := dtmGram pX ncEveChannel
    maxEigOnPerturb pX V = 1 / 4 ∧ maxGenEigOnPerturb pX V Λ = 7 / 4 ∧
    maxEigOnPerturb pX V > ((421 / 3136 : ℝ) / 1) * maxGenEigOnPerturb pX V Λ := by
  obtain ⟨hV1, hV2⟩ := ncBob_gram_eigs
  have he_V : ∀ j : Fin 2, dtmGram (PMF.uniformFintype (Fin 3)) ncBobChannel *ᵥ
      commPerturbBasis j = (![1 / 4, 0] : Fin 2 → ℝ) j • commPerturbBasis j := fun j ↦ by
    fin_cases j
    · simp only [commPerturbBasis, Fin.zero_eta, Matrix.cons_val_zero, Matrix.mulVec_smul, hV1]
      rw [smul_comm]
    · simp only [commPerturbBasis, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.mulVec_smul, hV2, smul_zero, zero_smul]
  have h1 : maxEigOnPerturb (PMF.uniformFintype (Fin 3))
      (dtmGram (PMF.uniformFintype (Fin 3)) ncBobChannel) = 1 / 4 := by
    rw [maxEigOnPerturb_fin3_commBasis he_V]; norm_num
  obtain ⟨horth, _, hΛij, hVij, heig, hspan, _, _⟩ := nc_genEigenBasis_properties
  have h2 : maxGenEigOnPerturb (PMF.uniformFintype (Fin 3))
      (dtmGram (PMF.uniformFintype (Fin 3)) ncBobChannel)
      (dtmGram (PMF.uniformFintype (Fin 3)) ncEveChannel) = 7 / 4 := by
    rw [maxGenEigOnPerturb_eq_sup' horth hΛij hVij heig hspan, sup_fin2_eq]
    simp only [ncGenEigVal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Non-equivalence of the diagonal LP constraints and the dual SDP LMI on `(ncBobChannel,
ncEveChannel)`: $(\rho, \nu) = (49/304, 0)$ satisfies both `IsPaperBoundedLPFeasible` and
`IsDiagLPFeasible` for `(ncGenEigVal, ncGenEigVec)` at $R = 1, \Theta = 421/3136$, yet violates
`IsSDPDualFeasible`. -/
theorem nc_diagLP_not_sdpDualFeasible :
    let pX := PMF.uniformFintype (Fin 3)
    let V := dtmGram pX ncBobChannel; let Λ := dtmGram pX ncEveChannel
    let lam : Fin 2 → ℝ := fun j ↦ (ncGenEigVec j ⬝ᵥ ncGenEigVec j)⁻¹
    IsPaperBoundedLPFeasible lam (fun j ↦ ncGenEigVal j * lam j)
      1 (421 / 3136) (maxEigOnPerturb pX V * 1) (49 / 304) 0 ∧
    IsDiagLPFeasible lam (fun j ↦ ncGenEigVal j * lam j) (49 / 304) 0 ∧
    ¬ IsSDPDualFeasible pX V Λ (49 / 304) 0 := by
  obtain ⟨_, _, _, _, _, _, hnorm0, hnorm1⟩ := nc_genEigenBasis_properties
  obtain ⟨hmaxV, _, _⟩ := nc_maxEig_and_feasibility_ineq
  let lam : Fin 2 → ℝ := fun j ↦ (ncGenEigVec j ⬝ᵥ ncGenEigVec j)⁻¹
  have hdiag : IsDiagLPFeasible lam (fun j ↦ ncGenEigVal j * lam j) (49 / 304) 0 := by
    rw [isDiagLPFeasible_iff]; refine ⟨by norm_num, by norm_num, fun j ↦ ?_⟩; fin_cases j
    · simp only [lam, Fin.zero_eta, ncGenEigVal, Matrix.cons_val_zero, hnorm0]; norm_num
    · simp only [lam, Fin.mk_one, ncGenEigVal, Matrix.cons_val_one, Matrix.cons_val_fin_one, hnorm1]
      norm_num
  have hbounded : IsPaperBoundedLPFeasible lam (fun j ↦ ncGenEigVal j * lam j) 1 (421 / 3136)
      (maxEigOnPerturb (PMF.uniformFintype (Fin 3))
        (dtmGram (PMF.uniformFintype (Fin 3)) ncBobChannel) * 1) (49 / 304) 0 := by
    rw [isPaperBoundedLPFeasible_def]; exact ⟨hdiag, by rw [hmaxV]; norm_num⟩
  refine ⟨hbounded, hdiag, fun hsdp ↦ ?_⟩
  have hv1_orth : (![1, -1, 0] : Fin 3 → ℝ) ⬝ᵥ sqrtVec (PMF.uniformFintype (Fin 3)) = 0 := by
    rw [fin3_ortho_sqrtVec_iff]; simp
  have hineq := ((isSDPDualFeasible_iff _ _ _ _ _).mp hsdp).2.2 (![1, -1, 0]) hv1_orth
  rw [ncBob_gram_eigs.1] at hineq
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, zero_mul, add_zero] at hineq
  norm_num at hineq

/-- Basis-independent diagonal LP feasibility and strict capacity gap on `(ncBobChannel,
ncEveChannel)`: for *every* $\Lambda$-orthonormal generalized eigenbasis `(d', u')` of `(V, Λ)` on
$\mathcal{S}^{\perp}$, $(\rho, \nu) = (49/304, 0)$ is feasible for the bounded diagonal LP and
satisfies $\mathrm{lpMinOpt} \le 49/304 < 169/784 \le C_{\mathrm{SIC}}$ at $R = 1,
\Theta = 421/3136$. -/
theorem nc_diagLP_basis_independent_and_capacity_gap (d' : Fin 2 → ℝ) (u' : Fin 2 → Fin 3 → ℝ)
    (heig' : ∀ i, IsGenEigenOnPerturb (PMF.uniformFintype (Fin 3))
      (dtmGram (PMF.uniformFintype (Fin 3)) ncBobChannel)
      (dtmGram (PMF.uniformFintype (Fin 3)) ncEveChannel) (d' i) (u' i))
    (hΛ' : ∀ i j, u' i ⬝ᵥ (dtmGram (PMF.uniformFintype (Fin 3)) ncEveChannel *ᵥ u' j) =
      if i = j then 1 else 0) :
    let pX := PMF.uniformFintype (Fin 3)
    let V := dtmGram pX ncBobChannel; let Λ := dtmGram pX ncEveChannel
    let lam' : Fin 2 → ℝ := fun j ↦ (u' j ⬝ᵥ u' j)⁻¹
    IsPaperBoundedLPFeasible lam' (fun j ↦ d' j * lam' j)
      1 (421 / 3136) (maxEigOnPerturb pX V * 1) (49 / 304) 0 ∧
    lpMinOpt lam' (fun j ↦ d' j * lam' j) 1 (421 / 3136) ≤ 49 / 304 ∧
    169 / 784 ≤ approxLocalSecrecyCapacity Bool pX V Λ 1 1 (421 / 3136) ∧
    lpMinOpt lam' (fun j ↦ d' j * lam' j) 1 (421 / 3136) <
      approxLocalSecrecyCapacity Bool pX V Λ 1 1 (421 / 3136) := by
  obtain ⟨horth, _, hΛij, hVij, _, hspan, hnorm0, _⟩ := nc_genEigenBasis_properties
  obtain ⟨hmaxV, _, _⟩ := nc_maxEig_and_feasibility_ineq
  let pX := PMF.uniformFintype (Fin 3)
  let V := dtmGram pX ncBobChannel; let Λ := dtmGram pX ncEveChannel
  let lam' : Fin 2 → ℝ := fun j ↦ (u' j ⬝ᵥ u' j)⁻¹
  have hmode_bound : ∀ j : Fin 2, d' j * lam' j ≤ 49 / 304 := fun j ↦ by
    by_cases hdj : d' j = 0
    · rw [hdj, zero_mul]; norm_num
    · obtain ⟨c, hc⟩ := hspan (u' j) (heig' j).1
      have hexp : u' j = c 0 • ncGenEigVec 0 + c 1 • ncGenEigVec 1 := by
        simpa [Fin.sum_univ_two] using hc
      have hΛjj : u' j ⬝ᵥ (Λ *ᵥ u' j) = 1 := by simpa using hΛ' j j
      rw [hexp, fin2_diag_quad (by simpa using hΛij 0 0) (by simpa using hΛij 0 1)
        (by simpa using hΛij 1 0) (by simpa using hΛij 1 1)] at hΛjj
      have htest1 := (heig' j).2.2 (ncGenEigVec 1) (horth 1)
      have hc1 : c 1 = 0 := by
        rw [hexp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add, dotProduct_add, dotProduct_smul,
          dotProduct_smul, dotProduct_smul, dotProduct_smul, hVij 1 0, hVij 1 1, hΛij 1 0,
          hΛij 1 1] at htest1
        simp only [ncGenEigVal, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_ne_zero, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, mul_one, zero_add] at htest1
        exact (mul_eq_zero.mp htest1.symm).resolve_left hdj
      have hc0_sq : c 0 ^ 2 = 1 := by nlinarith
      have hc0_ne : c 0 ≠ 0 := fun h0 ↦ by rw [h0] at hc0_sq; norm_num at hc0_sq
      have htest0 := (heig' j).2.2 (ncGenEigVec 0) (horth 0)
      have hdj_eq : d' j = 7 / 4 := by
        rw [hexp, hc1, zero_smul, add_zero, Matrix.mulVec_smul, Matrix.mulVec_smul,
          dotProduct_smul, dotProduct_smul, hVij 0 0, hΛij 0 0] at htest0
        simp only [ncGenEigVal, Fin.isValue, Matrix.cons_val_zero, ↓reduceIte, smul_eq_mul,
          mul_one] at htest0
        exact mul_left_cancel₀ hc0_ne (by linarith)
      have hunorm : lam' j = 7 / 76 := by
        have hsq : u' j ⬝ᵥ u' j = ncGenEigVec 0 ⬝ᵥ ncGenEigVec 0 := by
          rw [hexp, hc1, zero_smul, add_zero, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            smul_eq_mul, ← mul_assoc, ← sq, hc0_sq, one_mul]
        dsimp [lam']; rw [hsq, hnorm0]
      rw [hdj_eq, hunorm]; norm_num
  have hdiag : IsDiagLPFeasible lam' (fun j ↦ d' j * lam' j) (49 / 304) 0 := by
    rw [isDiagLPFeasible_iff]
    exact ⟨by norm_num, by norm_num, fun j ↦ by simpa using hmode_bound j⟩
  have hbounded : IsPaperBoundedLPFeasible lam' (fun j ↦ d' j * lam' j) 1 (421 / 3136)
      (maxEigOnPerturb pX V * 1) (49 / 304) 0 := by
    rw [isPaperBoundedLPFeasible_def]; exact ⟨hdiag, by rw [hmaxV]; norm_num⟩
  have hlp_le : lpMinOpt lam' (fun j ↦ d' j * lam' j) 1 (421 / 3136) ≤ 49 / 304 := by
    rw [lpMinOpt_def]
    have hbdd : BddBelow {v : ℝ | ∃ ρ ν,
        IsDiagLPFeasible lam' (fun j ↦ d' j * lam' j) ρ ν ∧ v = ρ * 1 + ν * (421 / 3136)} :=
      ⟨0, fun _ ⟨ρ, ν, hf, hv⟩ ↦ by
        obtain ⟨hρ, hν, _⟩ := (isDiagLPFeasible_iff _ _ _ _).mp hf; subst hv; nlinarith⟩
    linarith [csInf_le hbdd ⟨49 / 304, 0, hdiag, rfl⟩]
  obtain ⟨hV1, hV2⟩ := ncBob_gram_eigs; obtain ⟨hΛ1, hΛ2⟩ := ncEve_gram_eigs
  have hL_orth : (![8, -5, -3] : Fin 3 → ℝ) ⬝ᵥ sqrtVec pX = 0 := by
    rw [fin3_ortho_sqrtVec_iff]; simp; norm_num
  have hL_V : (![8, -5, -3] : Fin 3 → ℝ) ⬝ᵥ (V *ᵥ ![8, -5, -3]) = 169 / 8 := by
    rw [mulVec_comb2 (α := 13 / 2) (β := 3 / 2)
      (by ext i; fin_cases i <;> simp <;> norm_num) hV1 hV2]
    simp [dotProduct, Fin.sum_univ_three]; norm_num
  have hL_Λ : (![8, -5, -3] : Fin 3 → ℝ) ⬝ᵥ (Λ *ᵥ ![8, -5, -3]) = 421 / 32 := by
    rw [mulVec_comb2 (α := 11 / 2) (β := 5 / 2)
      (by ext i; fin_cases i <;> simp <;> norm_num) hΛ1 hΛ2]
    simp [dotProduct, Fin.sum_univ_three]; norm_num
  have hL_sq : (![8, -5, -3] : Fin 3 → ℝ) ⬝ᵥ ![8, -5, -3] = 98 := by
    simp [dotProduct, Fin.sum_univ_three]; norm_num
  obtain ⟨ρS, νS, hsdpS, hcapS, _⟩ :=
    approxLocalSecrecyCapacity_eq_sdpDualOpt Bool (by simp : 2 ≤ Fintype.card Bool)
      (dtmGram_isHermitian pX ncBobChannel) (dtmGram_isHermitian pX ncEveChannel)
      (one_ne_zero : (1 : ℝ) ≠ 0) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 421 / 3136)
  have hcap_ge : 169 / 784 ≤ approxLocalSecrecyCapacity Bool pX V Λ 1 1 (421 / 3136) := by
    have hlmi := ((isSDPDualFeasible_iff _ _ _ _ _).mp hsdpS).2.2 (![8, -5, -3]) hL_orth
    rw [hL_V, hL_sq, hL_Λ] at hlmi; rw [hcapS]; linarith
  exact ⟨hbounded, hlp_le, hcap_ge, by linarith⟩

end NonCommutingCounterexample

/-! ### Part 3: Intended-Domain 3-Symbol Commuting Interior-Regime Witness -/

section CommutingInteriorWitness

/-- Bob's strictly positive symmetric doubly stochastic 3-symbol channel with rows
`(19/24, 1/24, 4/24)`, `(1/24, 19/24, 4/24)`, and `(4/24, 4/24, 16/24)`. -/
def commBobChannel (x : Fin 3) : PMF (Fin 3) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal
    (if x = 0 then if y = 0 then 19 / 24 else if y = 1 then 1 / 24 else 4 / 24
     else if x = 1 then if y = 0 then 1 / 24 else if y = 1 then 19 / 24 else 4 / 24
     else if y = 0 then 4 / 24 else if y = 1 then 4 / 24 else 16 / 24))
    (by fin_cases x <;> refine ofReal_sum_fin3_eq_one ?_ ?_ ?_ ?_ <;> simp <;> norm_num)

/-- Pointwise evaluation of `commBobChannel`. -/
@[simp, grind =]
theorem commBobChannel_apply (x y : Fin 3) :
    commBobChannel x y = ENNReal.ofReal
      (if x = 0 then if y = 0 then 19 / 24 else if y = 1 then 1 / 24 else 4 / 24
       else if x = 1 then if y = 0 then 1 / 24 else if y = 1 then 19 / 24 else 4 / 24
       else if y = 0 then 4 / 24 else if y = 1 then 4 / 24 else 16 / 24) := by rfl

/-- Real-valued transition probabilities of `commBobChannel`. -/
theorem toReal_commBobChannel_apply (x y : Fin 3) :
    (commBobChannel x y).toReal =
      (if x = 0 then if y = 0 then 19 / 24 else if y = 1 then 1 / 24 else 4 / 24
       else if x = 1 then if y = 0 then 1 / 24 else if y = 1 then 19 / 24 else 4 / 24
       else if y = 0 then 4 / 24 else if y = 1 then 4 / 24 else 16 / 24) := by
  rw [commBobChannel_apply, ENNReal.toReal_ofReal]
  fin_cases x <;> fin_cases y <;> simp <;> norm_num

/-- Eve's strictly positive symmetric doubly stochastic 3-symbol channel with rows
`(5/8, 1/8, 2/8)`, `(1/8, 5/8, 2/8)`, and `(2/8, 2/8, 4/8)`. -/
def commEveChannel (x : Fin 3) : PMF (Fin 3) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal
    (if x = 0 then if y = 0 then 5 / 8 else if y = 1 then 1 / 8 else 2 / 8
     else if x = 1 then if y = 0 then 1 / 8 else if y = 1 then 5 / 8 else 2 / 8
     else if y = 0 then 2 / 8 else if y = 1 then 2 / 8 else 4 / 8))
    (by fin_cases x <;> refine ofReal_sum_fin3_eq_one ?_ ?_ ?_ ?_ <;> simp <;> norm_num)

/-- Pointwise evaluation of `commEveChannel`. -/
@[simp, grind =]
theorem commEveChannel_apply (x y : Fin 3) :
    commEveChannel x y = ENNReal.ofReal
      (if x = 0 then if y = 0 then 5 / 8 else if y = 1 then 1 / 8 else 2 / 8
       else if x = 1 then if y = 0 then 1 / 8 else if y = 1 then 5 / 8 else 2 / 8
       else if y = 0 then 2 / 8 else if y = 1 then 2 / 8 else 4 / 8) := by rfl

/-- Real-valued transition probabilities of `commEveChannel`. -/
theorem toReal_commEveChannel_apply (x y : Fin 3) :
    (commEveChannel x y).toReal =
      (if x = 0 then if y = 0 then 5 / 8 else if y = 1 then 1 / 8 else 2 / 8
       else if x = 1 then if y = 0 then 1 / 8 else if y = 1 then 5 / 8 else 2 / 8
       else if y = 0 then 2 / 8 else if y = 1 then 2 / 8 else 4 / 8) := by
  rw [commEveChannel_apply, ENNReal.toReal_ofReal]
  fin_cases x <;> fin_cases y <;> simp <;> norm_num

private lemma commBob_symm (x y : Fin 3) : commBobChannel x y = commBobChannel y x := by
  fin_cases x <;> fin_cases y <;> simp

private lemma commEve_symm (x y : Fin 3) : commEveChannel x y = commEveChannel y x := by
  fin_cases x <;> fin_cases y <;> simp

private lemma comm_gram_eigs :
    let V := dtmGram (PMF.uniformFintype (Fin 3)) commBobChannel
    let Λ := dtmGram (PMF.uniformFintype (Fin 3)) commEveChannel
    (∀ j : Fin 2, V *ᵥ commPerturbBasis j = (![9 / 16, 1 / 4] : Fin 2 → ℝ) j • commPerturbBasis j) ∧
      ∀ j : Fin 2,
        Λ *ᵥ commPerturbBasis j = (![1 / 4, 1 / 16] : Fin 2 → ℝ) j • commPerturbBasis j := by
  have hb1 := dtmGram_fin3_eig commBob_symm (v := ![1, -1, 0]) (μ := 3 / 4)
    (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num)
  have hb2 := dtmGram_fin3_eig commBob_symm (v := ![1, 1, -2]) (μ := 1 / 2)
    (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num)
  have he1 := dtmGram_fin3_eig commEve_symm (v := ![1, -1, 0]) (μ := 1 / 2)
    (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num)
  have he2 := dtmGram_fin3_eig commEve_symm (v := ![1, 1, -2]) (μ := 1 / 4)
    (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num)
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j
    · simp only [commPerturbBasis, Fin.zero_eta, Matrix.cons_val_zero, Matrix.mulVec_smul, hb1]
      rw [smul_comm]; norm_num
    · simp only [commPerturbBasis, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.mulVec_smul, hb2]; rw [smul_comm]; norm_num
  · fin_cases j
    · simp only [commPerturbBasis, Fin.zero_eta, Matrix.cons_val_zero, Matrix.mulVec_smul, he1]
      rw [smul_comm]; norm_num
    · simp only [commPerturbBasis, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.mulVec_smul, he2]; rw [smul_comm]; norm_num

/-- Simultaneous verification of strict marginal positivity, commutativity $V \Lambda = \Lambda V$,
positive definiteness of $\Lambda$ on $\mathcal{S}^{\perp}$, and common orthonormal eigenbasis
`commPerturbBasis` with eigenvalues $d_V = (9/16, 1/4)$ and $d_\Lambda = (1/4, 1/16)$. -/
theorem comm_channels_hypotheses_and_eigenbasis :
    let pX := PMF.uniformFintype (Fin 3)
    let V := dtmGram pX commBobChannel; let Λ := dtmGram pX commEveChannel
    (∀ x : Fin 3, 0 < (pX x).toReal) ∧
    (∀ y : Fin 3, 0 < (channelOutputPMF pX commBobChannel y).toReal) ∧
    (∀ z : Fin 3, 0 < (channelOutputPMF pX commEveChannel z).toReal) ∧
    V * Λ = Λ * V ∧ IsPosDefOnPerturb pX Λ ∧
    (∀ j, commPerturbBasis j ⬝ᵥ sqrtVec pX = 0) ∧
    (∀ i j, commPerturbBasis i ⬝ᵥ commPerturbBasis j = if i = j then 1 else 0) ∧
    (∀ L : Fin 3 → ℝ, L ⬝ᵥ sqrtVec pX = 0 →
      L = ∑ j, (L ⬝ᵥ commPerturbBasis j) • commPerturbBasis j) ∧
    (∀ j, V *ᵥ commPerturbBasis j = (![9 / 16, 1 / 4] : Fin 2 → ℝ) j • commPerturbBasis j) ∧
    (∀ j, Λ *ᵥ commPerturbBasis j = (![1 / 4, 1 / 16] : Fin 2 → ℝ) j • commPerturbBasis j) := by
  let pX := PMF.uniformFintype (Fin 3)
  let V := dtmGram pX commBobChannel; let Λ := dtmGram pX commEveChannel
  have hy : ∀ y : Fin 3, 0 < (channelOutputPMF pX commBobChannel y).toReal :=
    fun y ↦ by rw [(symm_fin3_dtm_props commBob_symm).1 y]; norm_num
  have hz : ∀ z : Fin 3, 0 < (channelOutputPMF pX commEveChannel z).toReal :=
    fun z ↦ by rw [(symm_fin3_dtm_props commEve_symm).1 z]; norm_num
  obtain ⟨he_V, he_Λ⟩ := comm_gram_eigs
  have hcomm_vec : ∀ x : Fin 3 → ℝ, (V * Λ) *ᵥ x = (Λ * V) *ᵥ x := fun x ↦ by
    let proj : Fin 3 → ℝ := (x ⬝ᵥ sqrtVec pX) • sqrtVec pX
    let orth : Fin 3 → ℝ := x - proj
    have horth : orth ⬝ᵥ sqrtVec pX = 0 := by
      simp only [orth, proj, sub_dotProduct, smul_dotProduct, dotProduct_sqrtVec_self,
        smul_eq_mul, mul_one, sub_self]
    have hx_split : x = proj + ∑ j : Fin 2, (orth ⬝ᵥ commPerturbBasis j) • commPerturbBasis j := by
      rw [← commPerturbBasis_span horth]; funext i; simp [orth]
    have hV_sqrt : V *ᵥ sqrtVec pX = sqrtVec pX := dtmGram_mulVec_sqrtVec pX commBobChannel hy
    have hΛ_sqrt : Λ *ᵥ sqrtVec pX = sqrtVec pX := dtmGram_mulVec_sqrtVec pX commEveChannel hz
    rw [hx_split, Matrix.mulVec_add, Matrix.mulVec_add]
    congr 1
    · simp only [proj, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hV_sqrt, hΛ_sqrt]
    · dsimp only [V, Λ, pX]
      simp only [Fin.sum_univ_two, Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
        he_V, he_Λ, smul_smul]
      ext i; simp; ring
  have hcomm : V * Λ = Λ * V := by
    ext i j; simpa [Matrix.mulVec_single_one] using congr_fun (hcomm_vec (Pi.single j 1)) i
  exact ⟨fun x ↦ by rw [toReal_uniformFintype_fin3]; norm_num, hy, hz, hcomm,
    isPosDef_of_onb commPerturbBasis_onb (fun _ hL ↦ commPerturbBasis_span hL) he_Λ
      (fun j ↦ by fin_cases j <;> simp),
    commPerturbBasis_orth, commPerturbBasis_onb, fun L hL ↦ commPerturbBasis_span hL, he_V, he_Λ⟩

/-- The interior LP vertex set for `(commBobChannel, commEveChannel)` is the singleton
$\{(7/48, 5/3)\}$. -/
theorem comm_lpInterVertices_eq_singleton :
    lpInterVertices (![1 / 4, 1 / 16] : Fin 2 → ℝ) (![9 / 16, 1 / 4] : Fin 2 → ℝ) =
      {(7 / 48, 5 / 3)} := by
  ext ⟨ρ, ν⟩; rw [mem_lpInterVertices_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨j, k, hne, hν, hρ, _, _, _⟩
    fin_cases j <;> fin_cases k
    · exact absurd rfl hne
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hν hρ; exact ⟨by linarith, by linarith⟩
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hν hρ; exact ⟨by linarith, by linarith⟩
    · exact absurd rfl hne
  · rintro ⟨rfl, rfl⟩
    refine ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [isDiagLPFeasible_iff]; refine ⟨by norm_num, by norm_num, fun m ↦ ?_⟩
    fin_cases m <;> simp <;> norm_num

/-- Non-vacuity witness for the 3-symbol commuting interior regime: on `(commBobChannel,
commEveChannel)` at $R = 1, \Theta = 1/8$, the interior vertex set is nonempty, the strict
feasibility inequality holds, and $C_{\mathrm{SIC}} = 17/48$ is strictly smaller than
$\min(\lambda_{\max}^{\perp}(V) R, \eta_{\mathrm{loc}}^{\mathrm{sec}} \Theta) = 1/2$. -/
theorem comm_interior_regime_strict_witness :
    let pX := PMF.uniformFintype (Fin 3)
    let V := dtmGram pX commBobChannel; let Λ := dtmGram pX commEveChannel
    let dV : Fin 2 → ℝ := ![9 / 16, 1 / 4]; let dΛ : Fin 2 → ℝ := ![1 / 4, 1 / 16]
    (lpInterVertices dΛ dV).Nonempty ∧ maxEigOnPerturb pX V = 9 / 16 ∧
    secretLocalContractionCoeff pX V Λ = 4 ∧
    maxEigOnPerturb pX V > ((1 / 8 : ℝ) / 1) * maxGenEigOnPerturb pX V Λ ∧
    approxLocalSecrecyCapacity (Fin 3) pX V Λ 1 1 (1 / 8) = 17 / 48 ∧
    approxLocalSecrecyCapacity (Fin 3) pX V Λ 1 1 (1 / 8) <
      min (maxEigOnPerturb pX V * 1) (secretLocalContractionCoeff pX V Λ * (1 / 8)) := by
  obtain ⟨_, _, _, _, hΛpos, ho, honb, hsp, he_V, he_Λ⟩ := comm_channels_hypotheses_and_eigenbasis
  let pX := PMF.uniformFintype (Fin 3)
  let V := dtmGram pX commBobChannel; let Λ := dtmGram pX commEveChannel
  let dV : Fin 2 → ℝ := ![9 / 16, 1 / 4]; let dΛ : Fin 2 → ℝ := ![1 / 4, 1 / 16]
  have hinter_ne : (lpInterVertices dΛ dV).Nonempty := by
    rw [comm_lpInterVertices_eq_singleton]; exact Set.singleton_nonempty _
  have hmaxV : maxEigOnPerturb pX V = 9 / 16 := by
    rw [maxEigOnPerturb_fin3_commBasis he_V]; norm_num
  have hsec : secretLocalContractionCoeff pX V Λ = 4 := by
    have hcap := lpLeakageCap_eq_secretLocalContractionCoeff_mul_of_commute (1 : ℝ)
      (dtmGram_isHermitian _ _) (dtmGram_isHermitian _ _) hΛpos ho honb hsp he_V he_Λ
    rw [lpLeakageCap_def, sup_fin2_eq, mul_one] at hcap
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hcap
    have hmax : max ((9 / 16 : ℝ) / (1 / 4)) ((1 / 4) / (1 / 16)) = 4 := by norm_num
    linarith
  have hmaxG : maxGenEigOnPerturb pX V Λ = 4 := by
    rw [← secretLocalContractionCoeff_eq_maxGenEigOnPerturb (dtmGram_isHermitian _ _)
      (dtmGram_isHermitian _ _) hΛpos, hsec]
  have hcap : approxLocalSecrecyCapacity (Fin 3) pX V Λ 1 1 (1 / 8) = 17 / 48 := by
    rw [approxLocalSecrecyCapacity_eq_min_regimes_of_commute (Fin 3)
        (by simp : 2 ≤ Fintype.card (Fin 3)) (dtmGram_posSemidef _ _) (dtmGram_isHermitian _ _)
        hΛpos one_ne_zero (by norm_num) (by norm_num) ho honb hsp he_V he_Λ hinter_ne,
      comm_lpInterVertices_eq_singleton, Set.image_singleton, csInf_singleton, hmaxV, hsec]
    norm_num
  exact ⟨hinter_ne, hmaxV, hsec, by rw [hmaxV, hmaxG]; norm_num, hcap,
    by rw [hcap, hmaxV, hsec]; norm_num⟩

end CommutingInteriorWitness

end Papers.arxiv_2510_13661

end
