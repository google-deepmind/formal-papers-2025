module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Medyakov, Gleb Molodtsov, Grigoriy
   Evseev, Egor Petrov, Aleksandr Beznosikov, "Shuffling Heuristic in Variational Inequalities:
   Establishing New Convergence Guarantees", arXiv:2509.04133, https://arxiv.org/abs/2509.04133.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2509_04133.Setup

/-!
# Shuffling Extragradient with Variance Reduction

Variance-reduced Random Reshuffling (RR) and Shuffle Once (SO) proximal extragradient methods for
finite-sum composite variational inequalities, linear Lyapunov convergence, and uncoupled-parameter
counterexamples under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_04133.vrBar`, `Papers.arxiv_2509_04133.vrHalfStep`,
  `Papers.arxiv_2509_04133.vrEstimator`, `Papers.arxiv_2509_04133.vrNextZ`,
  `Papers.arxiv_2509_04133.vrNextOmega`, `Papers.arxiv_2509_04133.vrStepDet`,
  `Papers.arxiv_2509_04133.vrTrajectoryDet`, `Papers.arxiv_2509_04133.rrVRRunDet`,
  `Papers.arxiv_2509_04133.soVRRunDet`: deterministic state transitions and trajectories of the
  variance-reduced shuffling proximal extragradient method.
* `Papers.arxiv_2509_04133.bernoulliSeqPMF`, `Papers.arxiv_2509_04133.rrVRSamplePMF`,
  `Papers.arxiv_2509_04133.soVRSamplePMF`, `Papers.arxiv_2509_04133.vrStepPMF`,
  `Papers.arxiv_2509_04133.rrVRPMF`, `Papers.arxiv_2509_04133.soVRPMF`: finite-support product
  sample-space distributions and pushforward iterate distributions on `H × H`.
* `Papers.arxiv_2509_04133.vrPotential`, `Papers.arxiv_2509_04133.vrWeightedPotential`,
  `Papers.arxiv_2509_04133.norm_vrNextZ_sub_sq_le`,
  `Papers.arxiv_2509_04133.rrVR_convergence`, `Papers.arxiv_2509_04133.soVR_convergence`,
  `Papers.arxiv_2509_04133.rrVR_weighted_convergence`,
  `Papers.arxiv_2509_04133.soVR_weighted_convergence`: unweighted and weighted Lyapunov
  potentials, deterministic one-step contraction, and multi-epoch RR/SO linear convergence.
* `Papers.arxiv_2509_04133.vr_uncoupled_alpha_counterexample_n1`,
  `Papers.arxiv_2509_04133.vr_uncoupled_alpha_counterexample_n2`,
  `Papers.arxiv_2509_04133.vr_small_alpha_counterexample`: counterexamples demonstrating
  failure of unweighted potential contraction when `α ∈ (0, 1)` is not coupled to `1 - p` and
  necessity of `γ ≤ 2 * α / μ` when `α < 1 / 13`.

## Source correspondence

Read against `brainlab.tex` (`arXiv:2509.04133`):

* Algorithm 3 (`brainlab.tex:277–300`) and Appendix D Bernoulli update (`brainlab.tex:804–806`):
  `vrBar`, `vrHalfStep`, `vrEstimator`, `vrNextZ`, `vrNextOmega`, `vrStepDet`, `vrTrajectoryDet`,
  `vrEpochDet`, `rrVRRunDet`, `soVRRunDet`, `bernoulliSeqPMF`, `rrVRSamplePMF`, `soVRSamplePMF`,
  `vrStepPMF`, `rrVRPMF`, `soVRPMF`, `pmfExpect_rrVRPMF_eq_tsum`, `pmfExpect_soVRPMF_eq_tsum`,
  `pmfExpect_rrVRSamplePMF_eq_integral`, `pmfExpect_soVRSamplePMF_eq_integral`,
  `pmfExpect_vrNextOmega_norm_sq`.
* Theorem 2 and Appendix D (`brainlab.tex:306–313, 701–821`, Eqs. (14)–(15)): `vrPotential`,
  `vrWeightedPotential`, `norm_vrNextZ_sub_sq_le`, `norm_vrNextZ_sub_sq_le_of_alpha_ge`,
  `norm_vrNextZ_sub_sq_le_coupled`, `rrVR_partial_convergence`, `soVR_partial_convergence`,
  `rrVR_convergence`, `soVR_convergence`, `rrVR_weighted_convergence`,
  `soVR_weighted_convergence`.
* Uncoupled-parameter and small-`α` sharpness checks: `vr_uncoupled_alpha_counterexample_n1`,
  `vr_uncoupled_alpha_counterexample_n2`, `vr_small_alpha_counterexample`.

## Formalization Notes

* In `arXiv:2509.04133`, Algorithm 3 (`brainlab.tex:281`) introduces $\alpha \in (0, 1)$
  as a free algorithm parameter, and Theorem 2 (`brainlab.tex:306–313, 702–706`) states the
  unweighted Lyapunov bound $V_S^n \le (1 - \gamma \mu / 4)^T V_0^0$ under
  $\gamma \le (1 - \alpha)\mu / (6 L^2)$ and $p = 1 / n$ without stating the coupling
  $\alpha = 1 - p$ (nor $n \ge 2$) substituted at `brainlab.tex:812` of Appendix D. When
  $\alpha \ne 1 - p$ (for instance $n = 2, p = 1 / 2, \alpha = 9 / 10$, or $n = 1, p = 1$ where
  $1 - p = 0 \notin (0, 1)$), the unweighted bound does not hold
  (`vr_uncoupled_alpha_counterexample_n2`, `vr_uncoupled_alpha_counterexample_n1`); in addition,
  dropping $(\gamma \mu / 2 - \alpha)\|z_s^{t+1/2} - z_s^t\|^2$ at `brainlab.tex:791` uses
  $\gamma \mu \le 2\alpha$ (`vr_small_alpha_counterexample`), which holds automatically when
  $\alpha \ge 1 / 13$ and in particular whenever $\alpha = 1 - 1 / n$ with $n \ge 2$. Both the
  coupled unweighted theorem (`rrVR_convergence`, `soVR_convergence`) and the general weighted
  potential bound (`rrVR_weighted_convergence`, `soVR_weighted_convergence`) are formalized here.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_04133

/-! ### Variance-reduced shuffling extragradient updates, sample spaces, and potentials -/

section VRAlgorithmDefs

variable {H : Type*}

/-- Convex combination anchor $\overline{z} = \alpha z + (1 - \alpha)\omega$. -/
@[expose] def vrBar [AddCommGroup H] [Module ℝ H] (α : ℝ) (z ω : H) : H := α • z + (1 - α) • ω
/-- Defining formula for `vrBar`. -/
theorem vrBar_def [AddCommGroup H] [Module ℝ H] (α : ℝ) (z ω : H) :
    vrBar α z ω = α • z + (1 - α) • ω := rfl
@[simp, grind =] theorem vrBar_apply [AddCommGroup H] [Module ℝ H] (α : ℝ) (z ω : H) :
    vrBar α z ω = α • z + (1 - α) • ω := rfl
/-- Variance-reduced extragradient half-step
$z^{t+1/2} = \mathrm{prox}_{\gamma g}(\overline{z} - \gamma F(\omega))$. -/
@[expose] def vrHalfStep [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) (z ω : H) : H :=
  proxStep g γ (vrBar α z ω - γ • finiteSumOp F ω)
/-- Defining formula for `vrHalfStep`. -/
theorem vrHalfStep_def [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) (z ω : H) :
    vrHalfStep F g γ α z ω = proxStep g γ (vrBar α z ω - γ • finiteSumOp F ω) := rfl
/-- Variance-reduced operator estimator
$\hat{F}_i(z^{t+1/2}) = F_i(z^{t+1/2}) - F_i(\omega) + F(\omega)$ at component index `i`. -/
@[expose] def vrEstimator [AddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H) (i : Fin n)
    (ω zHalf : H) : H := F i zHalf - F i ω + finiteSumOp F ω
/-- Defining formula for `vrEstimator`. -/
theorem vrEstimator_def [AddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H) (i : Fin n)
    (ω zHalf : H) : vrEstimator F i ω zHalf = F i zHalf - F i ω + finiteSumOp F ω := rfl
/-- Pointwise evaluation of `vrEstimator`. -/
@[simp, grind =] theorem vrEstimator_apply [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (i : Fin n) (ω zHalf : H) :
    vrEstimator F i ω zHalf = F i zHalf - F i ω + finiteSumOp F ω := rfl
/-- At deterministic `ω, zHalf`, `vrEstimator F (π t) ω zHalf` under `uniformPermPMF n` is an
unbiased estimator of `finiteSumOp F zHalf`. -/
theorem pmfVecExpect_uniformPermPMF_vrEstimator [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (t : Fin n) (ω zHalf : H) :
    pmfVecExpect (uniformPermPMF n) (fun π ↦ vrEstimator F (π t) ω zHalf) =
      finiteSumOp F zHalf := by
  simp only [vrEstimator_def]
  rw [pmfVecExpect_add, pmfVecExpect_sub, pmfVecExpect_uniformPermPMF_apply_op,
    pmfVecExpect_uniformPermPMF_apply_op, pmfVecExpect_const, sub_add_cancel]
/-- Variance-reduced extragradient full-step iterate
$z^{t+1} = \mathrm{prox}_{\gamma g}(\overline{z} - \gamma \hat{F}_i(z^{t+1/2}))$. -/
@[expose] def vrNextZ [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) (i : Fin n) (z ω : H) : H :=
  proxStep g γ (vrBar α z ω - γ • vrEstimator F i ω (vrHalfStep F g γ α z ω))
/-- Defining formula for `vrNextZ`. -/
theorem vrNextZ_def [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) (i : Fin n) (z ω : H) :
    vrNextZ F g γ α i z ω =
      proxStep g γ (vrBar α z ω - γ • vrEstimator F i ω (vrHalfStep F g γ α z ω)) := rfl
/-- Bernoulli snapshot update returning `z` on `true` and retaining `ω` on `false`. -/
@[expose] def vrNextOmega (z ω : H) (coin : Bool) : H := if coin then z else ω
/-- Defining formula for `vrNextOmega`. -/
theorem vrNextOmega_def (z ω : H) (coin : Bool) : vrNextOmega z ω coin = if coin then z else ω :=
  rfl
/-- Snapshot update on `true` selects `z`. -/
@[simp, grind =] theorem vrNextOmega_true (z ω : H) : vrNextOmega z ω true = z := rfl
/-- Snapshot update on `false` retains `ω`. -/
@[simp, grind =] theorem vrNextOmega_false (z ω : H) : vrNextOmega z ω false = ω := rfl
/-- Deterministic single-step joint transition `(z, ω) ↦ (z^{t+1}, ω^{t+1})`. -/
@[expose] def vrStepDet [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) (i : Fin n) (coin : Bool) (st : H × H) : H × H :=
  (vrNextZ F g γ α i st.1 st.2, vrNextOmega st.1 st.2 coin)
/-- Defining formula for `vrStepDet`. -/
theorem vrStepDet_def [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) (i : Fin n) (coin : Bool) (st : H × H) :
    vrStepDet F g γ α i coin st = (vrNextZ F g γ α i st.1 st.2, vrNextOmega st.1 st.2 coin) := rfl
/-- First component of `vrStepDet`. -/
@[simp, grind =] theorem vrStepDet_fst [NormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (g : H → EReal) (γ α : ℝ) (i : Fin n) (coin : Bool) (st : H × H) :
    (vrStepDet F g γ α i coin st).1 = vrNextZ F g γ α i st.1 st.2 := rfl
/-- Second component of `vrStepDet`. -/
@[simp, grind =] theorem vrStepDet_snd [NormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (g : H → EReal) (γ α : ℝ) (i : Fin n) (coin : Bool) (st : H × H) :
    (vrStepDet F g γ α i coin st).2 = vrNextOmega st.1 st.2 coin := rfl
/-- Deterministic `k`-step trajectory driven by `s : Fin k → Fin n × Bool`. -/
@[expose] def vrTrajectoryDet [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) : ∀ k : ℕ, (Fin k → Fin n × Bool) → H × H → H × H
  | 0, _, st => st
  | k + 1, s, st =>
      vrStepDet F g γ α (s (Fin.last k)).1 (s (Fin.last k)).2
        (vrTrajectoryDet F g γ α k (fun j ↦ s j.castSucc) st)
/-- Zero-step trajectory identity for `vrTrajectoryDet`. -/
@[simp, grind =] theorem vrTrajectoryDet_zero [NormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (g : H → EReal) (γ α : ℝ) (s : Fin 0 → Fin n × Bool) (st : H × H) :
    vrTrajectoryDet F g γ α 0 s st = st := rfl
/-- One-step unfolding of `vrTrajectoryDet` at step `k + 1`. -/
@[simp, grind =] theorem vrTrajectoryDet_succ [NormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (g : H → EReal) (γ α : ℝ) (k : ℕ) (s : Fin (k + 1) → Fin n × Bool)
    (st : H × H) :
    vrTrajectoryDet F g γ α (k + 1) s st =
      vrStepDet F g γ α (s (Fin.last k)).1 (s (Fin.last k)).2
        (vrTrajectoryDet F g γ α k (fun j ↦ s j.castSucc) st) := rfl
/-- Deterministic intra-epoch prefix of `r` steps (`r ≤ n`) under `π` and `coins`. -/
@[expose] def vrEpochPrefixDet [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) (π : Equiv.Perm (Fin n)) (coins : Fin n → Bool) (r : ℕ)
    (hr : r ≤ n) (st : H × H) : H × H :=
  vrTrajectoryDet F g γ α r
    (fun j ↦ (π ⟨j.1, j.2.trans_le hr⟩, coins ⟨j.1, j.2.trans_le hr⟩)) st
/-- Deterministic full-epoch transition (`n` inner steps) under `π` and `coins`. -/
@[expose] def vrEpochDet [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) (π : Equiv.Perm (Fin n)) (coins : Fin n → Bool) (st : H × H) :
    H × H :=
  vrTrajectoryDet F g γ α n (fun j ↦ (π j, coins j)) st
/-- Defining formula for `vrEpochDet`. -/
theorem vrEpochDet_def [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) (π : Equiv.Perm (Fin n)) (coins : Fin n → Bool) (st : H × H) :
    vrEpochDet F g γ α π coins st = vrTrajectoryDet F g γ α n (fun j ↦ (π j, coins j)) st := rfl
/-- A prefix of length `n` equals the full epoch `vrEpochDet`. -/
@[simp] theorem vrEpochPrefixDet_self [NormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (g : H → EReal) (γ α : ℝ) (π : Equiv.Perm (Fin n))
    (coins : Fin n → Bool) (st : H × H) :
    vrEpochPrefixDet F g γ α π coins n le_rfl st = vrEpochDet F g γ α π coins st := rfl
/-- Deterministic `S`-epoch execution of Random Reshuffling (RR) variance-reduced extragradient. -/
@[expose] def rrVRRunDet [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) : ∀ S : ℕ, (Fin S → Equiv.Perm (Fin n) × (Fin n → Bool)) →
    H × H → H × H
  | 0, _, st => st
  | S + 1, ωs, st =>
      let ep := ωs (Fin.last S)
      vrEpochDet F g γ α ep.1 ep.2 (rrVRRunDet F g γ α S (fun s ↦ ωs s.castSucc) st)
/-- Zero-epoch identity for `rrVRRunDet`. -/
@[simp, grind =] theorem rrVRRunDet_zero [NormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (g : H → EReal) (γ α : ℝ)
    (ωs : Fin 0 → Equiv.Perm (Fin n) × (Fin n → Bool)) (st : H × H) :
    rrVRRunDet F g γ α 0 ωs st = st := rfl
/-- Succ-epoch unfolding for `rrVRRunDet`. -/
@[simp, grind =] theorem rrVRRunDet_succ [NormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (g : H → EReal) (γ α : ℝ) (S : ℕ)
    (ωs : Fin (S + 1) → Equiv.Perm (Fin n) × (Fin n → Bool)) (st : H × H) :
    rrVRRunDet F g γ α (S + 1) ωs st =
      vrEpochDet F g γ α (ωs (Fin.last S)).1 (ωs (Fin.last S)).2
        (rrVRRunDet F g γ α S (fun s ↦ ωs s.castSucc) st) := rfl
/-- Deterministic `S`-epoch execution under fixed permutation `π` and coin array `css`. -/
def vrEpochsWithPermDet [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) (π : Equiv.Perm (Fin n)) :
    ∀ S : ℕ, (Fin S → Fin n → Bool) → H × H → H × H
  | 0, _, st => st
  | S + 1, css, st =>
      vrEpochDet F g γ α π (css (Fin.last S))
        (vrEpochsWithPermDet F g γ α π S (fun s ↦ css s.castSucc) st)
/-- Deterministic `S`-epoch execution of Shuffle Once (SO) variance-reduced extragradient. -/
@[expose] def soVRRunDet [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) (S : ℕ) (ωs : Equiv.Perm (Fin n) × (Fin S → Fin n → Bool))
    (st : H × H) : H × H :=
  vrEpochsWithPermDet F g γ α ωs.1 S ωs.2 st
/-- Defining formula for `soVRRunDet`. -/
theorem soVRRunDet_def [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) (S : ℕ) (ωs : Equiv.Perm (Fin n) × (Fin S → Fin n → Bool))
    (st : H × H) : soVRRunDet F g γ α S ωs st = vrEpochsWithPermDet F g γ α ωs.1 S ωs.2 st := rfl
/-- State $(z_S^r, \omega_S^r)$ of RR-VR after `S` full epochs and `r ≤ n` inner steps. -/
def rrVRPartialRunDet [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) (S r : ℕ) (hr : r ≤ n)
    (ωs : Fin (S + 1) → Equiv.Perm (Fin n) × (Fin n → Bool)) (st : H × H) : H × H :=
  let ep := ωs (Fin.last S)
  vrEpochPrefixDet F g γ α ep.1 ep.2 r hr (rrVRRunDet F g γ α S (fun s ↦ ωs s.castSucc) st)
/-- State $(z_S^r, \omega_S^r)$ of SO-VR after `S` full epochs and `r ≤ n` inner steps. -/
def soVRPartialRunDet [NormedAddCommGroup H] [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α : ℝ) (S r : ℕ) (hr : r ≤ n)
    (ωs : Equiv.Perm (Fin n) × (Fin (S + 1) → Fin n → Bool)) (st : H × H) : H × H :=
  vrEpochPrefixDet F g γ α ωs.1 (ωs.2 (Fin.last S)) r hr
    (vrEpochsWithPermDet F g γ α ωs.1 S (fun s ↦ ωs.2 s.castSucc) st)
end VRAlgorithmDefs

/-! ### Product Bernoulli and shuffling sample-space PMFs and Lyapunov expectations -/

section VRStochasticInfrastructure

/-- Product `PMF` of `k` independent `Bool` coin flips with parameter `p` (`0 ≤ p ≤ 1`). -/
@[expose] def bernoulliSeqPMF (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : ∀ k : ℕ, PMF (Fin k → Bool)
  | 0 => PMF.pure Fin.elim0
  | k + 1 =>
      (bernoulliSeqPMF p hp₀ hp₁ k).bind fun bs ↦
        (bernoulliBoolPMF p hp₀ hp₁).map fun b ↦ Fin.snoc bs b
/-- Zero-length `bernoulliSeqPMF`. -/
@[simp, grind =] theorem bernoulliSeqPMF_zero (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    bernoulliSeqPMF p hp₀ hp₁ 0 = PMF.pure Fin.elim0 := rfl
/-- Succ-length unfolding of `bernoulliSeqPMF`. -/
@[simp, grind =] theorem bernoulliSeqPMF_succ (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ) :
    bernoulliSeqPMF p hp₀ hp₁ (k + 1) =
      (bernoulliSeqPMF p hp₀ hp₁ k).bind fun bs ↦
        (bernoulliBoolPMF p hp₀ hp₁).map fun b ↦ Fin.snoc bs b := rfl
/-- Marginalizing `bernoulliSeqPMF p hp₀ hp₁ m` onto a prefix of length `r ≤ m` recovers
`bernoulliSeqPMF p hp₀ hp₁ r`. -/
theorem pmfExpect_bernoulliSeqPMF_prefix (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {r m : ℕ}
    (hr : r ≤ m) (f : (Fin r → Bool) → ℝ) :
    pmfExpect (bernoulliSeqPMF p hp₀ hp₁ m) (fun cs ↦ f (fun j ↦ cs ⟨j.1, j.2.trans_le hr⟩)) =
      pmfExpect (bernoulliSeqPMF p hp₀ hp₁ r) f := by
  induction m with
  | zero => obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr; rfl
  | succ m ih =>
    rcases Nat.of_le_succ hr with hrm | rfl
    · rw [bernoulliSeqPMF_succ, pmfExpect_bind]
      have hstep : ∀ bs : Fin m → Bool,
          pmfExpect ((bernoulliBoolPMF p hp₀ hp₁).map fun b ↦ Fin.snoc bs b)
            (fun (cs : Fin (m + 1) → Bool) ↦ f (fun j ↦ cs ⟨j.1, j.2.trans_le hr⟩)) =
          f (fun j ↦ bs ⟨j.1, j.2.trans_le hrm⟩) := fun bs ↦ by
        rw [pmfExpect_map]
        have hfun : (fun b : Bool ↦ f (fun j : Fin r ↦
            (Fin.snoc bs b : Fin (m + 1) → Bool) ⟨j.1, j.2.trans_le hr⟩)) =
            fun _ ↦ f (fun j ↦ bs ⟨j.1, j.2.trans_le hrm⟩) := by
          ext b; congr 1; ext j
          exact Fin.snoc_castSucc (α := fun _ ↦ Bool) b bs ⟨j.1, j.2.trans_le hrm⟩
        rw [Function.comp_def, hfun, pmfExpect_const]
      rw [pmfExpect_def, Finset.sum_congr rfl fun bs _ ↦ by rw [hstep bs], ← pmfExpect_def]
      exact ih hrm
    · rfl
/-- Single-epoch RR-VR sample distribution on `Equiv.Perm (Fin n) × (Fin n → Bool)`. -/
@[expose] def rrVREpochSamplePMF (n : ℕ) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    PMF (Equiv.Perm (Fin n) × (Fin n → Bool)) :=
  (uniformPermPMF n).bind fun π ↦ (bernoulliSeqPMF p hp₀ hp₁ n).map fun cs ↦ (π, cs)
/-- Defining formula for `rrVREpochSamplePMF`. -/
theorem rrVREpochSamplePMF_def (n : ℕ) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    rrVREpochSamplePMF n p hp₀ hp₁ =
      (uniformPermPMF n).bind fun π ↦ (bernoulliSeqPMF p hp₀ hp₁ n).map fun cs ↦ (π, cs) := rfl
/-- `S`-epoch independent RR-VR sample distribution on
`Fin S → Equiv.Perm (Fin n) × (Fin n → Bool)`. -/
def rrVRSamplePMF (n : ℕ) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∀ S : ℕ, PMF (Fin S → Equiv.Perm (Fin n) × (Fin n → Bool))
  | 0 => PMF.pure Fin.elim0
  | S + 1 =>
      (rrVRSamplePMF n p hp₀ hp₁ S).bind fun ωs ↦
        (rrVREpochSamplePMF n p hp₀ hp₁).map fun ep ↦ Fin.snoc ωs ep
/-- `S`-epoch independent coin array distribution on `Fin S → Fin n → Bool`. -/
def vrEpochCoinsPMF (n : ℕ) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∀ S : ℕ, PMF (Fin S → Fin n → Bool)
  | 0 => PMF.pure Fin.elim0
  | S + 1 =>
      (vrEpochCoinsPMF n p hp₀ hp₁ S).bind fun css ↦
        (bernoulliSeqPMF p hp₀ hp₁ n).map fun cs ↦ Fin.snoc css cs
/-- `S`-epoch SO-VR sample distribution on `Equiv.Perm (Fin n) × (Fin S → Fin n → Bool)`. -/
@[expose] def soVRSamplePMF (n : ℕ) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (S : ℕ) :
    PMF (Equiv.Perm (Fin n) × (Fin S → Fin n → Bool)) :=
  (uniformPermPMF n).bind fun π ↦ (vrEpochCoinsPMF n p hp₀ hp₁ S).map fun css ↦ (π, css)
/-- Defining formula for `soVRSamplePMF`. -/
theorem soVRSamplePMF_def (n : ℕ) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (S : ℕ) :
    soVRSamplePMF n p hp₀ hp₁ S =
      (uniformPermPMF n).bind fun π ↦
        (vrEpochCoinsPMF n p hp₀ hp₁ S).map fun css ↦ (π, css) := rfl

section StatePMFs
variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
/-- Single-step pushforward state distribution on `H × H` given `i` and `(z, ω)`. -/
@[expose] def vrStepPMF {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ α p : ℝ) (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (i : Fin n) (z ω : H) : PMF (H × H) :=
  (bernoulliBoolPMF p hp₀ hp₁).map fun b ↦ vrStepDet F g γ α i b (z, ω)
/-- Defining formula for `vrStepPMF`. -/
theorem vrStepPMF_def {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ α p : ℝ) (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (i : Fin n) (z ω : H) :
    vrStepPMF F g γ α p hp₀ hp₁ i z ω =
      (bernoulliBoolPMF p hp₀ hp₁).map fun b ↦ vrStepDet F g γ α i b (z, ω) := rfl
/-- Single-epoch pushforward state distribution on `H × H` for fixed permutation `π`. -/
@[expose] def vrEpochPMF {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ α p : ℝ) (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (π : Equiv.Perm (Fin n)) (st : H × H) : PMF (H × H) :=
  (bernoulliSeqPMF p hp₀ hp₁ n).map fun cs ↦ vrEpochDet F g γ α π cs st
/-- Defining formula for `vrEpochPMF`. -/
theorem vrEpochPMF_def {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ α p : ℝ) (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (π : Equiv.Perm (Fin n)) (st : H × H) :
    vrEpochPMF F g γ α p hp₀ hp₁ π st =
      (bernoulliSeqPMF p hp₀ hp₁ n).map fun cs ↦ vrEpochDet F g γ α π cs st := rfl
/-- `S`-epoch RR-VR pushforward state distribution on `H × H`. -/
@[expose] def rrVRPMF {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ α p : ℝ) (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (S : ℕ) (st : H × H) : PMF (H × H) :=
  (rrVRSamplePMF n p hp₀ hp₁ S).map fun ωs ↦ rrVRRunDet F g γ α S ωs st
/-- Defining formula for `rrVRPMF`. -/
theorem rrVRPMF_def {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ α p : ℝ) (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (S : ℕ) (st : H × H) :
    rrVRPMF F g γ α p hp₀ hp₁ S st =
      (rrVRSamplePMF n p hp₀ hp₁ S).map fun ωs ↦ rrVRRunDet F g γ α S ωs st := rfl
/-- `S`-epoch SO-VR pushforward state distribution on `H × H`. -/
@[expose] def soVRPMF {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ α p : ℝ) (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (S : ℕ) (st : H × H) : PMF (H × H) :=
  (soVRSamplePMF n p hp₀ hp₁ S).map fun ωs ↦ soVRRunDet F g γ α S ωs st
/-- `soVRPMF` Defining formula. -/
theorem soVRPMF_def {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ α p : ℝ) (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (S : ℕ) (st : H × H) :
    soVRPMF F g γ α p hp₀ hp₁ S st =
      (soVRSamplePMF n p hp₀ hp₁ S).map fun ωs ↦ soVRRunDet F g γ α S ωs st := rfl
/-- Single-step Bernoulli expectation equals the `tsum` against `vrStepPMF`. -/
theorem pmfExpect_vrStepPMF_eq_tsum {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ α p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (i : Fin n) (z ω : H) (φ : H × H → ℝ) :
    pmfExpect (bernoulliBoolPMF p hp₀ hp₁) (fun b ↦ φ (vrStepDet F g γ α i b (z, ω))) =
      ∑' st : H × H, (vrStepPMF F g γ α p hp₀ hp₁ i z ω st).toReal * φ st :=
  pmfExpect_eq_tsum_map _ _ φ
/-- Single-epoch Bernoulli expectation equals the `tsum` against `vrEpochPMF`. -/
theorem pmfExpect_vrEpochPMF_eq_tsum {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ α p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (π : Equiv.Perm (Fin n)) (st₀ : H × H) (φ : H × H → ℝ) :
    pmfExpect (bernoulliSeqPMF p hp₀ hp₁ n) (fun cs ↦ φ (vrEpochDet F g γ α π cs st₀)) =
      ∑' st : H × H, (vrEpochPMF F g γ α p hp₀ hp₁ π st₀ st).toReal * φ st :=
  pmfExpect_eq_tsum_map _ _ φ
/-- `S`-epoch RR-VR expectation equals the `tsum` against `rrVRPMF`. -/
theorem pmfExpect_rrVRPMF_eq_tsum {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ α p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (S : ℕ) (st₀ : H × H) (φ : H × H → ℝ) :
    pmfExpect (rrVRSamplePMF n p hp₀ hp₁ S) (fun ωs ↦ φ (rrVRRunDet F g γ α S ωs st₀)) =
      ∑' st : H × H, (rrVRPMF F g γ α p hp₀ hp₁ S st₀ st).toReal * φ st :=
  pmfExpect_eq_tsum_map _ _ φ
/-- `S`-epoch RR-VR expectation equals the Bochner integral over `(rrVRSamplePMF n p hp₀ hp₁ S)`. -/
theorem pmfExpect_rrVRSamplePMF_eq_integral {n : ℕ} (F : Fin n → H → H) (g : H → EReal)
    (γ α p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (S : ℕ)
    [MeasurableSpace (Fin S → Equiv.Perm (Fin n) × (Fin n → Bool))]
    [MeasurableSingletonClass (Fin S → Equiv.Perm (Fin n) × (Fin n → Bool))]
    (st₀ : H × H) (φ : H × H → ℝ) :
    pmfExpect (rrVRSamplePMF n p hp₀ hp₁ S) (fun ωs ↦ φ (rrVRRunDet F g γ α S ωs st₀)) =
      ∫ ωs, φ (rrVRRunDet F g γ α S ωs st₀) ∂(rrVRSamplePMF n p hp₀ hp₁ S).toMeasure :=
  pmfExpect_eq_integral (rrVRSamplePMF n p hp₀ hp₁ S) _
/-- `S`-epoch SO-VR expectation equals the `tsum` against `soVRPMF`. -/
theorem pmfExpect_soVRPMF_eq_tsum {n : ℕ} (F : Fin n → H → H) (g : H → EReal) (γ α p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (S : ℕ) (st₀ : H × H) (φ : H × H → ℝ) :
    pmfExpect (soVRSamplePMF n p hp₀ hp₁ S) (fun ωs ↦ φ (soVRRunDet F g γ α S ωs st₀)) =
      ∑' st : H × H, (soVRPMF F g γ α p hp₀ hp₁ S st₀ st).toReal * φ st :=
  pmfExpect_eq_tsum_map _ _ φ
/-- `S`-epoch SO-VR expectation equals the Bochner integral over `(soVRSamplePMF n p hp₀ hp₁ S)`. -/
theorem pmfExpect_soVRSamplePMF_eq_integral {n : ℕ} (F : Fin n → H → H) (g : H → EReal)
    (γ α p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (S : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n) × (Fin S → Fin n → Bool))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n) × (Fin S → Fin n → Bool))]
    (st₀ : H × H) (φ : H × H → ℝ) :
    pmfExpect (soVRSamplePMF n p hp₀ hp₁ S) (fun ωs ↦ φ (soVRRunDet F g γ α S ωs st₀)) =
      ∫ ωs, φ (soVRRunDet F g γ α S ωs st₀) ∂(soVRSamplePMF n p hp₀ hp₁ S).toMeasure :=
  pmfExpect_eq_integral (soVRSamplePMF n p hp₀ hp₁ S) _
end StatePMFs

section Potentials
variable {H : Type*} [NormedAddCommGroup H]
/-- Unweighted Lyapunov potential $V(z, \omega) = \|z - z^*\|^2 + \|\omega - z^*\|^2$. -/
@[expose] def vrPotential (zStar : H) (st : H × H) : ℝ := ‖st.1 - zStar‖ ^ 2 + ‖st.2 - zStar‖ ^ 2
/-- Defining formula for `vrPotential`. -/
theorem vrPotential_def (zStar : H) (st : H × H) :
    vrPotential zStar st = ‖st.1 - zStar‖ ^ 2 + ‖st.2 - zStar‖ ^ 2 := rfl
/-- Evaluation of `vrPotential` on a pair `(z, ω)`. -/
@[simp, grind =] theorem vrPotential_mk (zStar z ω : H) :
    vrPotential zStar (z, ω) = ‖z - zStar‖ ^ 2 + ‖ω - zStar‖ ^ 2 := rfl
/-- Nonnegativity of `vrPotential`. -/
theorem vrPotential_nonneg (zStar : H) (st : H × H) : 0 ≤ vrPotential zStar st := by
  rw [vrPotential_def]; positivity
/-- Weighted Lyapunov potential
$W_{\alpha, p}(z, \omega) = \|z - z^*\|^2 + \frac{1 - \alpha}{p}\|\omega - z^*\|^2$. -/
@[expose] def vrWeightedPotential (α p : ℝ) (zStar : H) (st : H × H) : ℝ :=
  ‖st.1 - zStar‖ ^ 2 + ((1 - α) / p) * ‖st.2 - zStar‖ ^ 2
/-- Defining formula for `vrWeightedPotential`. -/
theorem vrWeightedPotential_def (α p : ℝ) (zStar : H) (st : H × H) :
    vrWeightedPotential α p zStar st =
      ‖st.1 - zStar‖ ^ 2 + ((1 - α) / p) * ‖st.2 - zStar‖ ^ 2 := rfl
/-- Evaluation of `vrWeightedPotential` on a pair `(z, ω)`. -/
@[simp, grind =] theorem vrWeightedPotential_mk (α p : ℝ) (zStar z ω : H) :
    vrWeightedPotential α p zStar (z, ω) =
      ‖z - zStar‖ ^ 2 + ((1 - α) / p) * ‖ω - zStar‖ ^ 2 := rfl
/-- Nonnegativity of `vrWeightedPotential` when `α ≤ 1` and `0 ≤ p`. -/
theorem vrWeightedPotential_nonneg {α p : ℝ} (hα : α ≤ 1) (hp : 0 ≤ p) (zStar : H) (st : H × H) :
    0 ≤ vrWeightedPotential α p zStar st := by
  rw [vrWeightedPotential_def]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg (sub_nonneg.2 hα) hp) (sq_nonneg _))
/-- Under `α = 1 - p` with `p ≠ 0`, `vrWeightedPotential` coincides with `vrPotential`. -/
theorem vrWeightedPotential_one_sub {p : ℝ} (hp : p ≠ 0) (zStar : H) (st : H × H) :
    vrWeightedPotential (1 - p) p zStar st = vrPotential zStar st := by
  rw [vrWeightedPotential_def, vrPotential_def, sub_sub_cancel, div_self hp, one_mul]
/-- Exact Bernoulli expectation of `‖vrNextOmega z ω b - zStar‖ ^ 2`. -/
theorem pmfExpect_vrNextOmega_norm_sq (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (zStar z ω : H) :
    pmfExpect (bernoulliBoolPMF p hp₀ hp₁) (fun b ↦ ‖vrNextOmega z ω b - zStar‖ ^ 2) =
      p * ‖z - zStar‖ ^ 2 + (1 - p) * ‖ω - zStar‖ ^ 2 := by simp
/-- Exact one-step conditional expectation of `vrPotential` under `bernoulliBoolPMF`. -/
theorem pmfExpect_vrStepDet_vrPotential [Module ℝ H] {n : ℕ} (F : Fin n → H → H) (g : H → EReal)
    (γ α p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (i : Fin n) (zStar : H) (st : H × H) :
    pmfExpect (bernoulliBoolPMF p hp₀ hp₁) (fun b ↦ vrPotential zStar (vrStepDet F g γ α i b st)) =
      ‖vrNextZ F g γ α i st.1 st.2 - zStar‖ ^ 2 +
        p * ‖st.1 - zStar‖ ^ 2 + (1 - p) * ‖st.2 - zStar‖ ^ 2 := by
  rw [pmfExpect_bernoulliBoolPMF]
  simp only [vrStepDet_def, vrPotential_mk, vrNextOmega_true, vrNextOmega_false]; ring
/-- Exact one-step conditional expectation of `vrWeightedPotential` under `bernoulliBoolPMF`. -/
theorem pmfExpect_vrStepDet_vrWeightedPotential [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (i : Fin n) (zStar : H) (st : H × H) :
    pmfExpect (bernoulliBoolPMF p hp₀ hp₁)
        (fun b ↦ vrWeightedPotential α p zStar (vrStepDet F g γ α i b st)) =
      ‖vrNextZ F g γ α i st.1 st.2 - zStar‖ ^ 2 +
        ((1 - α) / p) * (p * ‖st.1 - zStar‖ ^ 2 + (1 - p) * ‖st.2 - zStar‖ ^ 2) := by
  rw [pmfExpect_bernoulliBoolPMF]
  simp only [vrStepDet_def, vrWeightedPotential_mk, vrNextOmega_true, vrNextOmega_false]; ring
/-- Exact step-by-step recursion for `pmfExpect` of `vrPotential` along `vrTrajectoryDet` for any
deterministic index sequence `idx : Fin (k + 1) → Fin n`. -/
theorem pmfExpect_bernoulliSeqPMF_vrTrajectoryDet_succ [Module ℝ H] {n : ℕ} (F : Fin n → H → H)
    (g : H → EReal) (γ α p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ) (idx : Fin (k + 1) → Fin n)
    (zStar : H) (st : H × H) :
    pmfExpect (bernoulliSeqPMF p hp₀ hp₁ (k + 1))
        (fun cs ↦ vrPotential zStar (vrTrajectoryDet F g γ α (k + 1) (fun j ↦ (idx j, cs j)) st)) =
      pmfExpect (bernoulliSeqPMF p hp₀ hp₁ k) (fun cs ↦
        let stK := vrTrajectoryDet F g γ α k (fun j ↦ (idx j.castSucc, cs j)) st
        ‖vrNextZ F g γ α (idx (Fin.last k)) stK.1 stK.2 - zStar‖ ^ 2 +
          p * ‖stK.1 - zStar‖ ^ 2 + (1 - p) * ‖stK.2 - zStar‖ ^ 2) := by
  rw [bernoulliSeqPMF_succ, pmfExpect_bind]
  refine Finset.sum_congr rfl fun cs _ ↦ ?_
  dsimp only
  congr 1; rw [pmfExpect_map]
  have hstep : (fun b : Bool ↦ vrPotential zStar
      (vrTrajectoryDet F g γ α (k + 1)
        (fun j ↦ (idx j, (Fin.snoc cs b : Fin (k + 1) → Bool) j)) st)) =
      fun b ↦ vrPotential zStar (vrStepDet F g γ α (idx (Fin.last k)) b
        (vrTrajectoryDet F g γ α k (fun j ↦ (idx j.castSucc, cs j)) st)) := by
    ext b; simp only [vrTrajectoryDet_succ, Fin.snoc_last, Fin.snoc_castSucc]
  rw [Function.comp_def, hstep, pmfExpect_vrStepDet_vrPotential]
end Potentials
end VRStochasticInfrastructure

/-! ### Deterministic one-step inequality, linear Lyapunov convergence, and counterexamples -/

section VRConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- Deterministic one-step contraction inequality for `vrNextZ` at any component index `i : Fin n`:
under `IsComponentLipschitz F L`, `IsComponentStronglyMonotone F μ`, `0 < γ`,
`γ ≤ (1 - α) * μ / (6 * L ^ 2)`, and `γ ≤ 2 * α / μ`,
`‖vrNextZ F g γ α i z ω - zStar‖ ^ 2 ≤
  (α - γ * μ / 4) * ‖z - zStar‖ ^ 2 + (1 - α - γ * μ / 4) * ‖ω - zStar‖ ^ 2`. -/
theorem norm_vrNextZ_sub_sq_le {n : ℕ} {F : Fin n → H → H} {g : H → EReal} {L μ γ α : ℝ}
    {zStar : H} (hn : 0 < n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ_pos : 0 < γ)
    (hγ_lip : γ ≤ (1 - α) * μ / (6 * L ^ 2)) (hγ_alpha : γ ≤ 2 * α / μ)
    (i : Fin n) (z ω : H) :
    ‖vrNextZ F g γ α i z ω - zStar‖ ^ 2 ≤
      (α - γ * μ / 4) * ‖z - zStar‖ ^ 2 + (1 - α - γ * μ / 4) * ‖ω - zStar‖ ^ 2 := by
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · have h1 : vrNextZ F g γ α i z ω - zStar = 0 := Subsingleton.elim _ _
    have h2 : z - zStar = 0 := Subsingleton.elim _ _
    have h3 : ω - zStar = 0 := Subsingleton.elim _ _
    simp [h1, h2, h3]
  have hμ_le_L : μ ≤ L := le_of_isComponentLipschitz_of_isComponentStronglyMonotone hn hL hμ
  set zBar : H := vrBar α z ω
  set zHalf : H := vrHalfStep F g γ α z ω
  set fHat : H := vrEstimator F i ω zHalf
  set zNext : H := vrNextZ F g γ α i z ω
  have hzHalf_top : g zHalf ≠ ⊤ := apply_proxStep_ne_top hproper hconv hlsc hγ_pos _
  have hzNext_top : g zNext ≠ ⊤ := apply_proxStep_ne_top hproper hconv hlsc hγ_pos _
  have hprox₁ := proxStep_sub_smul_variational_ineq hproper hconv hlsc hγ_pos zBar fHat
    hzStar.ne_top
  have hprox₂ := proxStep_sub_smul_variational_ineq hproper hconv hlsc hγ_pos zBar
    (finiteSumOp F ω) hzNext_top
  change γ * ((g zNext).toReal - (g zStar).toReal) ≤
    ⟪zNext - zBar + γ • fHat, zStar - zNext⟫_ℝ at hprox₁
  change γ * ((g zHalf).toReal - (g zNext).toReal) ≤
    ⟪zHalf - zBar + γ • finiteSumOp F ω, zNext - zHalf⟫_ℝ at hprox₂
  set T₁ : ℝ := ⟪zNext - zBar, zStar - zNext⟫_ℝ
  set T₂ : ℝ := ⟪zHalf - zBar, zNext - zHalf⟫_ℝ
  set T₃ : ℝ := γ * ⟪F i ω - F i zHalf, zNext - zHalf⟫_ℝ
  set T₄ : ℝ := γ * ⟪fHat, zStar - zHalf⟫_ℝ + γ * ((g zStar).toReal - (g zHalf).toReal)
  have hsum_T : 0 ≤ T₁ + T₂ + T₃ + T₄ := by
    have hsplit_inner : ⟪fHat, zStar - zNext⟫_ℝ + ⟪finiteSumOp F ω, zNext - zHalf⟫_ℝ =
        ⟪F i ω - F i zHalf, zNext - zHalf⟫_ℝ + ⟪fHat, zStar - zHalf⟫_ℝ := by
      have hz_split : zStar - zNext = (zStar - zHalf) - (zNext - zHalf) := by abel
      have hf_split : finiteSumOp F ω - fHat = F i ω - F i zHalf := by
        simp only [fHat, vrEstimator_def]; abel
      rw [hz_split, inner_sub_right, ← hf_split, inner_sub_left]; ring
    rw [inner_add_left, real_inner_smul_left] at hprox₁ hprox₂
    dsimp only [T₁, T₂, T₃, T₄]; nlinarith [hprox₁, hprox₂, hsplit_inner]
  have hT₁ : 2 * T₁ = α * ‖z - zStar‖ ^ 2 - ‖zNext - zStar‖ ^ 2 + (1 - α) * ‖ω - zStar‖ ^ 2 -
      α * ‖zNext - z‖ ^ 2 - (1 - α) * ‖zNext - ω‖ ^ 2 := by
    have hbar : zNext - zBar = α • (zNext - z) + (1 - α) • (zNext - ω) := by
      simp only [zBar, vrBar_def]; module
    have hp₁ := two_mul_inner_sub_eq_norm_sub_sq zNext z zStar
    have hp₂ := two_mul_inner_sub_eq_norm_sub_sq zNext ω zStar
    rw [norm_sub_rev zStar zNext] at hp₁ hp₂
    dsimp only [T₁]; rw [hbar, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hmul : 2 * (α * ⟪zNext - z, zStar - zNext⟫_ℝ + (1 - α) * ⟪zNext - ω, zStar - zNext⟫_ℝ) =
        α * (2 * ⟪zNext - z, zStar - zNext⟫_ℝ) +
        (1 - α) * (2 * ⟪zNext - ω, zStar - zNext⟫_ℝ) := by ring
    rw [hmul, hp₁, hp₂]; ring
  have hT₂ : 2 * T₂ = α * ‖zNext - z‖ ^ 2 - ‖zNext - zHalf‖ ^ 2 + (1 - α) * ‖zNext - ω‖ ^ 2 -
      α * ‖zHalf - z‖ ^ 2 - (1 - α) * ‖zHalf - ω‖ ^ 2 := by
    have hbar : zHalf - zBar = α • (zHalf - z) + (1 - α) • (zHalf - ω) := by
      simp only [zBar, vrBar_def]; module
    have hp₁ := two_mul_inner_sub_eq_norm_sub_sq zHalf z zNext
    have hp₂ := two_mul_inner_sub_eq_norm_sub_sq zHalf ω zNext
    rw [norm_sub_rev z zNext] at hp₁; rw [norm_sub_rev ω zNext] at hp₂
    dsimp only [T₂]; rw [hbar, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hmul : 2 * (α * ⟪zHalf - z, zNext - zHalf⟫_ℝ + (1 - α) * ⟪zHalf - ω, zNext - zHalf⟫_ℝ) =
        α * (2 * ⟪zHalf - z, zNext - zHalf⟫_ℝ) +
        (1 - α) * (2 * ⟪zHalf - ω, zNext - zHalf⟫_ℝ) := by ring
    rw [hmul, hp₁, hp₂]; ring
  set τ : ℝ := γ * μ
  have hτ_pos : 0 < τ := mul_pos hγ_pos hμ_pos
  have hT₃ : 2 * T₃ ≤ (γ ^ 2 * L ^ 2 / τ) * ‖zHalf - ω‖ ^ 2 + τ * ‖zNext - zHalf‖ ^ 2 := by
    have hyoung := two_mul_inner_le_div_add_mul_norm_sq
      (x := γ • (F i ω - F i zHalf)) (y := zNext - zHalf) hτ_pos
    rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow,
      norm_sub_rev (F i ω) (F i zHalf)] at hyoung
    have hlip := mul_le_mul_of_nonneg_left (hL.norm_sub_sq_le i zHalf ω)
      (div_nonneg (sq_nonneg γ) hτ_pos.le)
    dsimp only [T₃]
    calc 2 * (γ * ⟪F i ω - F i zHalf, zNext - zHalf⟫_ℝ)
        ≤ γ ^ 2 * ‖F i zHalf - F i ω‖ ^ 2 / τ + τ * ‖zNext - zHalf‖ ^ 2 := by linarith
      _ = (γ ^ 2 / τ) * ‖F i zHalf - F i ω‖ ^ 2 + τ * ‖zNext - zHalf‖ ^ 2 := by ring
      _ ≤ (γ ^ 2 / τ) * (L ^ 2 * ‖zHalf - ω‖ ^ 2) + τ * ‖zNext - zHalf‖ ^ 2 := by linarith
      _ = (γ ^ 2 * L ^ 2 / τ) * ‖zHalf - ω‖ ^ 2 + τ * ‖zNext - zHalf‖ ^ 2 := by ring
  have hT₄ : 2 * T₄ ≤ (4 * γ ^ 2 * L ^ 2 / τ) * ‖zHalf - ω‖ ^ 2 +
      (τ - 2 * γ * μ) * ‖zHalf - zStar‖ ^ 2 := by
    have hvi := hzStar.inner_add_sub_nonpos_of_isProper hproper hzHalf_top
    have hmono := inner_finiteSumOp_sub_ge hn hμ zHalf zStar
    have herr_norm : ‖fHat - finiteSumOp F zHalf‖ ^ 2 ≤ 4 * L ^ 2 * ‖zHalf - ω‖ ^ 2 := by
      have hdiff : fHat - finiteSumOp F zHalf =
          (F i zHalf - F i ω) - (finiteSumOp F zHalf - finiteSumOp F ω) := by
        simp only [fHat, vrEstimator_def]; abel
      have hle : ‖fHat - finiteSumOp F zHalf‖ ≤ 2 * L * ‖zHalf - ω‖ := by
        rw [hdiff]
        calc ‖(F i zHalf - F i ω) - (finiteSumOp F zHalf - finiteSumOp F ω)‖
            ≤ ‖F i zHalf - F i ω‖ + ‖finiteSumOp F zHalf - finiteSumOp F ω‖ := norm_sub_le _ _
          _ ≤ L * ‖zHalf - ω‖ + L * ‖zHalf - ω‖ :=
              add_le_add (hL i zHalf ω) (norm_finiteSumOp_sub_le hn hL zHalf ω)
          _ = 2 * L * ‖zHalf - ω‖ := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      linarith [show (2 * L * ‖zHalf - ω‖) ^ 2 = 4 * L ^ 2 * ‖zHalf - ω‖ ^ 2 by ring]
    have hyoung := two_mul_inner_le_div_add_mul_norm_sq
      (x := γ • (fHat - finiteSumOp F zHalf)) (y := zStar - zHalf) hτ_pos
    rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow,
      norm_sub_rev zStar zHalf] at hyoung
    have herr_scaled := mul_le_mul_of_nonneg_left herr_norm (div_nonneg (sq_nonneg γ) hτ_pos.le)
    have hdecomp : ⟪fHat, zStar - zHalf⟫_ℝ =
        ⟪fHat - finiteSumOp F zHalf, zStar - zHalf⟫_ℝ -
          ⟪finiteSumOp F zHalf - finiteSumOp F zStar, zHalf - zStar⟫_ℝ +
          ⟪finiteSumOp F zStar, zStar - zHalf⟫_ℝ := by
      have hflip : -⟪finiteSumOp F zHalf - finiteSumOp F zStar, zHalf - zStar⟫_ℝ =
          ⟪finiteSumOp F zHalf - finiteSumOp F zStar, zStar - zHalf⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      have hsum : fHat = (fHat - finiteSumOp F zHalf) +
          (finiteSumOp F zHalf - finiteSumOp F zStar) + finiteSumOp F zStar := by abel
      calc ⟪fHat, zStar - zHalf⟫_ℝ
          = ⟪(fHat - finiteSumOp F zHalf) + (finiteSumOp F zHalf - finiteSumOp F zStar) +
              finiteSumOp F zStar, zStar - zHalf⟫_ℝ := by rw [← hsum]
        _ = ⟪fHat - finiteSumOp F zHalf, zStar - zHalf⟫_ℝ +
              ⟪finiteSumOp F zHalf - finiteSumOp F zStar, zStar - zHalf⟫_ℝ +
              ⟪finiteSumOp F zStar, zStar - zHalf⟫_ℝ := by
            rw [inner_add_left, inner_add_left]
        _ = _ := by rw [← hflip]; ring
    dsimp only [T₄]
    have h1 : 2 * γ * ⟪fHat - finiteSumOp F zHalf, zStar - zHalf⟫_ℝ ≤
        (4 * γ ^ 2 * L ^ 2 / τ) * ‖zHalf - ω‖ ^ 2 + τ * ‖zHalf - zStar‖ ^ 2 := by
      have hscale : (γ ^ 2 / τ) * (4 * L ^ 2 * ‖zHalf - ω‖ ^ 2) =
          (4 * γ ^ 2 * L ^ 2 / τ) * ‖zHalf - ω‖ ^ 2 := by ring
      have hdiv : γ ^ 2 * ‖fHat - finiteSumOp F zHalf‖ ^ 2 / τ =
          (γ ^ 2 / τ) * ‖fHat - finiteSumOp F zHalf‖ ^ 2 := by ring
      linarith
    have h2 : 2 * γ * μ * ‖zHalf - zStar‖ ^ 2 ≤
        2 * γ * ⟪finiteSumOp F zHalf - finiteSumOp F zStar, zHalf - zStar⟫_ℝ := by
      linarith [mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 * γ)]
    have h3 : 2 * γ * (⟪finiteSumOp F zStar, zStar - zHalf⟫_ℝ +
        (g zStar).toReal - (g zHalf).toReal) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hvi
    rw [hdecomp]; linarith
  have hineq2 : ‖zNext - zStar‖ ^ 2 ≤ α * ‖z - zStar‖ ^ 2 + (1 - α) * ‖ω - zStar‖ ^ 2 +
      (5 * γ ^ 2 * L ^ 2 / τ - (1 - α)) * ‖zHalf - ω‖ ^ 2 - (1 - τ) * ‖zNext - zHalf‖ ^ 2 -
      τ * ‖zHalf - zStar‖ ^ 2 - α * ‖zHalf - z‖ ^ 2 := by
    have hcomb : 0 ≤ 2 * T₁ + 2 * T₂ + 2 * T₃ + 2 * T₄ := by linarith
    have htau_sub : τ - 2 * γ * μ = -τ := by simp only [τ]; ring
    have h5 : γ ^ 2 * L ^ 2 / τ + 4 * γ ^ 2 * L ^ 2 / τ = 5 * γ ^ 2 * L ^ 2 / τ := by ring
    have h12 : 2 * T₁ + 2 * T₂ = α * ‖z - zStar‖ ^ 2 - ‖zNext - zStar‖ ^ 2 +
        (1 - α) * ‖ω - zStar‖ ^ 2 - ‖zNext - zHalf‖ ^ 2 -
        α * ‖zHalf - z‖ ^ 2 - (1 - α) * ‖zHalf - ω‖ ^ 2 := by rw [hT₁, hT₂]; ring
    have h34 : 2 * T₃ + 2 * T₄ ≤ (5 * γ ^ 2 * L ^ 2 / τ) * ‖zHalf - ω‖ ^ 2 +
        τ * ‖zNext - zHalf‖ ^ 2 - τ * ‖zHalf - zStar‖ ^ 2 := by
      have h1' : 2 * T₃ + 2 * T₄ ≤
          (γ ^ 2 * L ^ 2 / τ * ‖zHalf - ω‖ ^ 2 + τ * ‖zNext - zHalf‖ ^ 2) +
            (4 * γ ^ 2 * L ^ 2 / τ * ‖zHalf - ω‖ ^ 2 +
              (τ - 2 * γ * μ) * ‖zHalf - zStar‖ ^ 2) := add_le_add hT₃ hT₄
      have h2' : (γ ^ 2 * L ^ 2 / τ * ‖zHalf - ω‖ ^ 2 + τ * ‖zNext - zHalf‖ ^ 2) +
            (4 * γ ^ 2 * L ^ 2 / τ * ‖zHalf - ω‖ ^ 2 +
              (τ - 2 * γ * μ) * ‖zHalf - zStar‖ ^ 2) =
          (5 * γ ^ 2 * L ^ 2 / τ) * ‖zHalf - ω‖ ^ 2 +
            τ * ‖zNext - zHalf‖ ^ 2 - τ * ‖zHalf - zStar‖ ^ 2 := by
        rw [htau_sub]; linear_combination ‖zHalf - ω‖ ^ 2 * h5
      exact h1'.trans_eq h2'
    linarith [hcomb, h12, h34]
  have hsplit_ω := mul_le_mul_of_nonneg_left (neg_norm_sub_sq_le zHalf ω zStar)
    (half_pos hτ_pos).le
  have hsplit_z := mul_le_mul_of_nonneg_left (neg_norm_sub_sq_le zHalf z zStar)
    (half_pos hτ_pos).le
  have hsplit_sum : -τ * ‖zHalf - zStar‖ ^ 2 ≤
      -(γ * μ / 4) * ‖z - zStar‖ ^ 2 - (γ * μ / 4) * ‖ω - zStar‖ ^ 2 +
        (τ / 2) * ‖zHalf - ω‖ ^ 2 + (τ / 2) * ‖zHalf - z‖ ^ 2 := by
    simp only [τ] at hsplit_ω hsplit_z ⊢; linarith
  have hμ_sq_le : μ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hμ_pos.le hμ_le_L 2
  have hγμ_le : γ * μ ≤ (1 - α) / 6 := by
    calc γ * μ ≤ ((1 - α) * μ / (6 * L ^ 2)) * μ := mul_le_mul_of_nonneg_right hγ_lip hμ_pos.le
      _ = (1 - α) * μ ^ 2 / (6 * L ^ 2) := by ring
      _ ≤ (1 - α) * L ^ 2 / (6 * L ^ 2) := by gcongr
      _ = (1 - α) / 6 := by field_simp [hL_pos.ne']
  have hcoef_ω : 5 * γ ^ 2 * L ^ 2 / τ + τ / 2 - (1 - α) ≤ 0 := by
    have hsimp : 5 * γ ^ 2 * L ^ 2 / τ = 5 * γ * L ^ 2 / μ := by
      simp only [τ]; field_simp [hγ_pos.ne', hμ_pos.ne']
    have h5 : 5 * γ * L ^ 2 / μ ≤ 5 * (1 - α) / 6 := by
      have hm := mul_le_mul_of_nonneg_right hγ_lip
        (div_nonneg (by positivity : 0 ≤ 5 * L ^ 2) hμ_pos.le)
      calc 5 * γ * L ^ 2 / μ = γ * (5 * L ^ 2 / μ) := by ring
        _ ≤ ((1 - α) * μ / (6 * L ^ 2)) * (5 * L ^ 2 / μ) := hm
        _ = 5 * (1 - α) / 6 := by field_simp [hL_pos.ne', hμ_pos.ne']
    rw [hsimp]; simp only [τ]; linarith
  have hcoef_next : 0 ≤ 1 - τ := by simp only [τ]; linarith
  have hcoef_z : τ / 2 - α ≤ 0 := by
    have hm := mul_le_mul_of_nonneg_right hγ_alpha hμ_pos.le
    rw [div_mul_cancel₀ _ hμ_pos.ne'] at hm
    simp only [τ]; linarith
  nlinarith [sq_nonneg ‖zHalf - ω‖, sq_nonneg ‖zNext - zHalf‖, sq_nonneg ‖zHalf - z‖]

omit [CompleteSpace H] in
private lemma gamma_le_two_alpha_div_mu [Nontrivial H] {n : ℕ} {F : Fin n → H → H}
    {L μ γ α : ℝ} (hn : 0 < n) (hL : IsComponentLipschitz F L) (hμ_pos : 0 < μ)
    (hμ : IsComponentStronglyMonotone F μ) (hα_ge : 1 / 13 ≤ α) (hα₁ : α < 1)
    (hγ_lip : γ ≤ (1 - α) * μ / (6 * L ^ 2)) : γ ≤ 2 * α / μ := by
  have hμ_le_L : μ ≤ L := le_of_isComponentLipschitz_of_isComponentStronglyMonotone hn hL hμ
  have hμ_sq_le : μ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hμ_pos.le hμ_le_L 2
  calc γ ≤ (1 - α) * μ / (6 * L ^ 2) := hγ_lip
    _ ≤ (1 - α) * μ / (6 * μ ^ 2) := by gcongr
    _ = (1 - α) / (6 * μ) := by field_simp [hμ_pos.ne']
    _ ≤ 2 * α / μ := by rw [div_le_div_iff₀ (by positivity) hμ_pos]; nlinarith

/-- Whenever `1 / 13 ≤ α`, the bound `γ ≤ (1 - α) * μ / (6 * L ^ 2)` automatically implies
`γ ≤ 2 * α / μ` on nontrivial spaces, removing the auxiliary stepsize condition from
`norm_vrNextZ_sub_sq_le`. -/
theorem norm_vrNextZ_sub_sq_le_of_alpha_ge {n : ℕ} {F : Fin n → H → H} {g : H → EReal}
    {L μ γ α : ℝ} {zStar : H} (hn : 0 < n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hα_ge : 1 / 13 ≤ α) (hα₁ : α < 1) (hγ_pos : 0 < γ)
    (hγ_lip : γ ≤ (1 - α) * μ / (6 * L ^ 2)) (i : Fin n) (z ω : H) :
    ‖vrNextZ F g γ α i z ω - zStar‖ ^ 2 ≤
      (α - γ * μ / 4) * ‖z - zStar‖ ^ 2 + (1 - α - γ * μ / 4) * ‖ω - zStar‖ ^ 2 := by
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · have h1 : vrNextZ F g γ α i z ω - zStar = 0 := Subsingleton.elim _ _
    have h2 : z - zStar = 0 := Subsingleton.elim _ _
    have h3 : ω - zStar = 0 := Subsingleton.elim _ _
    simp [h1, h2, h3]
  exact norm_vrNextZ_sub_sq_le hn hL_pos hL hμ_pos hμ hproper hconv hlsc hzStar (by linarith)
    hα₁ hγ_pos hγ_lip (gamma_le_two_alpha_div_mu hn hL hμ_pos hμ hα_ge hα₁ hγ_lip) i z ω

/-- Under `2 ≤ n` and `α = 1 - (n : ℝ)⁻¹`, we have `1 / 2 ≤ α` and the deterministic one-step
contraction holds under `γ ≤ (1 - α) * μ / (6 * L ^ 2)` alone. -/
theorem norm_vrNextZ_sub_sq_le_coupled {n : ℕ} {F : Fin n → H → H} {g : H → EReal}
    {L μ γ : ℝ} {zStar : H} (hn : 2 ≤ n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hγ_pos : 0 < γ) (hγ_lip : γ ≤ (n : ℝ)⁻¹ * μ / (6 * L ^ 2)) (i : Fin n) (z ω : H) :
    ‖vrNextZ F g γ (1 - (n : ℝ)⁻¹) i z ω - zStar‖ ^ 2 ≤
      (1 - (n : ℝ)⁻¹ - γ * μ / 4) * ‖z - zStar‖ ^ 2 +
        ((n : ℝ)⁻¹ - γ * μ / 4) * ‖ω - zStar‖ ^ 2 := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hinv_le : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ zero_lt_two (by exact_mod_cast hn)
  have hinv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hn_pos)
  have h := norm_vrNextZ_sub_sq_le_of_alpha_ge hn_pos hL_pos hL hμ_pos hμ hproper hconv hlsc
    hzStar (α := 1 - (n : ℝ)⁻¹) (by linarith) (by linarith) hγ_pos
    (by simpa [sub_sub_cancel] using hγ_lip) i z ω
  simpa [sub_sub_cancel] using h

private lemma one_step_weighted_expect_le {n : ℕ} {F : Fin n → H → H} {g : H → EReal}
    {L μ γ α p : ℝ} {zStar : H} (hn : 0 < n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hγ_pos : 0 < γ) (hγ_lip : γ ≤ (1 - α) * μ / (6 * L ^ 2)) (hγ_alpha : γ ≤ 2 * α / μ)
    (i : Fin n) (st : H × H) :
    pmfExpect (bernoulliBoolPMF p hp₀.le hp₁)
        (fun b ↦ vrWeightedPotential α p zStar (vrStepDet F g γ α i b st)) ≤
      (1 - min 1 (p / (1 - α)) * (γ * μ / 4)) * vrWeightedPotential α p zStar st := by
  rw [pmfExpect_vrStepDet_vrWeightedPotential]
  have hz := norm_vrNextZ_sub_sq_le hn hL_pos hL hμ_pos hμ hproper hconv hlsc hzStar
    hα₀ hα₁ hγ_pos hγ_lip hγ_alpha i st.1 st.2
  have hα_sub : 0 < 1 - α := sub_pos.2 hα₁
  set r : ℝ := min 1 (p / (1 - α))
  have hγμ_pos : 0 ≤ γ * μ / 4 := by positivity
  have hc₁ : α - γ * μ / 4 + ((1 - α) / p) * p ≤ 1 - r * (γ * μ / 4) := by
    rw [div_mul_cancel₀ _ hp₀.ne']
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left 1 (p / (1 - α))) hγμ_pos]
  have hc₂ : (1 - α - γ * μ / 4) + ((1 - α) / p) * (1 - p) ≤
      (1 - r * (γ * μ / 4)) * ((1 - α) / p) := by
    have hident : (1 - α - γ * μ / 4) + ((1 - α) / p) * (1 - p) =
        (1 - (p / (1 - α)) * (γ * μ / 4)) * ((1 - α) / p) := by
      field_simp [hp₀.ne', hα_sub.ne']; ring
    rw [hident]
    have hmul := mul_le_mul_of_nonneg_right (min_le_right 1 (p / (1 - α))) hγμ_pos
    exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hα_sub.le hp₀.le)
  rw [vrWeightedPotential_def]
  nlinarith [sq_nonneg ‖st.1 - zStar‖, sq_nonneg ‖st.2 - zStar‖]

omit [CompleteSpace H] in
private lemma contr_rate_nonneg {n : ℕ} {F : Fin n → H → H} {L μ γ α p : ℝ} [Nontrivial H]
    (hn : 0 < n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ_pos : 0 < γ) (hγ_lip : γ ≤ (1 - α) * μ / (6 * L ^ 2)) :
    0 ≤ 1 - min 1 (p / (1 - α)) * (γ * μ / 4) := by
  have hμ_le_L : μ ≤ L := le_of_isComponentLipschitz_of_isComponentStronglyMonotone hn hL hμ
  have hμ_sq_le : μ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hμ_pos.le hμ_le_L 2
  have hγμ_le : γ * μ ≤ 1 / 6 := by
    calc γ * μ ≤ ((1 - α) * μ / (6 * L ^ 2)) * μ := mul_le_mul_of_nonneg_right hγ_lip hμ_pos.le
      _ = (1 - α) * μ ^ 2 / (6 * L ^ 2) := by ring
      _ ≤ 1 * L ^ 2 / (6 * L ^ 2) := by gcongr; linarith
      _ = 1 / 6 := by field_simp [hL_pos.ne']
  have hprod : min 1 (p / (1 - α)) * (γ * μ / 4) ≤ 1 * (γ * μ / 4) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  linarith

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma pmfExpect_vrWeightedPotential_subsingleton [Subsingleton H]
    {Ω : Type*} [Fintype Ω] (μPMF : PMF Ω) (α p : ℝ) (zStar : H) (run : Ω → H × H)
    (c : ℝ) (st₀ : H × H) :
    pmfExpect μPMF (fun ω ↦ vrWeightedPotential α p zStar (run ω)) ≤
      c * vrWeightedPotential α p zStar st₀ := by
  have hz : ∀ st : H × H, vrWeightedPotential α p zStar st = 0 := fun st ↦ by
    have h1 : st.1 - zStar = 0 := Subsingleton.elim _ _
    have h2 : st.2 - zStar = 0 := Subsingleton.elim _ _
    simp [vrWeightedPotential_def, h1, h2]
  simp only [hz, pmfExpect_const, mul_zero, le_refl]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma pmfExpect_vrPotential_subsingleton [Subsingleton H]
    {Ω : Type*} [Fintype Ω] (μPMF : PMF Ω) (zStar : H) (run : Ω → H × H)
    (c : ℝ) (st₀ : H × H) :
    pmfExpect μPMF (fun ω ↦ vrPotential zStar (run ω)) ≤ c * vrPotential zStar st₀ := by
  have hz : ∀ st : H × H, vrPotential zStar st = 0 := fun st ↦ by
    have h1 : st.1 - zStar = 0 := Subsingleton.elim _ _
    have h2 : st.2 - zStar = 0 := Subsingleton.elim _ _
    simp [vrPotential_def, h1, h2]
  simp only [hz, pmfExpect_const, mul_zero, le_refl]

/-- Weighted Lyapunov contraction along `vrTrajectoryDet` for any deterministic index sequence
`idx : Fin k → Fin n` of arbitrary length `k`. -/
theorem vrWeightedPotential_vrTrajectoryDet_le {n : ℕ} {F : Fin n → H → H} {g : H → EReal}
    {L μ γ α p : ℝ} {zStar : H} (hn : 0 < n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hγ_pos : 0 < γ) (hγ_lip : γ ≤ (1 - α) * μ / (6 * L ^ 2)) (hγ_alpha : γ ≤ 2 * α / μ)
    (k : ℕ) (idx : Fin k → Fin n) (st : H × H) :
    pmfExpect (bernoulliSeqPMF p hp₀.le hp₁ k)
        (fun cs ↦ vrWeightedPotential α p zStar
          (vrTrajectoryDet F g γ α k (fun j ↦ (idx j, cs j)) st)) ≤
      (1 - min 1 (p / (1 - α)) * (γ * μ / 4)) ^ k * vrWeightedPotential α p zStar st := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact pmfExpect_vrWeightedPotential_subsingleton _ α p zStar _ _ st
  set q : ℝ := 1 - min 1 (p / (1 - α)) * (γ * μ / 4)
  have hq_nn : 0 ≤ q := contr_rate_nonneg hn hL_pos hL hμ_pos hμ hα₀ hα₁ hγ_pos hγ_lip
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bernoulliSeqPMF_succ, pmfExpect_bind]
    have hstep : ∀ cs : Fin k → Bool,
        pmfExpect ((bernoulliBoolPMF p hp₀.le hp₁).map fun b ↦ Fin.snoc cs b)
          (fun cs' ↦ vrWeightedPotential α p zStar
            (vrTrajectoryDet F g γ α (k + 1) (fun j ↦ (idx j, cs' j)) st)) ≤
        q * vrWeightedPotential α p zStar
          (vrTrajectoryDet F g γ α k (fun j ↦ (idx j.castSucc, cs j)) st) := fun cs ↦ by
      rw [pmfExpect_map]
      have hfun : (fun b : Bool ↦ vrWeightedPotential α p zStar
          (vrTrajectoryDet F g γ α (k + 1)
            (fun j ↦ (idx j, (Fin.snoc cs b : Fin (k + 1) → Bool) j)) st)) =
          fun b ↦ vrWeightedPotential α p zStar
            (vrStepDet F g γ α (idx (Fin.last k)) b
              (vrTrajectoryDet F g γ α k (fun j ↦ (idx j.castSucc, cs j)) st)) := by
        ext b; simp only [vrTrajectoryDet_succ, Fin.snoc_last, Fin.snoc_castSucc]
      rw [Function.comp_def, hfun]
      exact one_step_weighted_expect_le hn hL_pos hL hμ_pos hμ hproper hconv hlsc hzStar
        hα₀ hα₁ hp₀ hp₁ hγ_pos hγ_lip hγ_alpha (idx (Fin.last k)) _
    calc pmfExpect (bernoulliSeqPMF p hp₀.le hp₁ k) _
        ≤ pmfExpect (bernoulliSeqPMF p hp₀.le hp₁ k) (fun cs ↦ q * vrWeightedPotential α p zStar
            (vrTrajectoryDet F g γ α k (fun j ↦ (idx j.castSucc, cs j)) st)) :=
          pmfExpect_mono _ hstep
      _ = q * pmfExpect (bernoulliSeqPMF p hp₀.le hp₁ k) (fun cs ↦ vrWeightedPotential α p zStar
            (vrTrajectoryDet F g γ α k (fun j ↦ (idx j.castSucc, cs j)) st)) :=
          pmfExpect_mul_left _ _ _
      _ ≤ q * (q ^ k * vrWeightedPotential α p zStar st) :=
          mul_le_mul_of_nonneg_left (ih (fun j ↦ idx j.castSucc)) hq_nn
      _ = q ^ (k + 1) * vrWeightedPotential α p zStar st := by rw [← mul_assoc, ← pow_succ']

/-- Multi-epoch weighted Lyapunov convergence for RR variance-reduced extragradient across `S`
epochs (`S * n` total iterations) for arbitrary `α ∈ (0, 1)` and `p ∈ (0, 1]`. -/
theorem rrVR_weighted_convergence {n : ℕ} {F : Fin n → H → H} {g : H → EReal}
    {L μ γ α p : ℝ} {zStar : H} (hn : 0 < n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hγ_pos : 0 < γ) (hγ_lip : γ ≤ (1 - α) * μ / (6 * L ^ 2)) (hγ_alpha : γ ≤ 2 * α / μ)
    (S : ℕ) (st₀ : H × H) :
    pmfExpect (rrVRSamplePMF n p hp₀.le hp₁ S)
        (fun ωs ↦ vrWeightedPotential α p zStar (rrVRRunDet F g γ α S ωs st₀)) ≤
      (1 - min 1 (p / (1 - α)) * (γ * μ / 4)) ^ (S * n) *
        vrWeightedPotential α p zStar st₀ := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact pmfExpect_vrWeightedPotential_subsingleton _ α p zStar _ _ st₀
  set q : ℝ := 1 - min 1 (p / (1 - α)) * (γ * μ / 4)
  have hq_nn : 0 ≤ q := contr_rate_nonneg hn hL_pos hL hμ_pos hμ hα₀ hα₁ hγ_pos hγ_lip
  have hepoch : ∀ st : H × H,
      pmfExpect (rrVREpochSamplePMF n p hp₀.le hp₁)
        (fun ep ↦ vrWeightedPotential α p zStar (vrEpochDet F g γ α ep.1 ep.2 st)) ≤
      q ^ n * vrWeightedPotential α p zStar st := fun st ↦ by
    rw [rrVREpochSamplePMF_def, pmfExpect_bind]
    refine (pmfExpect_mono _ fun π ↦ ?_).trans (pmfExpect_const _ _).le
    rw [pmfExpect_map]
    exact vrWeightedPotential_vrTrajectoryDet_le hn hL_pos hL hμ_pos hμ hproper hconv hlsc
      hzStar hα₀ hα₁ hp₀ hp₁ hγ_pos hγ_lip hγ_alpha n π st
  induction S with
  | zero => simp
  | succ S ih =>
    rw [rrVRSamplePMF, pmfExpect_bind]
    have hstep : ∀ ωs : Fin S → Equiv.Perm (Fin n) × (Fin n → Bool),
        pmfExpect ((rrVREpochSamplePMF n p hp₀.le hp₁).map fun ep ↦ Fin.snoc ωs ep)
          (fun ωs' ↦ vrWeightedPotential α p zStar (rrVRRunDet F g γ α (S + 1) ωs' st₀)) ≤
        q ^ n * vrWeightedPotential α p zStar (rrVRRunDet F g γ α S ωs st₀) := fun ωs ↦ by
      rw [pmfExpect_map]
      have hfun : (fun ep : Equiv.Perm (Fin n) × (Fin n → Bool) ↦
          vrWeightedPotential α p zStar (rrVRRunDet F g γ α (S + 1) (Fin.snoc ωs ep) st₀)) =
          fun ep ↦ vrWeightedPotential α p zStar
            (vrEpochDet F g γ α ep.1 ep.2 (rrVRRunDet F g γ α S ωs st₀)) := by
        ext ep; simp only [rrVRRunDet_succ, Fin.snoc_last, Fin.snoc_castSucc]
      rw [Function.comp_def, hfun]; exact hepoch _
    calc pmfExpect (rrVRSamplePMF n p hp₀.le hp₁ S) _
        ≤ pmfExpect (rrVRSamplePMF n p hp₀.le hp₁ S)
            (fun ωs ↦ q ^ n * vrWeightedPotential α p zStar (rrVRRunDet F g γ α S ωs st₀)) :=
          pmfExpect_mono _ hstep
      _ = q ^ n * pmfExpect (rrVRSamplePMF n p hp₀.le hp₁ S)
            (fun ωs ↦ vrWeightedPotential α p zStar (rrVRRunDet F g γ α S ωs st₀)) :=
          pmfExpect_mul_left _ _ _
      _ ≤ q ^ n * (q ^ (S * n) * vrWeightedPotential α p zStar st₀) :=
          mul_le_mul_of_nonneg_left ih (pow_nonneg hq_nn n)
      _ = q ^ ((S + 1) * n) * vrWeightedPotential α p zStar st₀ := by
          rw [← mul_assoc, ← pow_add, Nat.add_one_mul, add_comm]

private lemma vrEpochsWithPerm_weighted_le {n : ℕ} {F : Fin n → H → H} {g : H → EReal}
    {L μ γ α p : ℝ} {zStar : H} (hn : 0 < n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hγ_pos : 0 < γ) (hγ_lip : γ ≤ (1 - α) * μ / (6 * L ^ 2)) (hγ_alpha : γ ≤ 2 * α / μ)
    (π : Equiv.Perm (Fin n)) (S : ℕ) (st₀ : H × H) :
    pmfExpect (vrEpochCoinsPMF n p hp₀.le hp₁ S)
        (fun css ↦ vrWeightedPotential α p zStar (vrEpochsWithPermDet F g γ α π S css st₀)) ≤
      (1 - min 1 (p / (1 - α)) * (γ * μ / 4)) ^ (S * n) *
        vrWeightedPotential α p zStar st₀ := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact pmfExpect_vrWeightedPotential_subsingleton _ α p zStar _ _ st₀
  set q : ℝ := 1 - min 1 (p / (1 - α)) * (γ * μ / 4)
  have hq_nn : 0 ≤ q := contr_rate_nonneg hn hL_pos hL hμ_pos hμ hα₀ hα₁ hγ_pos hγ_lip
  induction S with
  | zero => simp [vrEpochsWithPermDet]
  | succ S ih =>
    rw [vrEpochCoinsPMF, pmfExpect_bind]
    have hstep : ∀ css : Fin S → Fin n → Bool,
        pmfExpect ((bernoulliSeqPMF p hp₀.le hp₁ n).map fun cs ↦ Fin.snoc css cs)
          (fun css' ↦ vrWeightedPotential α p zStar
            (vrEpochsWithPermDet F g γ α π (S + 1) css' st₀)) ≤
        q ^ n * vrWeightedPotential α p zStar (vrEpochsWithPermDet F g γ α π S css st₀) :=
      fun css ↦ by
        rw [pmfExpect_map]
        have hfun : (fun cs : Fin n → Bool ↦ vrWeightedPotential α p zStar
            (vrEpochsWithPermDet F g γ α π (S + 1) (Fin.snoc css cs) st₀)) =
            fun cs ↦ vrWeightedPotential α p zStar
              (vrEpochDet F g γ α π cs (vrEpochsWithPermDet F g γ α π S css st₀)) := by
          ext cs; simp only [vrEpochsWithPermDet, Fin.snoc_last, Fin.snoc_castSucc]
        rw [Function.comp_def, hfun]
        exact vrWeightedPotential_vrTrajectoryDet_le hn hL_pos hL hμ_pos hμ hproper hconv hlsc
          hzStar hα₀ hα₁ hp₀ hp₁ hγ_pos hγ_lip hγ_alpha n π _
    calc pmfExpect (vrEpochCoinsPMF n p hp₀.le hp₁ S) _
        ≤ pmfExpect (vrEpochCoinsPMF n p hp₀.le hp₁ S)
            (fun css ↦ q ^ n * vrWeightedPotential α p zStar
              (vrEpochsWithPermDet F g γ α π S css st₀)) := pmfExpect_mono _ hstep
      _ = q ^ n * pmfExpect (vrEpochCoinsPMF n p hp₀.le hp₁ S)
            (fun css ↦ vrWeightedPotential α p zStar (vrEpochsWithPermDet F g γ α π S css st₀)) :=
          pmfExpect_mul_left _ _ _
      _ ≤ q ^ n * (q ^ (S * n) * vrWeightedPotential α p zStar st₀) :=
          mul_le_mul_of_nonneg_left ih (pow_nonneg hq_nn n)
      _ = q ^ ((S + 1) * n) * vrWeightedPotential α p zStar st₀ := by
          rw [← mul_assoc, ← pow_add, Nat.add_one_mul, add_comm]

/-- Multi-epoch weighted Lyapunov convergence for SO variance-reduced extragradient across `S`
epochs (`S * n` total iterations) for arbitrary `α ∈ (0, 1)` and `p ∈ (0, 1]`. -/
theorem soVR_weighted_convergence {n : ℕ} {F : Fin n → H → H} {g : H → EReal}
    {L μ γ α p : ℝ} {zStar : H} (hn : 0 < n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hγ_pos : 0 < γ) (hγ_lip : γ ≤ (1 - α) * μ / (6 * L ^ 2)) (hγ_alpha : γ ≤ 2 * α / μ)
    (S : ℕ) (st₀ : H × H) :
    pmfExpect (soVRSamplePMF n p hp₀.le hp₁ S)
        (fun ωs ↦ vrWeightedPotential α p zStar (soVRRunDet F g γ α S ωs st₀)) ≤
      (1 - min 1 (p / (1 - α)) * (γ * μ / 4)) ^ (S * n) *
        vrWeightedPotential α p zStar st₀ := by
  rw [soVRSamplePMF_def, pmfExpect_bind]
  refine (pmfExpect_mono _ fun π ↦ ?_).trans (pmfExpect_const _ _).le
  rw [pmfExpect_map]
  exact vrEpochsWithPerm_weighted_le hn hL_pos hL hμ_pos hμ hproper hconv hlsc hzStar
    hα₀ hα₁ hp₀ hp₁ hγ_pos hγ_lip hγ_alpha π S st₀

private lemma coupled_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 < n ∧ 0 < (n : ℝ)⁻¹ ∧ (n : ℝ)⁻¹ ≤ 1 ∧ 0 < 1 - (n : ℝ)⁻¹ ∧
      1 / 13 ≤ 1 - (n : ℝ)⁻¹ ∧ 1 - (n : ℝ)⁻¹ < 1 ∧
      min 1 ((n : ℝ)⁻¹ / (1 - (1 - (n : ℝ)⁻¹))) = 1 := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hp₀ : 0 < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hn_pos)
  have hp_half : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ zero_lt_two (by exact_mod_cast hn)
  refine ⟨hn_pos, hp₀, hp_half.trans (by norm_num), by linarith, by linarith, by linarith, ?_⟩
  simp [sub_sub_cancel, div_self hp₀.ne']

/-- Linear convergence of RR variance-reduced extragradient under the coupled parameters `2 ≤ n`,
`p = (n : ℝ)⁻¹`, `α = 1 - p`, and `γ ≤ (1 - α) * μ / (6 * L ^ 2)`:
`V_S^n ≤ (1 - γ * μ / 4) ^ (S * n) * V_0^0`. -/
theorem rrVR_convergence {n : ℕ} {F : Fin n → H → H} {g : H → EReal} {L μ γ : ℝ} {zStar : H}
    (hn : 2 ≤ n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hγ_pos : 0 < γ) (hγ_lip : γ ≤ (1 - (1 - (n : ℝ)⁻¹)) * μ / (6 * L ^ 2))
    (S : ℕ) (st₀ : H × H) :
    pmfExpect (rrVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) S)
        (fun ωs ↦ vrPotential zStar (rrVRRunDet F g γ (1 - (n : ℝ)⁻¹) S ωs st₀)) ≤
      (1 - γ * μ / 4) ^ (S * n) * vrPotential zStar st₀ := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact pmfExpect_vrPotential_subsingleton _ zStar _ _ st₀
  obtain ⟨hn_pos, hp₀, hp₁, hα₀, hα_ge, hα₁, hmin⟩ := coupled_bounds hn
  have hmin' : min 1 ((n : ℝ)⁻¹ * (n : ℝ)) = 1 := by
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn_pos.ne')]; norm_num
  have hw := rrVR_weighted_convergence hn_pos hL_pos hL hμ_pos hμ hproper hconv hlsc hzStar
    hα₀ hα₁ hp₀ hp₁ hγ_pos hγ_lip
    (gamma_le_two_alpha_div_mu hn_pos hL hμ_pos hμ hα_ge hα₁ hγ_lip) S st₀
  simpa [vrWeightedPotential_one_sub hp₀.ne' zStar, hmin'] using hw

/-- Linear convergence of SO variance-reduced extragradient under the coupled parameters `2 ≤ n`,
`p = (n : ℝ)⁻¹`, `α = 1 - p`, and `γ ≤ (1 - α) * μ / (6 * L ^ 2)`:
`V_S^n ≤ (1 - γ * μ / 4) ^ (S * n) * V_0^0`. -/
theorem soVR_convergence {n : ℕ} {F : Fin n → H → H} {g : H → EReal} {L μ γ : ℝ} {zStar : H}
    (hn : 2 ≤ n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hγ_pos : 0 < γ) (hγ_lip : γ ≤ (1 - (1 - (n : ℝ)⁻¹)) * μ / (6 * L ^ 2))
    (S : ℕ) (st₀ : H × H) :
    pmfExpect (soVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) S)
        (fun ωs ↦ vrPotential zStar (soVRRunDet F g γ (1 - (n : ℝ)⁻¹) S ωs st₀)) ≤
      (1 - γ * μ / 4) ^ (S * n) * vrPotential zStar st₀ := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact pmfExpect_vrPotential_subsingleton _ zStar _ _ st₀
  obtain ⟨hn_pos, hp₀, hp₁, hα₀, hα_ge, hα₁, hmin⟩ := coupled_bounds hn
  have hmin' : min 1 ((n : ℝ)⁻¹ * (n : ℝ)) = 1 := by
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn_pos.ne')]; norm_num
  have hw := soVR_weighted_convergence hn_pos hL_pos hL hμ_pos hμ hproper hconv hlsc hzStar
    hα₀ hα₁ hp₀ hp₁ hγ_pos hγ_lip
    (gamma_le_two_alpha_div_mu hn_pos hL hμ_pos hμ hα_ge hα₁ hγ_lip) S st₀
  simpa [vrWeightedPotential_one_sub hp₀.ne' zStar, hmin'] using hw

/-- Partial-epoch linear convergence of RR variance-reduced extragradient at epoch `S` and inner
step `r ≤ n` (`T = S * n + r` total iterations). -/
theorem rrVR_partial_convergence {n : ℕ} {F : Fin n → H → H} {g : H → EReal} {L μ γ : ℝ}
    {zStar : H} (hn : 2 ≤ n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hγ_pos : 0 < γ) (hγ_lip : γ ≤ (1 - (1 - (n : ℝ)⁻¹)) * μ / (6 * L ^ 2))
    (S r : ℕ) (hr : r ≤ n) (st₀ : H × H) :
    pmfExpect (rrVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) (S + 1))
        (fun ωs ↦ vrPotential zStar (rrVRPartialRunDet F g γ (1 - (n : ℝ)⁻¹) S r hr ωs st₀)) ≤
      (1 - γ * μ / 4) ^ (S * n + r) * vrPotential zStar st₀ := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact pmfExpect_vrPotential_subsingleton _ zStar _ _ st₀
  obtain ⟨hn_pos, hp₀, hp₁, hα₀, hα_ge, hα₁, hmin⟩ := coupled_bounds hn
  have hpot := vrWeightedPotential_one_sub hp₀.ne' zStar
  have hmin' : min 1 ((n : ℝ)⁻¹ * (n : ℝ)) = 1 := by
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn_pos.ne')]; norm_num
  have hq_nn : 0 ≤ 1 - γ * μ / 4 := by
    have hcr := contr_rate_nonneg hn_pos hL_pos hL hμ_pos hμ hα₀ hα₁ hγ_pos hγ_lip (p := (n : ℝ)⁻¹)
    simpa [sub_sub_cancel, hmin'] using hcr
  rw [rrVRSamplePMF, pmfExpect_bind]
  have hstep : ∀ ωs : Fin S → Equiv.Perm (Fin n) × (Fin n → Bool),
      pmfExpect ((rrVREpochSamplePMF n (n : ℝ)⁻¹ hp₀.le hp₁).map fun ep ↦ Fin.snoc ωs ep)
        (fun ωs' ↦ vrPotential zStar
          (rrVRPartialRunDet F g γ (1 - (n : ℝ)⁻¹) S r hr ωs' st₀)) ≤
      (1 - γ * μ / 4) ^ r * vrPotential zStar (rrVRRunDet F g γ (1 - (n : ℝ)⁻¹) S ωs st₀) :=
    fun ωs ↦ by
      rw [pmfExpect_map, rrVREpochSamplePMF_def, pmfExpect_bind]
      refine (pmfExpect_mono _ fun π ↦ ?_).trans (pmfExpect_const _ _).le
      rw [pmfExpect_map]
      have hfun : (fun cs : Fin n → Bool ↦ vrPotential zStar
          (rrVRPartialRunDet F g γ (1 - (n : ℝ)⁻¹) S r hr (Fin.snoc ωs (π, cs)) st₀)) =
          fun cs ↦ vrWeightedPotential (1 - (n : ℝ)⁻¹) (n : ℝ)⁻¹ zStar
            (vrTrajectoryDet F g γ (1 - (n : ℝ)⁻¹) r
              (fun j ↦ (π ⟨j.1, j.2.trans_le hr⟩, cs ⟨j.1, j.2.trans_le hr⟩))
              (rrVRRunDet F g γ (1 - (n : ℝ)⁻¹) S ωs st₀)) := by
        ext cs; simp only [rrVRPartialRunDet, vrEpochPrefixDet, Fin.snoc_last, Fin.snoc_castSucc,
          hpot]
      have hcomp : (((fun ωs' ↦ vrPotential zStar
          (rrVRPartialRunDet F g γ (1 - (n : ℝ)⁻¹) S r hr ωs' st₀)) ∘
          fun ep ↦ Fin.snoc ωs ep) ∘ fun cs ↦ (π, cs)) =
          fun cs ↦ vrWeightedPotential (1 - (n : ℝ)⁻¹) (n : ℝ)⁻¹ zStar
            (vrTrajectoryDet F g γ (1 - (n : ℝ)⁻¹) r
              (fun j ↦ (π ⟨j.1, j.2.trans_le hr⟩, cs ⟨j.1, j.2.trans_le hr⟩))
              (rrVRRunDet F g γ (1 - (n : ℝ)⁻¹) S ωs st₀)) := by
        simpa [Function.comp_def] using hfun
      rw [hcomp]
      rw [pmfExpect_bernoulliSeqPMF_prefix (n : ℝ)⁻¹ hp₀.le hp₁ hr (f := fun cs ↦
        vrWeightedPotential (1 - (n : ℝ)⁻¹) (n : ℝ)⁻¹ zStar
          (vrTrajectoryDet F g γ (1 - (n : ℝ)⁻¹) r
            (fun j ↦ (π ⟨j.1, j.2.trans_le hr⟩, cs j))
            (rrVRRunDet F g γ (1 - (n : ℝ)⁻¹) S ωs st₀)))]
      simpa [hpot, hmin'] using vrWeightedPotential_vrTrajectoryDet_le hn_pos hL_pos hL hμ_pos hμ
        hproper hconv hlsc hzStar hα₀ hα₁ hp₀ hp₁ hγ_pos hγ_lip
        (gamma_le_two_alpha_div_mu hn_pos hL hμ_pos hμ hα_ge hα₁ hγ_lip) r
        (fun j ↦ π ⟨j.1, j.2.trans_le hr⟩) (rrVRRunDet F g γ (1 - (n : ℝ)⁻¹) S ωs st₀)
  calc pmfExpect (rrVRSamplePMF n (n : ℝ)⁻¹ hp₀.le hp₁ S) _
      ≤ pmfExpect (rrVRSamplePMF n (n : ℝ)⁻¹ hp₀.le hp₁ S) (fun ωs ↦ (1 - γ * μ / 4) ^ r *
          vrPotential zStar (rrVRRunDet F g γ (1 - (n : ℝ)⁻¹) S ωs st₀)) := pmfExpect_mono _ hstep
    _ = (1 - γ * μ / 4) ^ r * pmfExpect (rrVRSamplePMF n (n : ℝ)⁻¹ hp₀.le hp₁ S)
          (fun ωs ↦ vrPotential zStar (rrVRRunDet F g γ (1 - (n : ℝ)⁻¹) S ωs st₀)) :=
        pmfExpect_mul_left _ _ _
    _ ≤ (1 - γ * μ / 4) ^ r * ((1 - γ * μ / 4) ^ (S * n) * vrPotential zStar st₀) :=
        mul_le_mul_of_nonneg_left (rrVR_convergence hn hL_pos hL hμ_pos hμ hproper hconv hlsc
          hzStar hγ_pos hγ_lip S st₀) (pow_nonneg hq_nn r)
    _ = (1 - γ * μ / 4) ^ (S * n + r) * vrPotential zStar st₀ := by
        rw [← mul_assoc, ← pow_add, add_comm]

/-- Partial-epoch linear convergence of SO variance-reduced extragradient at epoch `S` and inner
step `r ≤ n` (`T = S * n + r` total iterations). -/
theorem soVR_partial_convergence {n : ℕ} {F : Fin n → H → H} {g : H → EReal} {L μ γ : ℝ}
    {zStar : H} (hn : 2 ≤ n) (hL_pos : 0 < L) (hL : IsComponentLipschitz F L)
    (hμ_pos : 0 < μ) (hμ : IsComponentStronglyMonotone F μ)
    (hproper : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hzStar : IsCompositeVISol (finiteSumOp F) g zStar)
    (hγ_pos : 0 < γ) (hγ_lip : γ ≤ (1 - (1 - (n : ℝ)⁻¹)) * μ / (6 * L ^ 2))
    (S r : ℕ) (hr : r ≤ n) (st₀ : H × H) :
    pmfExpect (soVRSamplePMF n (n : ℝ)⁻¹ (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_of_lt hn)) (S + 1))
        (fun ωs ↦ vrPotential zStar (soVRPartialRunDet F g γ (1 - (n : ℝ)⁻¹) S r hr ωs st₀)) ≤
      (1 - γ * μ / 4) ^ (S * n + r) * vrPotential zStar st₀ := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact pmfExpect_vrPotential_subsingleton _ zStar _ _ st₀
  obtain ⟨hn_pos, hp₀, hp₁, hα₀, hα_ge, hα₁, hmin⟩ := coupled_bounds hn
  have hγ_alpha := gamma_le_two_alpha_div_mu hn_pos hL hμ_pos hμ hα_ge hα₁ hγ_lip
  have hpot := vrWeightedPotential_one_sub hp₀.ne' zStar
  have hmin' : min 1 ((n : ℝ)⁻¹ * (n : ℝ)) = 1 := by
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn_pos.ne')]; norm_num
  have hq_nn : 0 ≤ 1 - γ * μ / 4 := by
    have hcr := contr_rate_nonneg hn_pos hL_pos hL hμ_pos hμ hα₀ hα₁ hγ_pos hγ_lip (p := (n : ℝ)⁻¹)
    simpa [sub_sub_cancel, hmin'] using hcr
  rw [soVRSamplePMF_def, pmfExpect_bind]
  refine (pmfExpect_mono _ fun π ↦ ?_).trans (pmfExpect_const _ _).le
  rw [pmfExpect_map, vrEpochCoinsPMF, pmfExpect_bind]
  have hstep : ∀ css : Fin S → Fin n → Bool,
      pmfExpect ((bernoulliSeqPMF (n : ℝ)⁻¹ hp₀.le hp₁ n).map fun cs ↦ Fin.snoc css cs)
        ((fun ωs ↦ vrPotential zStar (soVRPartialRunDet F g γ (1 - (n : ℝ)⁻¹) S r hr ωs st₀)) ∘
          fun css' ↦ (π, css')) ≤
      (1 - γ * μ / 4) ^ r * vrWeightedPotential (1 - (n : ℝ)⁻¹) (n : ℝ)⁻¹ zStar
        (vrEpochsWithPermDet F g γ (1 - (n : ℝ)⁻¹) π S css st₀) := fun css ↦ by
    rw [pmfExpect_map]
    have hfun : (((fun ωs ↦ vrPotential zStar
        (soVRPartialRunDet F g γ (1 - (n : ℝ)⁻¹) S r hr ωs st₀)) ∘ fun css' ↦ (π, css')) ∘
        fun cs ↦ Fin.snoc css cs) =
        fun cs ↦ vrWeightedPotential (1 - (n : ℝ)⁻¹) (n : ℝ)⁻¹ zStar
          (vrTrajectoryDet F g γ (1 - (n : ℝ)⁻¹) r
            (fun j ↦ (π ⟨j.1, j.2.trans_le hr⟩, cs ⟨j.1, j.2.trans_le hr⟩))
            (vrEpochsWithPermDet F g γ (1 - (n : ℝ)⁻¹) π S css st₀)) := by
      ext cs; simp only [Function.comp_def, soVRPartialRunDet, vrEpochPrefixDet, Fin.snoc_last,
        Fin.snoc_castSucc, hpot]
    rw [hfun]
    rw [pmfExpect_bernoulliSeqPMF_prefix (n : ℝ)⁻¹ hp₀.le hp₁ hr (f := fun cs ↦
      vrWeightedPotential (1 - (n : ℝ)⁻¹) (n : ℝ)⁻¹ zStar
        (vrTrajectoryDet F g γ (1 - (n : ℝ)⁻¹) r
          (fun j ↦ (π ⟨j.1, j.2.trans_le hr⟩, cs j))
          (vrEpochsWithPermDet F g γ (1 - (n : ℝ)⁻¹) π S css st₀)))]
    simpa [hmin'] using vrWeightedPotential_vrTrajectoryDet_le hn_pos hL_pos hL hμ_pos hμ hproper
      hconv hlsc hzStar hα₀ hα₁ hp₀ hp₁ hγ_pos hγ_lip hγ_alpha r
      (fun j ↦ π ⟨j.1, j.2.trans_le hr⟩)
      (vrEpochsWithPermDet F g γ (1 - (n : ℝ)⁻¹) π S css st₀)
  calc pmfExpect (vrEpochCoinsPMF n (n : ℝ)⁻¹ hp₀.le hp₁ S) _
      ≤ pmfExpect (vrEpochCoinsPMF n (n : ℝ)⁻¹ hp₀.le hp₁ S) (fun css ↦ (1 - γ * μ / 4) ^ r *
          vrWeightedPotential (1 - (n : ℝ)⁻¹) (n : ℝ)⁻¹ zStar
            (vrEpochsWithPermDet F g γ (1 - (n : ℝ)⁻¹) π S css st₀)) := pmfExpect_mono _ hstep
    _ = (1 - γ * μ / 4) ^ r * pmfExpect (vrEpochCoinsPMF n (n : ℝ)⁻¹ hp₀.le hp₁ S)
          (fun css ↦ vrWeightedPotential (1 - (n : ℝ)⁻¹) (n : ℝ)⁻¹ zStar
            (vrEpochsWithPermDet F g γ (1 - (n : ℝ)⁻¹) π S css st₀)) := pmfExpect_mul_left _ _ _
    _ ≤ (1 - γ * μ / 4) ^ r * ((1 - γ * μ / 4) ^ (S * n) * vrPotential zStar st₀) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq_nn r)
        simpa [hpot, hmin'] using vrEpochsWithPerm_weighted_le hn_pos hL_pos hL hμ_pos hμ hproper
          hconv hlsc hzStar hα₀ hα₁ hp₀ hp₁ hγ_pos hγ_lip hγ_alpha π S st₀
    _ = (1 - γ * μ / 4) ^ (S * n + r) * vrPotential zStar st₀ := by
        rw [← mul_assoc, ← pow_add, add_comm]

end VRConvergence

/-! ### Counterexamples to uncoupled parameter `α ∈ (0, 1)` -/

section VRCounterexamples
private lemma id_vr_nextZ_real {n : ℕ} (hn : 0 < n) (γ α : ℝ) (i : Fin n) (z ω : ℝ) :
    vrNextZ (fun _ : Fin n ↦ (id : ℝ → ℝ)) 0 γ α i z ω =
      α * (1 - γ) * z + ((1 - α) * (1 - γ) + γ ^ 2) * ω := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hfs : ∀ x : ℝ, finiteSumOp (fun _ : Fin n ↦ (id : ℝ → ℝ)) x = x := fun x ↦ by
    simp [smul_eq_mul, inv_mul_cancel_left₀ hn_ne]
  simp only [vrNextZ_def, vrHalfStep_def, vrEstimator_def, vrBar_def, proxStep_zero_fun, hfs,
    id_eq, smul_eq_mul]
  ring

private lemma zero_reg_real_props (n : ℕ) :
    TauCeti.IsProper (0 : ℝ → EReal) ∧
      Convex ℝ {p : ℝ × ℝ | (0 : ℝ → EReal) p.1 ≤ p.2} ∧
      LowerSemicontinuous (0 : ℝ → EReal) ∧
      IsCompositeVISol (finiteSumOp (fun _ : Fin n ↦ (id : ℝ → ℝ))) 0 (0 : ℝ) := by
  refine ⟨TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩, ?_,
    continuous_const.lowerSemicontinuous, EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun z _ _ ↦ ?_⟩
  · intro p hp q hq a b ha hb _
    simp only [Pi.zero_apply, Set.mem_ofPred_eq, EReal.coe_nonneg] at hp hq ⊢
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; positivity
  · simp

private lemma one_epoch_expect_of_const_perm {n : ℕ} (F : Fin n → ℝ → ℝ) (γ α p val : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hepoch : ∀ π : Equiv.Perm (Fin n),
      pmfExpect (bernoulliSeqPMF p hp₀ hp₁ n)
        (fun cs ↦ vrPotential (0 : ℝ) (vrEpochDet F 0 γ α π cs (1, 0))) = val) :
    pmfExpect (rrVRSamplePMF n p hp₀ hp₁ 1)
        (fun ωs ↦ vrPotential (0 : ℝ) (rrVRRunDet F 0 γ α 1 ωs (1, 0))) = val ∧
      pmfExpect (soVRSamplePMF n p hp₀ hp₁ 1)
        (fun ωs ↦ vrPotential (0 : ℝ) (soVRRunDet F 0 γ α 1 ωs (1, 0))) = val := by
  constructor
  · rw [rrVRSamplePMF, pmfExpect_bind, rrVRSamplePMF, pmfExpect_pure, pmfExpect_map,
      rrVREpochSamplePMF_def, pmfExpect_bind]
    have hinner : ∀ π : Equiv.Perm (Fin n),
        pmfExpect ((bernoulliSeqPMF p hp₀ hp₁ n).map fun cs ↦ (π, cs))
          ((fun ωs ↦ vrPotential (0 : ℝ) (rrVRRunDet F 0 γ α 1 ωs (1, 0))) ∘
            fun ep ↦ Fin.snoc Fin.elim0 ep) = val := fun π ↦ by
      rw [pmfExpect_map]
      have hf : (((fun ωs ↦ vrPotential (0 : ℝ) (rrVRRunDet F 0 γ α 1 ωs (1, 0))) ∘
          fun ep ↦ Fin.snoc Fin.elim0 ep) ∘ fun cs ↦ (π, cs)) =
          fun cs ↦ vrPotential (0 : ℝ) (vrEpochDet F 0 γ α π cs (1, 0)) := by
        ext cs
        simp only [Function.comp_def, rrVRRunDet_succ, rrVRRunDet_zero, Fin.snoc_last]
      rw [hf, hepoch π]
    simp only [hinner, pmfExpect_const]
  · rw [soVRSamplePMF_def, pmfExpect_bind]
    have hinner : ∀ π : Equiv.Perm (Fin n),
        pmfExpect ((vrEpochCoinsPMF n p hp₀ hp₁ 1).map fun css ↦ (π, css))
          (fun ωs ↦ vrPotential (0 : ℝ) (soVRRunDet F 0 γ α 1 ωs (1, 0))) = val := fun π ↦ by
      rw [pmfExpect_map, vrEpochCoinsPMF, pmfExpect_bind, vrEpochCoinsPMF, pmfExpect_pure,
        pmfExpect_map]
      have hf : ((fun ωs ↦ vrPotential (0 : ℝ) (soVRRunDet F 0 γ α 1 ωs (1, 0))) ∘
          fun css ↦ (π, css)) ∘ (fun cs ↦ Fin.snoc Fin.elim0 cs) =
          fun cs ↦ vrPotential (0 : ℝ) (vrEpochDet F 0 γ α π cs (1, 0)) := by
        ext cs
        simp only [Function.comp_def, soVRRunDet_def, vrEpochsWithPermDet, Fin.snoc_last]
      rw [hf, hepoch π]
    simp only [hinner, pmfExpect_const]

/-- Counterexample at `n = 1` (`p = 1`): on `H = ℝ` with `F_0 = id` (`L = μ = 1`), `g = 0`, and
`zStar = 0`, every standing and local hypothesis holds, yet for **every** `α ∈ (0, 1)` with
`γ = (1 - α) * μ / (6 * L ^ 2)` and initial state `(1, 0)`, one epoch (`T = 1`) of both RR-VR and
SO-VR produces `V_1^1 > 1 > (1 - γ * μ / 4) ^ 1 * V_0^0` because `1 - p = 0 ∉ (0, 1)`. -/
theorem vr_uncoupled_alpha_counterexample_n1 (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) :
    let F : Fin 1 → ℝ → ℝ := fun _ ↦ id
    let g : ℝ → EReal := 0
    let γ : ℝ := (1 - α) * 1 / (6 * 1 ^ 2)
    IsComponentLipschitz F 1 ∧ IsComponentStronglyMonotone F 1 ∧
      TauCeti.IsProper g ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
      IsCompositeVISol (finiteSumOp F) g 0 ∧ 0 < γ ∧ γ ≤ (1 - α) * 1 / (6 * 1 ^ 2) ∧
      (1 - γ * 1 / 4) ^ 1 * vrPotential (0 : ℝ) (1, 0) <
        pmfExpect (rrVRSamplePMF 1 1 zero_le_one le_rfl 1)
          (fun ωs ↦ vrPotential (0 : ℝ) (rrVRRunDet F g γ α 1 ωs (1, 0))) ∧
      (1 - γ * 1 / 4) ^ 1 * vrPotential (0 : ℝ) (1, 0) <
        pmfExpect (soVRSamplePMF 1 1 zero_le_one le_rfl 1)
          (fun ωs ↦ vrPotential (0 : ℝ) (soVRRunDet F g γ α 1 ωs (1, 0))) := by
  dsimp only
  set F : Fin 1 → ℝ → ℝ := fun _ ↦ id
  set γ : ℝ := (1 - α) * 1 / (6 * 1 ^ 2)
  have hγ_pos : 0 < γ := by simp only [γ]; linarith
  have hγ_lt_one : γ < 1 := by simp only [γ]; linarith
  obtain ⟨hp, hc, hlsc, hvi⟩ := zero_reg_real_props 1
  obtain ⟨hrr, hso⟩ := one_epoch_expect_of_const_perm F γ α 1 ((α * (1 - γ)) ^ 2 + 1)
    zero_le_one le_rfl fun π ↦ by
      rw [bernoulliSeqPMF_succ, pmfExpect_bind, bernoulliSeqPMF_zero, pmfExpect_pure,
        pmfExpect_map, Function.comp_def, pmfExpect_bernoulliBoolPMF]
      have hstep : ∀ b : Bool, vrEpochDet F 0 γ α π (Fin.snoc Fin.elim0 b) (1, 0) =
          (α * (1 - γ), vrNextOmega 1 0 b) := fun b ↦ by
        simp only [vrEpochDet_def, vrTrajectoryDet_succ, vrTrajectoryDet_zero, Fin.snoc_last,
          vrStepDet_def]
        rw [id_vr_nextZ_real Nat.one_pos γ α (π (Fin.last 0)) 1 0]; congr 1; ring
      simp [hstep, vrPotential_mk, mul_pow, sq_abs]
  have hstrict : (1 - γ * 1 / 4) ^ 1 * vrPotential (0 : ℝ) (1, 0) < (α * (1 - γ)) ^ 2 + 1 := by
    have hv0 : vrPotential (0 : ℝ) (1, 0) = 1 := by simp [vrPotential_mk]
    have hsq_pos : 0 < (α * (1 - γ)) ^ 2 := sq_pos_of_pos (mul_pos hα₀ (sub_pos.2 hγ_lt_one))
    rw [hv0]; linarith
  exact ⟨fun _ _ _ ↦ by simp [F], fun _ _ _ ↦ by simp [F], hp, hc, hlsc, hvi, hγ_pos, le_rfl,
    hrr ▸ hstrict, hso ▸ hstrict⟩

/-- Counterexample at `n = 2` (`p = 1 / 2`) with uncoupled `α = 9 / 10 ∈ (0, 1)` and maximal
admissible stepsize `γ = (1 - α) * μ / (6 * L ^ 2) = 1 / 60`: on `H = ℝ` with `F_0 = F_1 = id`
(`L = μ = 1`), `g = 0`, `zStar = 0`, and initial state `(1, 0)`, every standing and local
hypothesis holds, yet after `S = 1` epoch (`T = 2` iterations) both RR-VR and SO-VR satisfy
`V_1^2 > 1 > (1 - γ * μ / 4) ^ 2 * V_0^0`. -/
theorem vr_uncoupled_alpha_counterexample_n2 :
    let F : Fin 2 → ℝ → ℝ := fun _ ↦ id
    let g : ℝ → EReal := 0
    let p : ℝ := 1 / 2
    let α : ℝ := 9 / 10
    let γ : ℝ := (1 - α) * 1 / (6 * 1 ^ 2)
    IsComponentLipschitz F 1 ∧ IsComponentStronglyMonotone F 1 ∧
      TauCeti.IsProper g ∧ Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} ∧ LowerSemicontinuous g ∧
      IsCompositeVISol (finiteSumOp F) g 0 ∧ 0 < α ∧ α < 1 ∧ 0 < γ ∧
      γ ≤ (1 - α) * 1 / (6 * 1 ^ 2) ∧
      (1 - γ * 1 / 4) ^ 2 * vrPotential (0 : ℝ) (1, 0) <
        pmfExpect (rrVRSamplePMF 2 p (by norm_num) (by norm_num) 1)
          (fun ωs ↦ vrPotential (0 : ℝ) (rrVRRunDet F g γ α 1 ωs (1, 0))) ∧
      (1 - γ * 1 / 4) ^ 2 * vrPotential (0 : ℝ) (1, 0) <
        pmfExpect (soVRSamplePMF 2 p (by norm_num) (by norm_num) 1)
          (fun ωs ↦ vrPotential (0 : ℝ) (soVRRunDet F g γ α 1 ωs (1, 0))) := by
  dsimp only
  set F : Fin 2 → ℝ → ℝ := fun _ ↦ id
  set p : ℝ := 1 / 2
  set α : ℝ := 9 / 10
  set γ : ℝ := (1 - α) * 1 / (6 * 1 ^ 2)
  have htwo_pos : 0 < 2 := by decide
  obtain ⟨hp, hc, hlsc, hvi⟩ := zero_reg_real_props 2
  set val : ℝ := (1 / 2) * ((1 / 2) *
      ((α * (1 - γ) * (α * (1 - γ)) + ((1 - α) * (1 - γ) + γ ^ 2)) ^ 2 + (α * (1 - γ)) ^ 2) +
    (1 / 2) * ((α * (1 - γ) * (α * (1 - γ)) + ((1 - α) * (1 - γ) + γ ^ 2)) ^ 2 + 1)) +
    (1 / 2) * ((1 / 2) * ((α * (1 - γ) * (α * (1 - γ))) ^ 2 + (α * (1 - γ)) ^ 2) +
    (1 / 2) * ((α * (1 - γ) * (α * (1 - γ))) ^ 2 + 0))
  obtain ⟨hrr, hso⟩ := one_epoch_expect_of_const_perm F γ α p val (by norm_num) (by norm_num)
    fun π ↦ by
      rw [bernoulliSeqPMF_succ, pmfExpect_bind, bernoulliSeqPMF_succ, pmfExpect_bind,
        bernoulliSeqPMF_zero, pmfExpect_pure, pmfExpect_map, Function.comp_def,
        pmfExpect_bernoulliBoolPMF]
      have heval : ∀ b₀ b₁ : Bool,
          vrPotential (0 : ℝ)
            (vrEpochDet F 0 γ α π (Fin.snoc (Fin.snoc Fin.elim0 b₀) b₁) (1, 0)) =
          (α * (1 - γ) * (α * (1 - γ)) +
            ((1 - α) * (1 - γ) + γ ^ 2) * (if b₀ then 1 else 0)) ^ 2 +
            (if b₁ then α * (1 - γ) else (if b₀ then 1 else 0)) ^ 2 := fun b₀ b₁ ↦ by
        simp only [vrEpochDet_def, vrTrajectoryDet_succ, vrTrajectoryDet_zero, Fin.snoc_last,
          Fin.snoc_castSucc, vrStepDet_def, vrNextOmega_def, vrPotential_mk, sub_zero,
          Real.norm_eq_abs, sq_abs]
        rw [id_vr_nextZ_real htwo_pos, id_vr_nextZ_real htwo_pos]; congr 1 <;> ring_nf
      simp only [pmfExpect_map, Function.comp_def, pmfExpect_bernoulliBoolPMF, heval, p, val]
      simp only [ite_true, Bool.false_eq_true, ite_false]; ring
  have hstrict : (1 - γ * 1 / 4) ^ 2 * vrPotential (0 : ℝ) (1, 0) < val := by
    simp only [vrPotential_mk, sub_zero, Real.norm_eq_abs, sq_abs, α, γ, val]; norm_num
  exact ⟨fun _ _ _ ↦ by simp [F], fun _ _ _ ↦ by simp [F], hp, hc, hlsc, hvi, by norm_num [α],
    by norm_num [α], by norm_num [α, γ], le_rfl, hrr ▸ hstrict, hso ▸ hstrict⟩

/-- Counterexample for small `α ∈ (0, 1 / 13)` (`α = 1 / 40`, `p = 1 - α = 39 / 40`) without the
stepsize bound `γ ≤ 2 * α / μ`: on `H = ℝ` with `F_0 = F_1 = id` (`L = μ = 1`), `g = 0`,
`zStar = 0`, and `γ = (1 - α) * μ / (6 * L ^ 2) = 13 / 80`, both the deterministic one-step bound
`(α - γ * μ / 4) * ‖z - zStar‖ ^ 2 + (1 - α - γ * μ / 4) * ‖ω - zStar‖ ^ 2` and the one-step
weighted potential contraction fail from `(z, ω) = (1, 0)`. -/
theorem vr_small_alpha_counterexample :
    let F : Fin 2 → ℝ → ℝ := fun _ ↦ id
    let g : ℝ → EReal := 0
    let α : ℝ := 1 / 40
    let p : ℝ := 1 - α
    let γ : ℝ := (1 - α) * 1 / (6 * 1 ^ 2)
    IsComponentLipschitz F 1 ∧ IsComponentStronglyMonotone F 1 ∧
      TauCeti.IsProper g ∧ Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} ∧ LowerSemicontinuous g ∧
      IsCompositeVISol (finiteSumOp F) g 0 ∧ 0 < α ∧ α < 1 ∧ 0 < p ∧ p ≤ 1 ∧
      0 < γ ∧ γ ≤ (1 - α) * 1 / (6 * 1 ^ 2) ∧
      (α - γ * 1 / 4) * ‖(1 : ℝ) - 0‖ ^ 2 + (1 - α - γ * 1 / 4) * ‖(0 : ℝ) - 0‖ ^ 2 <
        ‖vrNextZ F g γ α 0 1 0 - 0‖ ^ 2 ∧
      (1 - min 1 (p / (1 - α)) * (γ * 1 / 4)) * vrWeightedPotential α p (0 : ℝ) (1, 0) <
        pmfExpect (bernoulliBoolPMF p (by norm_num [p, α]) (by norm_num [p, α]))
          (fun b ↦ vrWeightedPotential α p (0 : ℝ) (vrStepDet F g γ α 0 b (1, 0))) := by
  dsimp only
  set F : Fin 2 → ℝ → ℝ := fun _ ↦ id
  set α : ℝ := 1 / 40
  set p : ℝ := 1 - α
  set γ : ℝ := (1 - α) * 1 / (6 * 1 ^ 2)
  obtain ⟨hp, hc, hlsc, hvi⟩ := zero_reg_real_props 2
  have hnext : vrNextZ F 0 γ α 0 1 0 = α * (1 - γ) := by
    rw [id_vr_nextZ_real (by decide : 0 < 2)]; ring
  have hdet : (α - γ * 1 / 4) * ‖(1 : ℝ) - 0‖ ^ 2 + (1 - α - γ * 1 / 4) * ‖(0 : ℝ) - 0‖ ^ 2 <
      ‖vrNextZ F 0 γ α 0 1 0 - 0‖ ^ 2 := by
    rw [hnext, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, sq_abs]
    norm_num [α, γ]
  have hw : (1 - min 1 (p / (1 - α)) * (γ * 1 / 4)) * vrWeightedPotential α p (0 : ℝ) (1, 0) <
      pmfExpect (bernoulliBoolPMF p (by norm_num [p, α]) (by norm_num [p, α]))
        (fun b ↦ vrWeightedPotential α p (0 : ℝ) (vrStepDet F 0 γ α 0 b (1, 0))) := by
    rw [pmfExpect_vrStepDet_vrWeightedPotential]
    simp only [hnext, vrWeightedPotential_mk, sub_zero, Real.norm_eq_abs, sq_abs, α, p, γ]
    norm_num
  exact ⟨fun _ _ _ ↦ by simp [F], fun _ _ _ ↦ by simp [F], hp, hc, hlsc, hvi, by norm_num [α],
    by norm_num [α], by norm_num [p, α], by norm_num [p, α], by norm_num [α, γ], le_rfl,
    hdet, hw⟩

end VRCounterexamples

end Papers.arxiv_2509_04133
