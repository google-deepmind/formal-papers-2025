module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Dandan Wang, Zixuan Liu, and
Jie Lu, "Distributed Nonconvex Optimization with Double Privacy Protection and Exact
Convergence", arXiv:2511.02283 (v1), https://arxiv.org/abs/2511.02283. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_02283.PrivacyGuarantee

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Finite-Horizon Differential Privacy (Theorem 3)

Inductive `shiftExtendMeasure` decomposition via adaptive prefix state reconstruction and the
finite-horizon pure $(\varepsilon, 0)$-indistinguishability and Bayesian posterior privacy bounds
(Theorem 3) of Zichong Ou, Dandan Wang, Zixuan Liu, and Jie Lu, *Distributed Nonconvex
Optimization with Double Privacy Protection and Exact Convergence* (`arXiv:2511.02283v1`), proved
under standard Lean axioms. Repaired Corollary 1 parameter intervals and counterexamples to
unamended inequalities in the differential privacy analysis follow in `PrivacyParameters.lean`.

## Main declarations

- **Theorem 3 (`single-column_SupplementaryMaterial.tex:544-548` and Definition 2 Bayesian
  posterior privacy at `single-column_SupplementaryMaterial.tex:250-256`)**:
  `dpp2GenTranscript_isApproxIndistinguishable`, `dpp2Transcript_isApproxIndistinguishable`,
  `dpp2GenTranscript_posterior_prob_le`, `dpp2Transcript_posterior_prob_le`.

## Source correspondence

From `single-column_SupplementaryMaterial.tex`
(`arXiv:2511.02283v1`), proved under standard Lean axioms:
- Section V, Theorem 3 (`single-column_SupplementaryMaterial.tex:544-548`) and Appendix Proof of
  Theorem 3 (`single-column_SupplementaryMaterial.tex:902-953`):
  `dpp2GenTranscript_isApproxIndistinguishable`, `dpp2Transcript_isApproxIndistinguishable`,
  `dpp2GenTranscript_posterior_prob_le`, `dpp2Transcript_posterior_prob_le`.

## Formalization Notes

- **Omission of $\alpha \bar{M} < 1$ in Theorem 3**: In Theorem 3, the sum
  bound $\sum_{k=1}^K \sqrt{d}((\alpha u_{e,i_0})^{-1} + u_{w,i_0}^{-1}) \alpha \delta /
  (r_{i_0}^k (1 - \alpha \bar{M})) \le \varepsilon$ is stated without $\alpha \bar{M} < 1$, which
  is made explicit as `hαM : α * maxSmoothness M < 1` in the theorems above (with the
  counterexample and repaired Corollary 1 formalized in `PrivacyParameters.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02283

open InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Kronecker Matrix RealInnerProductSpace

/-! ### 1. Adaptive Prefix Reconstruction and `shiftExtendMeasure` Decomposition -/

section AdaptivePrefixReconstruction

variable {N d : ℕ}

private def trajState (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d)
  | 0 => (x₀, 0, 0)
  | k + 1 =>
    let s := trajState f L ρ α β η nextD nextQ w e x₀ k
    let y := dpp2MsgY (η k) s.1 s.2.1 (w k)
    let z := dpp2MsgZ f L ρ (η k) s.1 s.2.2 y (e k)
    (dpp2NextX L α β s.1 (w k) z (e k), nextD k s.2.1 y, nextQ k s.2.2 y)

private lemma trajState_eq_dpp2GenState (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ k : ℕ, trajState f L ρ α β η (fun t ↦ dpp2GenNextD ρ τ (η t))
        (fun t ↦ dpp2GenNextQ L ρ τ (η t)) w e x₀ k =
      dpp2GenState f L ρ τ α β η w e x₀ k
  | 0 => by simp [trajState]
  | k + 1 => by
    rw [trajState, dpp2GenState_succ]; dsimp only
    rw [trajState_eq_dpp2GenState f L ρ τ α β η w e x₀ k]

private lemma trajState_eq_dpp2State (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ k : ℕ, trajState f L ρ α β η (fun t ↦ dpp2NextD (η t))
        (fun t ↦ dpp2NextQ L ρ (η t)) w e x₀ k =
      dpp2State f L ρ α β η w e x₀ k
  | 0 => by simp [trajState]
  | k + 1 => by
    rw [trajState, dpp2State_succ]; dsimp only
    rw [trajState_eq_dpp2State f L ρ α β η w e x₀ k]

private def trajTranscript (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ)
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :
    Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) :=
  fun t ↦
    let s := trajState f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ t.1
    let y := dpp2MsgY (η t.1) s.1 s.2.1 (ω t).1
    (y, dpp2MsgZ f L ρ (η t.1) s.1 s.2.2 y (ω t).2)

private lemma trajTranscript_eq_dpp2GenTranscript (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    trajTranscript f L ρ α β η (fun t ↦ dpp2GenNextD ρ τ (η t))
      (fun t ↦ dpp2GenNextQ L ρ τ (η t)) x₀ K = dpp2GenTranscript f L ρ τ α β η x₀ K := by
  funext ω t
  simp only [trajTranscript, dpp2GenTranscript_apply, trajState_eq_dpp2GenState]

private lemma trajTranscript_eq_dpp2Transcript (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    trajTranscript f L ρ α β η (fun t ↦ dpp2NextD (η t))
      (fun t ↦ dpp2NextQ L ρ (η t)) x₀ K = dpp2Transcript f L ρ α β η x₀ K := by
  funext ω t
  simp only [trajTranscript, dpp2Transcript_apply, trajState_eq_dpp2State]

private lemma trajState_congr (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    {w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d)}
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ {k : ℕ}, (∀ t < k, w₁ t = w₂ t ∧ e₁ t = e₂ t) →
      trajState f L ρ α β η nextD nextQ w₁ e₁ x₀ k =
        trajState f L ρ α β η nextD nextQ w₂ e₂ x₀ k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := trajState_congr f L ρ α β η nextD nextQ x₀ fun t ht ↦ h t (Nat.lt_succ_of_lt ht)
    obtain ⟨hw, he⟩ := h k (Nat.lt_succ_self k)
    simp only [trajState, ih, hw, he]

private def reconStep (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (k : ℕ)
    (s : EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d))
    (yz : EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :
    EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) :=
  let x' := yz.1 - (1 - η k) • s.2.1 -
    α • (gradient (stackedObjective f) s.1 + η k • s.2.2 + ρ • L.toEuclideanLin yz.1) +
    β • L.toEuclideanLin yz.2
  (x', nextD k s.2.1 yz.1, nextQ k s.2.2 yz.1)

private def reconState (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ k : ℕ, (Fin k → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) →
      EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ×
        EuclideanSpace ℝ (Fin N × Fin d)
  | 0, _ => (x₀, 0, 0)
  | k + 1, obs =>
    reconStep f L ρ α β η nextD nextQ k
      (reconState f L ρ α β η nextD nextQ x₀ k (Fin.init obs)) (obs (Fin.last k))

private def shiftY (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ)
    (obs : Fin k → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :
    EuclideanSpace ℝ (Fin N × Fin d) :=
  let s := reconState f L ρ α β η nextD nextQ x₀ k obs
  s.1 + (1 - η k) • s.2.1

private def shiftZ (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ)
    (p : (Fin k → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) ×
      EuclideanSpace ℝ (Fin N × Fin d)) :
    EuclideanSpace ℝ (Fin N × Fin d) :=
  let s := reconState f L ρ α β η nextD nextQ x₀ k p.1
  gradient (stackedObjective f) s.1 + η k • s.2.2 + ρ • L.toEuclideanLin p.2

private lemma measurable_reconState
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    {nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d)}
    (hD : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextD t p.1 p.2))
    (hQ : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextQ t p.1 p.2))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ k : ℕ, Measurable (reconState f L ρ α β η nextD nextQ x₀ k)
  | 0 => measurable_const
  | k + 1 => by
    have ih := measurable_reconState f L ρ α β η hD hQ x₀ k
    have hgrad : Measurable (gradient (stackedObjective f)) := TauCeti.measurable_gradient _
    have hL : Measurable L.toEuclideanLin :=
      L.toEuclideanLin.continuous_of_finiteDimensional.measurable
    let Obs := Fin (k + 1) →
      EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)
    have hinit : Measurable (fun obs : Obs ↦ Fin.init obs) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
    have hs := ih.comp hinit
    have hyz : Measurable (fun obs : Obs ↦ obs (Fin.last k)) :=
      measurable_pi_apply (Fin.last k)
    have hd : Measurable (fun obs : Obs ↦ nextD k (reconState f L ρ α β η nextD nextQ x₀ k
        (Fin.init obs)).2.1 (obs (Fin.last k)).1) :=
      (hD k).comp
        ((measurable_fst.comp (measurable_snd.comp hs)).prodMk (measurable_fst.comp hyz))
    have hq : Measurable (fun obs : Obs ↦ nextQ k (reconState f L ρ α β η nextD nextQ x₀ k
        (Fin.init obs)).2.2 (obs (Fin.last k)).1) :=
      (hQ k).comp
        ((measurable_snd.comp (measurable_snd.comp hs)).prodMk (measurable_fst.comp hyz))
    simp only [reconState, reconStep]
    have hx' : Measurable (fun obs : Obs ↦
        (obs (Fin.last k)).1 - (1 - η k) • (reconState f L ρ α β η nextD nextQ x₀ k
            (Fin.init obs)).2.1 -
          α • (gradient (stackedObjective f) (reconState f L ρ α β η nextD nextQ x₀ k
              (Fin.init obs)).1 +
            η k • (reconState f L ρ α β η nextD nextQ x₀ k (Fin.init obs)).2.2 +
            ρ • L.toEuclideanLin (obs (Fin.last k)).1) +
          β • L.toEuclideanLin (obs (Fin.last k)).2) := by
      have h1 : Measurable (fun obs : Obs ↦ (obs (Fin.last k)).1) :=
        measurable_fst.comp hyz
      have h2 : Measurable (fun obs : Obs ↦ (1 - η k) •
          (reconState f L ρ α β η nextD nextQ x₀ k (Fin.init obs)).2.1) :=
        (measurable_fst.comp (measurable_snd.comp hs)).const_smul (1 - η k)
      have h3 : Measurable (fun obs : Obs ↦ gradient (stackedObjective f)
          (reconState f L ρ α β η nextD nextQ x₀ k (Fin.init obs)).1) :=
        hgrad.comp (measurable_fst.comp hs)
      have h4 : Measurable (fun obs : Obs ↦ η k •
          (reconState f L ρ α β η nextD nextQ x₀ k (Fin.init obs)).2.2) :=
        (measurable_snd.comp (measurable_snd.comp hs)).const_smul (η k)
      have h5 : Measurable (fun obs : Obs ↦ ρ • L.toEuclideanLin (obs (Fin.last k)).1) :=
        (hL.comp h1).const_smul ρ
      have h6 : Measurable (fun obs : Obs ↦ β • L.toEuclideanLin (obs (Fin.last k)).2) :=
        (hL.comp (measurable_snd.comp hyz)).const_smul β
      exact ((h1.sub h2).sub (((h3.add h4).add h5).const_smul α)).add h6
    exact hx'.prodMk (hd.prodMk hq)

private lemma measurable_shiftY (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    {nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d)}
    (hD : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextD t p.1 p.2))
    (hQ : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextQ t p.1 p.2))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    Measurable (shiftY f L ρ α β η nextD nextQ x₀ k) := by
  have hs := measurable_reconState f L ρ α β η hD hQ x₀ k
  exact (measurable_fst.comp hs).add
    ((measurable_fst.comp (measurable_snd.comp hs)).const_smul (1 - η k))

private lemma measurable_shiftZ (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    {nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d)}
    (hD : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextD t p.1 p.2))
    (hQ : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextQ t p.1 p.2))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    Measurable (shiftZ f L ρ α β η nextD nextQ x₀ k) := by
  have hs : Measurable (fun p :
      (Fin k → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) ×
        EuclideanSpace ℝ (Fin N × Fin d) ↦
      reconState f L ρ α β η nextD nextQ x₀ k p.1) :=
    (measurable_reconState f L ρ α β η hD hQ x₀ k).comp measurable_fst
  have hgrad : Measurable (gradient (stackedObjective f)) := TauCeti.measurable_gradient _
  have hL : Measurable L.toEuclideanLin :=
    L.toEuclideanLin.continuous_of_finiteDimensional.measurable
  exact ((hgrad.comp (measurable_fst.comp hs)).add
    ((measurable_snd.comp (measurable_snd.comp hs)).const_smul (η k))).add
    ((hL.comp measurable_snd).const_smul ρ)

private def iterTranscriptMeasure (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (r u_w u_e : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ k : ℕ, Measure (Fin k → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d))
  | 0 => Measure.dirac default
  | k + 1 =>
    let μ₁ := shiftExtendMeasure (iterTranscriptMeasure f L ρ α β η nextD nextQ r u_w u_e x₀ k)
      (stackedLaplaceMeasure 0 (noiseScale r u_w k))
      (shiftY f L ρ α β η nextD nextQ x₀ k)
    (shiftExtendMeasure μ₁
      (stackedLaplaceMeasure 0 (noiseScale r u_e k))
      (shiftZ f L ρ α β η nextD nextQ x₀ k)).map
      (fun p ↦ Fin.snoc p.1.1 (p.1.2, p.2))

private lemma isFiniteMeasure_iterTranscriptMeasure (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (r u_w u_e : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ k : ℕ, IsFiniteMeasure (iterTranscriptMeasure f L ρ α β η nextD nextQ r u_w u_e x₀ k)
  | 0 => by rw [iterTranscriptMeasure]; infer_instance
  | k + 1 => by
    have _ := isFiniteMeasure_iterTranscriptMeasure f L ρ α β η nextD nextQ r u_w u_e x₀ k
    rw [iterTranscriptMeasure]; infer_instance

private lemma reconState_trajTranscript (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ)
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ {m : ℕ} (hm : m ≤ K),
      reconState f L ρ α β η nextD nextQ x₀ m
          (fun j : Fin m ↦ trajTranscript f L ρ α β η nextD nextQ x₀ K ω
            ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) =
        trajState f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ m
  | 0, _ => rfl
  | m + 1, hm => by
    have ih := reconState_trajTranscript f L ρ α β η nextD nextQ x₀ K ω (Nat.le_of_lt hm)
    have hinit : Fin.init (fun j : Fin (m + 1) ↦
        trajTranscript f L ρ α β η nextD nextQ x₀ K ω ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) =
        fun j : Fin m ↦ trajTranscript f L ρ α β η nextD nextQ x₀ K ω
          ⟨j.1, lt_of_lt_of_le j.isLt (Nat.le_of_lt hm)⟩ := by
      ext j <;> rfl
    rw [reconState, hinit, ih]
    dsimp only [Fin.last, trajTranscript, trajState, reconStep]
    have hw : (ω ⟨m, hm⟩).1 = horizonNoiseW ω m := (horizonNoiseW_coe ω ⟨m, hm⟩).symm
    have he : (ω ⟨m, hm⟩).2 = horizonNoiseE ω m := (horizonNoiseE_coe ω ⟨m, hm⟩).symm
    refine Prod.ext ?_ (Prod.ext (by rw [hw]) (by rw [hw]))
    simp only [dpp2NextX_def, dpp2MsgY_def, dpp2MsgZ_def, hw, he]
    module

private lemma insertNth_last_eq_snoc {α : Type*} {k : ℕ} (p : α) (f : Fin k → α) :
    Fin.insertNth (α := fun _ ↦ α) (Fin.last k) p f = Fin.snoc (α := fun _ ↦ α) f p :=
  Fin.insertNth_last' p f

private lemma measurable_snoc_pair {α : Type*} [MeasurableSpace α] (k : ℕ) :
    Measurable (fun p : ((Fin k → α × α) × α) × α ↦
      Fin.snoc (α := fun _ ↦ α × α) p.1.1 (p.1.2, p.2)) := by
  refine measurable_pi_iff.mpr fun t ↦ Fin.lastCases ?_ ?_ t
  · simp only [Fin.snoc_last]; exact measurable_fst.snd.prodMk measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst.fst

private def trajStep (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (k : ℕ)
    (s : EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d))
    (we : EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :
    EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) :=
  let y := dpp2MsgY (η k) s.1 s.2.1 we.1
  let z := dpp2MsgZ f L ρ (η k) s.1 s.2.2 y we.2
  (dpp2NextX L α β s.1 we.1 z we.2, nextD k s.2.1 y, nextQ k s.2.2 y)

private lemma measurable_trajStep (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    {nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d)}
    (hD : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextD t p.1 p.2))
    (hQ : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextQ t p.1 p.2))
    (k : ℕ) :
    Measurable (fun p :
      (EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ×
        EuclideanSpace ℝ (Fin N × Fin d)) ×
      (EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) ↦
      trajStep f L ρ α β η nextD nextQ k p.1 p.2) := by
  have hgrad : Measurable (gradient (stackedObjective f)) := TauCeti.measurable_gradient _
  have hL : Measurable L.toEuclideanLin :=
    L.toEuclideanLin.continuous_of_finiteDimensional.measurable
  let V := EuclideanSpace ℝ (Fin N × Fin d)
  let P := (V × V × V) × (V × V)
  have hsx : Measurable (fun p : P ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hsd : Measurable (fun p : P ↦ p.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hsq : Measurable (fun p : P ↦ p.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hw : Measurable (fun p : P ↦ p.2.1) := measurable_fst.comp measurable_snd
  have he : Measurable (fun p : P ↦ p.2.2) := measurable_snd.comp measurable_snd
  have hy : Measurable (fun p : P ↦ dpp2MsgY (η k) p.1.1 p.1.2.1 p.2.1) := by
    simp only [dpp2MsgY_def]
    exact (hsx.add (hsd.const_smul (1 - η k))).add hw
  have hz : Measurable (fun p : P ↦
      dpp2MsgZ f L ρ (η k) p.1.1 p.1.2.2 (dpp2MsgY (η k) p.1.1 p.1.2.1 p.2.1) p.2.2) := by
    simp only [dpp2MsgZ_def]
    exact (((hgrad.comp hsx).add (hsq.const_smul (η k))).add
      ((hL.comp hy).const_smul ρ)).add he
  have hx : Measurable (fun p : P ↦ dpp2NextX L α β p.1.1 p.2.1
      (dpp2MsgZ f L ρ (η k) p.1.1 p.1.2.2 (dpp2MsgY (η k) p.1.1 p.1.2.1 p.2.1) p.2.2)
      p.2.2) := by
    simp only [dpp2NextX_def]
    exact ((hsx.add hw).sub ((hz.sub he).const_smul α)).add ((hL.comp hz).const_smul β)
  have hd : Measurable (fun p : P ↦
      nextD k p.1.2.1 (dpp2MsgY (η k) p.1.1 p.1.2.1 p.2.1)) :=
    (hD k).comp (hsd.prodMk hy)
  have hq : Measurable (fun p : P ↦
      nextQ k p.1.2.2 (dpp2MsgY (η k) p.1.1 p.1.2.1 p.2.1)) :=
    (hQ k).comp (hsq.prodMk hy)
  exact hx.prodMk (hd.prodMk hq)

private lemma measurable_trajOut (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ η_t : ℝ) :
    Measurable (fun p :
      (EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ×
        EuclideanSpace ℝ (Fin N × Fin d)) ×
      (EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) ↦
      let y := dpp2MsgY η_t p.1.1 p.1.2.1 p.2.1
      (y, dpp2MsgZ f L ρ η_t p.1.1 p.1.2.2 y p.2.2)) := by
  have hgrad : Measurable (gradient (stackedObjective f)) := TauCeti.measurable_gradient _
  have hL : Measurable L.toEuclideanLin :=
    L.toEuclideanLin.continuous_of_finiteDimensional.measurable
  let V := EuclideanSpace ℝ (Fin N × Fin d)
  let P := (V × V × V) × (V × V)
  have hsx : Measurable (fun p : P ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hsd : Measurable (fun p : P ↦ p.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hsq : Measurable (fun p : P ↦ p.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hw : Measurable (fun p : P ↦ p.2.1) := measurable_fst.comp measurable_snd
  have he : Measurable (fun p : P ↦ p.2.2) := measurable_snd.comp measurable_snd
  have hy : Measurable (fun p : P ↦ dpp2MsgY η_t p.1.1 p.1.2.1 p.2.1) := by
    simp only [dpp2MsgY_def]
    exact (hsx.add (hsd.const_smul (1 - η_t))).add hw
  have hz : Measurable (fun p : P ↦
      dpp2MsgZ f L ρ η_t p.1.1 p.1.2.2 (dpp2MsgY η_t p.1.1 p.1.2.1 p.2.1) p.2.2) := by
    simp only [dpp2MsgZ_def]
    exact (((hgrad.comp hsx).add (hsq.const_smul η_t)).add
      ((hL.comp hy).const_smul ρ)).add he
  exact hy.prodMk hz

private lemma measurable_horizonNoiseW (K k : ℕ) :
    Measurable (fun ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ horizonNoiseW ω k) := by
  by_cases hk : k < K
  · simp only [horizonNoiseW_apply, hk, ↓reduceDIte]
    exact measurable_fst.comp (measurable_pi_apply (⟨k, hk⟩ : Fin K))
  · simp only [horizonNoiseW_apply, hk, ↓reduceDIte]
    exact measurable_const

private lemma measurable_horizonNoiseE (K k : ℕ) :
    Measurable (fun ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ horizonNoiseE ω k) := by
  by_cases hk : k < K
  · simp only [horizonNoiseE_apply, hk, ↓reduceDIte]
    exact measurable_snd.comp (measurable_pi_apply (⟨k, hk⟩ : Fin K))
  · simp only [horizonNoiseE_apply, hk, ↓reduceDIte]
    exact measurable_const

private lemma measurable_trajTranscript (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    {nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d)}
    (hD : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextD t p.1 p.2))
    (hQ : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextQ t p.1 p.2))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    Measurable (trajTranscript f L ρ α β η nextD nextQ x₀ K) := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  have hstate : ∀ m : ℕ, Measurable (fun ω : Fin K →
      EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ↦
      trajState f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ m) := by
    intro m
    induction m with
    | zero => exact measurable_const
    | succ m ih =>
      exact (measurable_trajStep f L ρ α β η hD hQ m).comp
        (ih.prodMk ((measurable_horizonNoiseW K m).prodMk (measurable_horizonNoiseE K m)))
  exact (measurable_trajOut f L ρ (η t.1)).comp
    ((hstate t.1).prodMk (measurable_pi_apply t))

private lemma trajTranscriptMeasure_eq_iter (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    {nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d)}
    (hD : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextD t p.1 p.2))
    (hQ : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextQ t p.1 p.2))
    (r u_w u_e : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ k : ℕ, (horizonNoiseMeasure (d := d) r u_w u_e k).map
        (trajTranscript f L ρ α β η nextD nextQ x₀ k) =
      iterTranscriptMeasure f L ρ α β η nextD nextQ r u_w u_e x₀ k := by
  intro k
  induction k with
  | zero =>
    have hprob0 : IsProbabilityMeasure (horizonNoiseMeasure (d := d) r u_w u_e 0) := by
      refine ⟨?_⟩
      rw [horizonNoiseMeasure_def, Measure.pi_univ]
      simp
    have hmap : IsProbabilityMeasure ((horizonNoiseMeasure (d := d) r u_w u_e 0).map
        (trajTranscript f L ρ α β η nextD nextQ x₀ 0)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_trajTranscript f L ρ α β η hD hQ x₀ 0).aemeasurable).mpr hprob0
    rw [iterTranscriptMeasure]
    ext E hE
    by_cases hmem : (default : Fin 0 →
        EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) ∈ E
    · have huniv : E = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
        rw [Subsingleton.elim x default]; exact hmem
      simp [huniv]
    · have hemp : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        rw [Subsingleton.elim x default] at hx; exact hmem hx
      simp [hemp]
  | succ k ih =>
    let V := EuclideanSpace ℝ (Fin N × Fin d)
    set μw := stackedLaplaceMeasure (d := d) 0 (noiseScale r u_w k)
    set μe := stackedLaplaceMeasure (d := d) 0 (noiseScale r u_e k)
    set πk := horizonNoiseMeasure (d := d) r u_w u_e k
    set Tk := trajTranscript f L ρ α β η nextD nextQ x₀ k
    set sY := shiftY f L ρ α β η nextD nextQ x₀ k
    set sZ := shiftZ f L ρ α β η nextD nextQ x₀ k
    have hmTk : Measurable Tk := measurable_trajTranscript f L ρ α β η hD hQ x₀ k
    have hmTk1 : Measurable (trajTranscript f L ρ α β η nextD nextQ x₀ (k + 1)) :=
      measurable_trajTranscript f L ρ α β η hD hQ x₀ (k + 1)
    have hmsY : Measurable sY := measurable_shiftY f L ρ α β η hD hQ x₀ k
    have hmsZ : Measurable sZ := measurable_shiftZ f L ρ α β η hD hQ x₀ k
    have _ : IsFiniteMeasure (iterTranscriptMeasure f L ρ α β η nextD nextQ r u_w u_e x₀ k) :=
      isFiniteMeasure_iterTranscriptMeasure f L ρ α β η nextD nextQ r u_w u_e x₀ k
    have hsplit : horizonNoiseMeasure (d := d) r u_w u_e (k + 1) =
        ((πk.prod μw).prod μe).map (fun q : ((Fin k → V × V) × V) × V ↦
          Fin.snoc (α := fun _ ↦ V × V) q.1.1 (q.1.2, q.2)) := by
      have hmp := (measurePreserving_piFinSuccAbove
        (fun t : Fin (k + 1) ↦ stepNoiseMeasure (d := d) r u_w u_e t.1) (Fin.last k)).symm
      have hpi_eq : (Measure.pi fun j : Fin k ↦
          stepNoiseMeasure (d := d) r u_w u_e ((Fin.last k).succAbove j).1) = πk := by
        simp only [πk, horizonNoiseMeasure_def]
        congr 1; funext j; simp [Fin.succAbove_last]
      have hstep : stepNoiseMeasure (d := d) r u_w u_e k = μw.prod μe :=
        stepNoiseMeasure_def r u_w u_e k
      have h1 : horizonNoiseMeasure (d := d) r u_w u_e (k + 1) =
          ((μw.prod μe).prod πk).map
            (fun q : (V × V) × (Fin k → V × V) ↦
              Fin.insertNth (α := fun _ ↦ V × V) (Fin.last k) q.1 q.2) := by
        rw [horizonNoiseMeasure_def, ← hmp.map_eq]
        simp only [Fin.val_last, hpi_eq, hstep]
        rfl
      have hswap : (πk.prod (μw.prod μe)).map Prod.swap = (μw.prod μe).prod πk :=
        Measure.prod_swap
      have hassoc : ((πk.prod μw).prod μe).map
          (MeasurableEquiv.prodAssoc :
            ((Fin k → V × V) × V) × V ≃ᵐ (Fin k → V × V) × (V × V)) =
          πk.prod (μw.prod μe) :=
        (measurePreserving_prodAssoc πk μw μe).map_eq
      have hins_meas : Measurable (fun q : (V × V) × (Fin k → V × V) ↦
          Fin.insertNth (α := fun _ ↦ V × V) (Fin.last k) q.1 q.2) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ V × V)
          (Fin.last k)).symm.measurable
      rw [h1, ← hswap, ← hassoc, Measure.map_map hins_meas measurable_swap,
        Measure.map_map (hins_meas.comp measurable_swap) MeasurableEquiv.prodAssoc.measurable]
      congr 1; funext q
      exact insertNth_last_eq_snoc (q.1.2, q.2) q.1.1
    have hLHS : (horizonNoiseMeasure (d := d) r u_w u_e (k + 1)).map
          (trajTranscript f L ρ α β η nextD nextQ x₀ (k + 1)) =
        ((πk.prod μw).prod μe).map (fun q : ((Fin k → V × V) × V) × V ↦
          trajTranscript f L ρ α β η nextD nextQ x₀ (k + 1)
            (Fin.snoc (α := fun _ ↦ V × V) q.1.1 (q.1.2, q.2))) := by
      rw [hsplit, Measure.map_map hmTk1 (measurable_snoc_pair (α := V) k)]; rfl
    have hmap1 : (πk.map Tk).prod μw = (πk.prod μw).map (Prod.map Tk id) := by
      simpa using Measure.map_prod_map πk μw hmTk measurable_id
    have hg1 : Measurable (fun p : (Fin k → V × V) × V ↦ (p.1, sY p.1 + p.2)) :=
      measurable_fst.prodMk ((hmsY.comp measurable_fst).add measurable_snd)
    have hf1 : Measurable (fun q : (Fin k → V × V) × V ↦ (Tk q.1, sY (Tk q.1) + q.2)) :=
      (hmTk.comp measurable_fst).prodMk
        (((hmsY.comp hmTk).comp measurable_fst).add measurable_snd)
    have hmu1 : shiftExtendMeasure (iterTranscriptMeasure f L ρ α β η nextD nextQ r u_w u_e x₀ k)
          μw sY =
        (πk.prod μw).map (fun q : (Fin k → V × V) × V ↦ (Tk q.1, sY (Tk q.1) + q.2)) := by
      rw [← ih, shiftExtendMeasure_def, hmap1, Measure.map_map hg1 (hmTk.prodMap measurable_id)]
      rfl
    have hmap2 : (shiftExtendMeasure
          (iterTranscriptMeasure f L ρ α β η nextD nextQ r u_w u_e x₀ k) μw sY).prod μe =
        ((πk.prod μw).prod μe).map (Prod.map
          (fun q : (Fin k → V × V) × V ↦ (Tk q.1, sY (Tk q.1) + q.2)) id) := by
      rw [hmu1]; simpa using Measure.map_prod_map (πk.prod μw) μe hf1 measurable_id
    have hg2 : Measurable (fun q : ((Fin k → V × V) × V) × V ↦ (q.1, sZ q.1 + q.2)) :=
      measurable_fst.prodMk ((hmsZ.comp measurable_fst).add measurable_snd)
    have hRHS : iterTranscriptMeasure f L ρ α β η nextD nextQ r u_w u_e x₀ (k + 1) =
        ((πk.prod μw).prod μe).map (fun q : ((Fin k → V × V) × V) × V ↦
          Fin.snoc (α := fun _ ↦ V × V) (Tk q.1.1) (sY (Tk q.1.1) + q.1.2,
            sZ (Tk q.1.1, sY (Tk q.1.1) + q.1.2) + q.2)) := by
      rw [iterTranscriptMeasure]
      rw [shiftExtendMeasure_def, hmap2, Measure.map_map hg2 (hf1.prodMap measurable_id),
        Measure.map_map (measurable_snoc_pair (α := V) k)
          (hg2.comp (hf1.prodMap measurable_id))]
      rfl
    rw [hLHS, hRHS]
    congr 1
    funext q
    rcases q with ⟨⟨ω₀, w⟩, e⟩
    dsimp only
    funext t
    have hprefix : ∀ m ≤ k,
        trajState f L ρ α β η nextD nextQ (horizonNoiseW (Fin.snoc ω₀ (w, e)))
          (horizonNoiseE (Fin.snoc ω₀ (w, e))) x₀ m =
        trajState f L ρ α β η nextD nextQ (horizonNoiseW ω₀) (horizonNoiseE ω₀) x₀ m := by
      intro m hm
      refine trajState_congr f L ρ α β η nextD nextQ x₀ fun j hj ↦ ?_
      have hj' : j < k := lt_of_lt_of_le hj hm
      have hw : horizonNoiseW (Fin.snoc (α := fun _ ↦ V × V) ω₀ (w, e)) j =
          horizonNoiseW ω₀ j := by
        calc horizonNoiseW (Fin.snoc (α := fun _ ↦ V × V) ω₀ (w, e)) j
            = horizonNoiseW (Fin.snoc (α := fun _ ↦ V × V) ω₀ (w, e))
                (⟨j, hj'⟩ : Fin k).castSucc.1 := rfl
          _ = (Fin.snoc (α := fun _ ↦ V × V) ω₀ (w, e) (⟨j, hj'⟩ : Fin k).castSucc).1 :=
              horizonNoiseW_coe _ _
          _ = (ω₀ ⟨j, hj'⟩).1 := by rw [Fin.snoc_castSucc]
          _ = horizonNoiseW ω₀ j := (horizonNoiseW_coe ω₀ ⟨j, hj'⟩).symm
      have he : horizonNoiseE (Fin.snoc (α := fun _ ↦ V × V) ω₀ (w, e)) j =
          horizonNoiseE ω₀ j := by
        calc horizonNoiseE (Fin.snoc (α := fun _ ↦ V × V) ω₀ (w, e)) j
            = horizonNoiseE (Fin.snoc (α := fun _ ↦ V × V) ω₀ (w, e))
                (⟨j, hj'⟩ : Fin k).castSucc.1 := rfl
          _ = (Fin.snoc (α := fun _ ↦ V × V) ω₀ (w, e) (⟨j, hj'⟩ : Fin k).castSucc).2 :=
              horizonNoiseE_coe _ _
          _ = (ω₀ ⟨j, hj'⟩).2 := by rw [Fin.snoc_castSucc]
          _ = horizonNoiseE ω₀ j := (horizonNoiseE_coe ω₀ ⟨j, hj'⟩).symm
      exact ⟨hw, he⟩
    refine Fin.lastCases ?_ ?_ t
    · simp only [Fin.snoc_last, trajTranscript, Fin.val_last]
      have hsk := hprefix k le_rfl
      have hrecon : reconState f L ρ α β η nextD nextQ x₀ k (Tk ω₀) =
          trajState f L ρ α β η nextD nextQ (horizonNoiseW ω₀) (horizonNoiseE ω₀) x₀ k := by
        simpa [Tk] using reconState_trajTranscript f L ρ α β η nextD nextQ x₀ k ω₀ le_rfl
      rw [hsk, ← hrecon]
      simp only [sY, sZ, shiftY, shiftZ, dpp2MsgY_def, dpp2MsgZ_def]
    · intro j
      have hj := hprefix j.1 (Nat.le_of_lt j.isLt)
      simp only [Fin.snoc_castSucc, trajTranscript, Tk, Fin.val_castSucc, hj]

private def reconW (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ)
    (obs : Fin k → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d))
    (j : ℕ) : EuclideanSpace ℝ (Fin N × Fin d) :=
  if hj : j < k then
    let s := reconState F L ρ α β η nextD nextQ x₀ j
      (fun t : Fin j ↦ obs ⟨t.1, lt_trans t.isLt hj⟩)
    (obs ⟨j, hj⟩).1 - s.1 - (1 - η j) • s.2.1
  else 0

private def reconE (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ)
    (obs : Fin k → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d))
    (j : ℕ) : EuclideanSpace ℝ (Fin N × Fin d) :=
  if hj : j < k then
    let s := reconState F L ρ α β η nextD nextQ x₀ j
      (fun t : Fin j ↦ obs ⟨t.1, lt_trans t.isLt hj⟩)
    (obs ⟨j, hj⟩).2 -
      (gradient (stackedObjective F) s.1 + η j • s.2.2 + ρ • L.toEuclideanLin (obs ⟨j, hj⟩).1)
  else 0

private lemma trajState_recon_eq (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ)
    (obs : Fin k → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ {j : ℕ} (hj : j ≤ k),
      trajState F L ρ α β η nextD nextQ
          (reconW F L ρ α β η nextD nextQ x₀ k obs)
          (reconE F L ρ α β η nextD nextQ x₀ k obs) x₀ j =
        reconState F L ρ α β η nextD nextQ x₀ j
          (fun t : Fin j ↦ obs ⟨t.1, lt_of_lt_of_le t.isLt hj⟩)
  | 0, _ => rfl
  | j + 1, hj => by
    have hj' : j < k := hj
    have ih := trajState_recon_eq F L ρ α β η nextD nextQ x₀ k obs (Nat.le_of_lt hj')
    have hinit : Fin.init (fun t : Fin (j + 1) ↦ obs ⟨t.1, lt_of_lt_of_le t.isLt hj⟩) =
        fun t : Fin j ↦ obs ⟨t.1, lt_of_lt_of_le t.isLt (Nat.le_of_lt hj')⟩ := by
      ext t <;> rfl
    rw [reconState, hinit, ← ih]
    dsimp only [trajState]
    set s := trajState F L ρ α β η nextD nextQ
      (reconW F L ρ α β η nextD nextQ x₀ k obs)
      (reconE F L ρ α β η nextD nextQ x₀ k obs) x₀ j
    have hy : dpp2MsgY (η j) s.1 s.2.1 (reconW F L ρ α β η nextD nextQ x₀ k obs j) =
        (obs ⟨j, hj'⟩).1 := by
      simp only [dpp2MsgY_def, reconW, hj', ↓reduceDIte, s, ih]
      module
    have hz : dpp2MsgZ F L ρ (η j) s.1 s.2.2 (obs ⟨j, hj'⟩).1
        (reconE F L ρ α β η nextD nextQ x₀ k obs j) = (obs ⟨j, hj'⟩).2 := by
      simp only [dpp2MsgZ_def, reconE, hj', ↓reduceDIte, s, ih]
      module
    rw [hy, hz]
    dsimp only [reconStep]
    simp only [Fin.val_last]
    refine Prod.ext ?_ rfl
    rw [dpp2NextX_def]
    simp only [reconW, reconE, hj', ↓reduceDIte, s, ih]
    module

private lemma recon_msgs_eq (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ)
    (obs : Fin k → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d))
    {j : ℕ} (hj : j < k) :
    let s := trajState F L ρ α β η nextD nextQ
      (reconW F L ρ α β η nextD nextQ x₀ k obs)
      (reconE F L ρ α β η nextD nextQ x₀ k obs) x₀ j
    dpp2MsgY (η j) s.1 s.2.1 (reconW F L ρ α β η nextD nextQ x₀ k obs j) = (obs ⟨j, hj⟩).1 ∧
      dpp2MsgZ F L ρ (η j) s.1 s.2.2
          (dpp2MsgY (η j) s.1 s.2.1 (reconW F L ρ α β η nextD nextQ x₀ k obs j))
          (reconE F L ρ α β η nextD nextQ x₀ k obs j) = (obs ⟨j, hj⟩).2 := by
  have hs := trajState_recon_eq F L ρ α β η nextD nextQ x₀ k obs (Nat.le_of_lt hj)
  have hy : dpp2MsgY (η j)
      (trajState F L ρ α β η nextD nextQ
        (reconW F L ρ α β η nextD nextQ x₀ k obs)
        (reconE F L ρ α β η nextD nextQ x₀ k obs) x₀ j).1
      (trajState F L ρ α β η nextD nextQ
        (reconW F L ρ α β η nextD nextQ x₀ k obs)
        (reconE F L ρ α β η nextD nextQ x₀ k obs) x₀ j).2.1
      (reconW F L ρ α β η nextD nextQ x₀ k obs j) = (obs ⟨j, hj⟩).1 := by
    simp only [dpp2MsgY_def, reconW, hj, ↓reduceDIte, hs]
    module
  refine ⟨hy, ?_⟩
  rw [hy]
  simp only [dpp2MsgZ_def, reconE, hj, ↓reduceDIte, hs]
  module

private lemma trajState_dual_eq_of_msgY_eq (f₁ f₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ {k : ℕ},
      (∀ t < k,
        dpp2MsgY (η t) (trajState f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).1
            (trajState f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).2.1 (w₁ t) =
          dpp2MsgY (η t) (trajState f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).1
            (trajState f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).2.1 (w₂ t)) →
      (trajState f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).2 =
        (trajState f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).2
  | 0, _ => rfl
  | k + 1, hy => by
    have ih := trajState_dual_eq_of_msgY_eq f₁ f₂ L ρ α β η nextD nextQ w₁ e₁ w₂ e₂ x₀
      fun t ht ↦ hy t (Nat.lt_succ_of_lt ht)
    have hyk := hy k (Nat.lt_succ_self k)
    dsimp only [trajState]
    rw [hyk, congrArg Prod.fst ih, congrArg Prod.snd ih]

private lemma trajState_primal_diff_succ_of_same_msgs
    (f₁ f₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {k : ℕ}
    (hy : ∀ t ≤ k,
      dpp2MsgY (η t) (trajState f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).1
          (trajState f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).2.1 (w₁ t) =
        dpp2MsgY (η t) (trajState f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).1
          (trajState f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).2.1 (w₂ t))
    (hz :
      let s₁ := trajState f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k
      let s₂ := trajState f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k
      dpp2MsgZ f₁ L ρ (η k) s₁.1 s₁.2.2 (dpp2MsgY (η k) s₁.1 s₁.2.1 (w₁ k)) (e₁ k) =
        dpp2MsgZ f₂ L ρ (η k) s₂.1 s₂.2.2 (dpp2MsgY (η k) s₂.1 s₂.2.1 (w₂ k)) (e₂ k)) :
    (trajState f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ (k + 1)).1 -
        (trajState f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ (k + 1)).1 =
      -α • (gradient (stackedObjective f₁) (trajState f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 -
        gradient (stackedObjective f₂) (trajState f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1) := by
  have hdual := trajState_dual_eq_of_msgY_eq f₁ f₂ L ρ α β η nextD nextQ w₁ e₁ w₂ e₂ x₀
    fun t ht ↦ hy t (Nat.le_of_lt ht)
  have hd : (trajState f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).2.1 =
      (trajState f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).2.1 := congrArg Prod.fst hdual
  have hq : (trajState f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).2.2 =
      (trajState f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).2.2 := congrArg Prod.snd hdual
  have hyk := hy k le_rfl
  dsimp only at hz
  have hnext : ∀ (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) w e,
      (trajState f L ρ α β η nextD nextQ w e x₀ (k + 1)).1 =
        let s := trajState f L ρ α β η nextD nextQ w e x₀ k
        let y := dpp2MsgY (η k) s.1 s.2.1 (w k)
        let z := dpp2MsgZ f L ρ (η k) s.1 s.2.2 y (e k)
        y - (1 - η k) • s.2.1 -
          α • (gradient (stackedObjective f) s.1 + η k • s.2.2 + ρ • L.toEuclideanLin y) +
          β • L.toEuclideanLin z := fun f w e ↦ by
    dsimp only [trajState]; rw [dpp2NextX_def, dpp2MsgY_def, dpp2MsgZ_def]; module
  rw [hnext f₁ w₁ e₁, hnext f₂ w₂ e₂]
  dsimp only
  rw [hz, hyk, hd, hq]
  module

private lemma trajState_slice_eq_of_ne_of_same_msgs
    {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {i : Fin N} (hi : i ≠ i₀) :
    ∀ {k : ℕ},
      (∀ t < k,
        dpp2MsgY (η t) (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).1
            (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).2.1 (w₁ t) =
          dpp2MsgY (η t) (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).1
            (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).2.1 (w₂ t)) →
      (∀ t < k,
        let s₁ := trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t
        let s₂ := trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t
        dpp2MsgZ F₁ L ρ (η t) s₁.1 s₁.2.2 (dpp2MsgY (η t) s₁.1 s₁.2.1 (w₁ t)) (e₁ t) =
          dpp2MsgZ F₂ L ρ (η t) s₂.1 s₂.2.2 (dpp2MsgY (η t) s₂.1 s₂.2.1 (w₂ t)) (e₂ t)) →
      nodeSlice (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 i =
        nodeSlice (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i
  | 0, _, _ => rfl
  | k + 1, hy, hz => by
    have ih := trajState_slice_eq_of_ne_of_same_msgs hadj L ρ α β η nextD nextQ w₁ e₁ w₂ e₂ x₀ hi
      (fun t ht ↦ hy t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hz t (Nat.lt_succ_of_lt ht))
    have hdiff := trajState_primal_diff_succ_of_same_msgs
      F₁ F₂ L ρ α β η nextD nextQ w₁ e₁ w₂ e₂ x₀
      (fun t ht ↦ hy t (Nat.lt_succ_of_le ht)) (hz k (Nat.lt_succ_self k))
    have hslice := congrArg (fun v ↦ nodeSlice v i) hdiff
    rw [nodeSlice_sub, neg_smul, nodeSlice_neg, nodeSlice_smul, nodeSlice_sub,
      nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).1 _) i,
      nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).2 _) i,
      hadj.2.1 i hi, ih, sub_self, smul_zero, neg_zero] at hslice
    exact sub_eq_zero.mp hslice

private lemma trajState_primal_norm_le_of_same_msgs [NeZero N]
    {M : Fin N → ℝ} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF₁ : IsSmoothLocalObjectives M F₁) {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (hα : 0 ≤ α) (hαM : α * maxSmoothness M < 1) :
    ∀ {k : ℕ},
      (∀ t < k,
        dpp2MsgY (η t) (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).1
            (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).2.1 (w₁ t) =
          dpp2MsgY (η t) (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).1
            (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).2.1 (w₂ t)) →
      (∀ t < k,
        let s₁ := trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t
        let s₂ := trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t
        dpp2MsgZ F₁ L ρ (η t) s₁.1 s₁.2.2 (dpp2MsgY (η t) s₁.1 s₁.2.1 (w₁ t)) (e₁ t) =
          dpp2MsgZ F₂ L ρ (η t) s₂.1 s₂.2.2 (dpp2MsgY (η t) s₂.1 s₂.2.1 (w₂ t)) (e₂ t)) →
      ‖nodeSlice (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 i₀ -
        nodeSlice (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i₀‖ ≤
        α * δ * (1 - (α * maxSmoothness M) ^ k) / (1 - α * maxSmoothness M)
  | 0, _, _ => by simp [trajState]
  | k + 1, hy, hz => by
    have ih := trajState_primal_norm_le_of_same_msgs hF₁ hadj L ρ α β η nextD nextQ w₁ e₁ w₂ e₂ x₀
      hα hαM (fun t ht ↦ hy t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hz t (Nat.lt_succ_of_lt ht))
    have hdiff := trajState_primal_diff_succ_of_same_msgs
      F₁ F₂ L ρ α β η nextD nextQ w₁ e₁ w₂ e₂ x₀
      (fun t ht ↦ hy t (Nat.lt_succ_of_le ht)) (hz k (Nat.lt_succ_self k))
    have hslice := congrArg (fun v ↦ nodeSlice v i₀) hdiff
    rw [nodeSlice_sub, neg_smul, nodeSlice_neg, nodeSlice_smul, nodeSlice_sub,
      nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).1 _) i₀,
      nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).2 _) i₀] at hslice
    rw [hslice, norm_neg, norm_smul, Real.norm_of_nonneg hα]
    have h1 : ‖gradient (F₁ i₀)
          (nodeSlice (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 i₀) -
        gradient (F₁ i₀) (nodeSlice (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i₀)‖ ≤
        maxSmoothness M *
          ‖nodeSlice (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 i₀ -
            nodeSlice (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i₀‖ :=
      (hF₁.lipschitz i₀ _ _).trans
        (mul_le_mul_of_nonneg_right (le_maxSmoothness M i₀) (norm_nonneg _))
    have h2 := hadj.2.2.2
      (nodeSlice (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i₀)
    have htri : ‖gradient (F₁ i₀)
          (nodeSlice (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 i₀) -
        gradient (F₂ i₀) (nodeSlice (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i₀)‖ ≤
        δ + maxSmoothness M *
          ‖nodeSlice (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 i₀ -
            nodeSlice (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i₀‖ := by
      have hadd := norm_add_le
        (gradient (F₁ i₀) (nodeSlice (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 i₀) -
          gradient (F₁ i₀) (nodeSlice (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i₀))
        (gradient (F₁ i₀) (nodeSlice (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i₀) -
          gradient (F₂ i₀) (nodeSlice (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i₀))
      rw [sub_add_sub_cancel] at hadd
      linarith
    have hden : 0 < 1 - α * maxSmoothness M := sub_pos.mpr hαM
    have hM := maxSmoothness_nonneg hF₁
    have hstep : α * (δ + maxSmoothness M *
        ‖nodeSlice (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 i₀ -
          nodeSlice (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i₀‖) ≤
        α * δ * (1 - (α * maxSmoothness M) ^ (k + 1)) / (1 - α * maxSmoothness M) := by
      have hmul : δ + maxSmoothness M *
            ‖nodeSlice (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 i₀ -
              nodeSlice (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i₀‖ ≤
          δ + maxSmoothness M *
            (α * δ * (1 - (α * maxSmoothness M) ^ k) / (1 - α * maxSmoothness M)) := by
        linarith [mul_le_mul_of_nonneg_left ih hM]
      refine (mul_le_mul_of_nonneg_left hmul hα).trans_eq ?_
      rw [eq_div_iff hden.ne']
      calc α * (δ + maxSmoothness M *
              (α * δ * (1 - (α * maxSmoothness M) ^ k) / (1 - α * maxSmoothness M))) *
            (1 - α * maxSmoothness M)
          = α * δ * (1 - α * maxSmoothness M) + α * maxSmoothness M *
              (α * δ * (1 - (α * maxSmoothness M) ^ k) /
                (1 - α * maxSmoothness M) * (1 - α * maxSmoothness M)) := by ring
        _ = α * δ * (1 - α * maxSmoothness M) +
              α * maxSmoothness M * (α * δ * (1 - (α * maxSmoothness M) ^ k)) := by
            rw [div_mul_cancel₀ _ hden.ne']
        _ = α * δ * (1 - (α * maxSmoothness M) ^ (k + 1)) := by ring
    exact (mul_le_mul_of_nonneg_left htri hα).trans hstep

private lemma sum_range_shift_eq_Icc (g : ℕ → ℝ) :
    ∀ K : ℕ, ∑ j ∈ Finset.range K, g (j + 1) = ∑ k ∈ Finset.Icc 1 K, g k
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ, sum_range_shift_eq_Icc g K,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]

private lemma iterTranscriptMeasure_isApproxIndistinguishable [NeZero N]
    {M : Fin N → ℝ} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF₁ : IsSmoothLocalObjectives M F₁) {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    {nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d)}
    (hD : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextD t p.1 p.2))
    (hQ : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextQ t p.1 p.2))
    {u_w u_e r : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, r i ∈ Set.Ioo (0 : ℝ) 1)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (hα : 0 < α) (hαM : α * maxSmoothness M < 1) :
    ∀ k : ℕ,
      InformationTheory.IsApproxIndistinguishable
        (∑ t ∈ Finset.range k,
          Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) * (α * δ) /
            ((r i₀) ^ (t + 1) * (1 - α * maxSmoothness M)))
        0
        (iterTranscriptMeasure F₁ L ρ α β η nextD nextQ r u_w u_e x₀ k)
        (iterTranscriptMeasure F₂ L ρ α β η nextD nextQ r u_w u_e x₀ k) := by
  intro k
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, iterTranscriptMeasure]
    exact InformationTheory.isApproxIndistinguishable_zero_zero_refl (Measure.dirac default)
  | succ k ih =>
    let V := EuclideanSpace ℝ (Fin N × Fin d)
    have hr_pos : ∀ i : Fin N, 0 < r i := fun i ↦ (hr i).1
    have hMbar : 0 ≤ maxSmoothness M := maxSmoothness_nonneg hF₁
    have hden : 0 < 1 - α * maxSmoothness M := sub_pos.mpr hαM
    have hmY₁ : Measurable (shiftY F₁ L ρ α β η nextD nextQ x₀ k) :=
      measurable_shiftY F₁ L ρ α β η hD hQ x₀ k
    have hmY₂ : Measurable (shiftY F₂ L ρ α β η nextD nextQ x₀ k) :=
      measurable_shiftY F₂ L ρ α β η hD hQ x₀ k
    have hmZ₁ : Measurable (shiftZ F₁ L ρ α β η nextD nextQ x₀ k) :=
      measurable_shiftZ F₁ L ρ α β η hD hQ x₀ k
    have hmZ₂ : Measurable (shiftZ F₂ L ρ α β η nextD nextQ x₀ k) :=
      measurable_shiftZ F₂ L ρ α β η hD hQ x₀ k
    set εw : ℝ := Real.sqrt (d : ℝ) * (α * δ / (1 - α * maxSmoothness M)) /
      ((r i₀) ^ (k + 1) * u_w i₀)
    set εe : ℝ := Real.sqrt (d : ℝ) * (δ / (1 - α * maxSmoothness M)) /
      ((r i₀) ^ (k + 1) * u_e i₀)
    have hεw_nn : 0 ≤ εw := by
      have hδ := hadj.1
      have hru : 0 < (r i₀) ^ (k + 1) * u_w i₀ := mul_pos (pow_pos (hr i₀).1 _) (hu_w i₀)
      positivity
    have hpow_le : (r i₀) ^ (k + 1) ≤ (r i₀) ^ k :=
      pow_le_pow_of_le_one (hr i₀).1.le (hr i₀).2.le (Nat.le_succ k)
    have hstepY : ∀ obs : Fin k → V × V,
        InformationTheory.IsApproxIndistinguishable εw 0
          ((stackedLaplaceMeasure 0 (noiseScale r u_w k)).map
            fun w ↦ shiftY F₁ L ρ α β η nextD nextQ x₀ k obs + w)
          ((stackedLaplaceMeasure 0 (noiseScale r u_w k)).map
            fun w ↦ shiftY F₂ L ρ α β η nextD nextQ x₀ k obs + w) := by
      intro obs
      rw [stackedLaplaceMeasure_zero_map_add_left, stackedLaplaceMeasure_zero_map_add_left]
      cases k with
      | zero =>
        have hEq : shiftY F₁ L ρ α β η nextD nextQ x₀ 0 obs =
            shiftY F₂ L ρ α β η nextD nextQ x₀ 0 obs := rfl
        rw [hEq]
        have _ : IsProbabilityMeasure
            (stackedLaplaceMeasure (d := d) (shiftY F₂ L ρ α β η nextD nextQ x₀ 0 obs)
              (noiseScale r u_w 0)) :=
          isProbabilityMeasure_stackedLaplaceMeasure _ (noiseScale_pos hr_pos hu_w 0)
        exact (InformationTheory.isApproxIndistinguishable_zero_zero_refl _).mono hεw_nn le_rfl
      | succ m =>
        set w₁ := reconW F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs
        set e₁ := reconE F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs
        set w₂ := reconW F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs
        set e₂ := reconE F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs
        have hmsg₁ : ∀ {t : ℕ} (ht : t < m + 1), _ := fun ht ↦
          recon_msgs_eq F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs ht
        have hmsg₂ : ∀ {t : ℕ} (ht : t < m + 1), _ := fun ht ↦
          recon_msgs_eq F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs ht
        have hy_same : ∀ t < m + 1,
            dpp2MsgY (η t) (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).1
                (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).2.1 (w₁ t) =
              dpp2MsgY (η t) (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).1
                (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).2.1 (w₂ t) := fun t ht ↦
          (hmsg₁ ht).1.trans (hmsg₂ ht).1.symm
        have hz_same : ∀ t < m + 1,
            let s₁ := trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t
            let s₂ := trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t
            dpp2MsgZ F₁ L ρ (η t) s₁.1 s₁.2.2 (dpp2MsgY (η t) s₁.1 s₁.2.1 (w₁ t)) (e₁ t) =
              dpp2MsgZ F₂ L ρ (η t) s₂.1 s₂.2.2 (dpp2MsgY (η t) s₂.1 s₂.2.1 (w₂ t)) (e₂ t) :=
          fun t ht ↦ (hmsg₁ ht).2.trans (hmsg₂ ht).2.symm
        have hs₁ : trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ (m + 1) =
            reconState F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs := by
          simpa [w₁, e₁] using trajState_recon_eq F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs le_rfl
        have hs₂ : trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ (m + 1) =
            reconState F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs := by
          simpa [w₂, e₂] using trajState_recon_eq F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs le_rfl
        have hdual := trajState_dual_eq_of_msgY_eq F₁ F₂ L ρ α β η nextD nextQ
          w₁ e₁ w₂ e₂ x₀ hy_same
        have hd_eq : (reconState F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs).2.1 =
            (reconState F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs).2.1 := by
          rw [← hs₁, ← hs₂]; exact congrArg Prod.fst hdual
        have hother : ∀ i : Fin N, i ≠ i₀ → ∀ t : Fin d,
            shiftY F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs (i, t) =
              shiftY F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs (i, t) := by
          intro i hi t
          have hslice := trajState_slice_eq_of_ne_of_same_msgs hadj L ρ α β η nextD nextQ
            w₁ e₁ w₂ e₂ x₀ hi hy_same hz_same
          rw [hs₁, hs₂] at hslice
          have hst : (reconState F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs).1 (i, t) =
              (reconState F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs).1 (i, t) :=
            congrArg (fun u ↦ u t) hslice
          simp only [shiftY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hst, hd_eq]
        have hi₀ : ‖WithLp.toLp 2 (fun t : Fin d ↦
              shiftY F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs (i₀, t)) -
            WithLp.toLp 2 (fun t : Fin d ↦
              shiftY F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs (i₀, t))‖ ≤
            α * δ / (1 - α * maxSmoothness M) := by
          have hsub : WithLp.toLp 2 (fun t : Fin d ↦
                shiftY F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs (i₀, t)) -
              WithLp.toLp 2 (fun t : Fin d ↦
                shiftY F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs (i₀, t)) =
              nodeSlice (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ (m + 1)).1 i₀ -
                nodeSlice (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ (m + 1)).1 i₀ := by
            ext t
            rw [hs₁, hs₂]
            simp only [PiLp.sub_apply, shiftY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              nodeSlice_apply, hd_eq]
            ring
          rw [hsub]
          have hnorm := trajState_primal_norm_le_of_same_msgs hF₁ hadj L ρ α β η nextD nextQ
            w₁ e₁ w₂ e₂ x₀ hα.le hαM hy_same hz_same
          have h1m : 1 - (α * maxSmoothness M) ^ (m + 1) ≤ 1 := by
            linarith [pow_nonneg (mul_nonneg hα.le hMbar) (m + 1)]
          have hδ := hadj.1
          have hnum : α * δ * (1 - (α * maxSmoothness M) ^ (m + 1)) ≤ α * δ := by
            nlinarith [mul_nonneg hα.le hδ.le]
          exact hnorm.trans (div_le_div_of_nonneg_right hnum hden.le)
        have hbase := isApproxIndistinguishable_stackedLaplaceMeasure_of_single_node
          (noiseScale_pos hr_pos hu_w (m + 1)) i₀ hother hi₀
        refine hbase.mono ?_ le_rfl
        rw [noiseScale_apply]
        have hden1 : 0 < (r i₀) ^ (m + 1 + 1) * u_w i₀ :=
          mul_pos (pow_pos (hr i₀).1 _) (hu_w i₀)
        have hden2 : (r i₀) ^ (m + 1 + 1) * u_w i₀ ≤ (r i₀) ^ (m + 1) * u_w i₀ :=
          mul_le_mul_of_nonneg_right hpow_le (hu_w i₀).le
        exact div_le_div_of_nonneg_left (by have hδ := hadj.1; positivity) hden1 hden2
    have hstepZ : ∀ p : (Fin k → V × V) × V,
        InformationTheory.IsApproxIndistinguishable εe 0
          ((stackedLaplaceMeasure 0 (noiseScale r u_e k)).map
            fun e ↦ shiftZ F₁ L ρ α β η nextD nextQ x₀ k p + e)
          ((stackedLaplaceMeasure 0 (noiseScale r u_e k)).map
            fun e ↦ shiftZ F₂ L ρ α β η nextD nextQ x₀ k p + e) := by
      rintro ⟨obs, y⟩
      rw [stackedLaplaceMeasure_zero_map_add_left, stackedLaplaceMeasure_zero_map_add_left]
      cases k with
      | zero =>
        have hother : ∀ i : Fin N, i ≠ i₀ → ∀ t : Fin d,
            shiftZ F₁ L ρ α β η nextD nextQ x₀ 0 (obs, y) (i, t) =
              shiftZ F₂ L ρ α β η nextD nextQ x₀ 0 (obs, y) (i, t) := by
          intro i hi t
          have hgrad_eq : nodeSlice (gradient (stackedObjective F₁) x₀) i =
              nodeSlice (gradient (stackedObjective F₂) x₀) i := by
            rw [nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).1 _) i,
              nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).2 _) i,
              hadj.2.1 i hi]
          have hgt : gradient (stackedObjective F₁) x₀ (i, t) =
              gradient (stackedObjective F₂) x₀ (i, t) :=
            congrArg (fun u ↦ u t) hgrad_eq
          simp only [shiftZ, reconState, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hgt]
        have hi₀ : ‖WithLp.toLp 2 (fun t : Fin d ↦
              shiftZ F₁ L ρ α β η nextD nextQ x₀ 0 (obs, y) (i₀, t)) -
            WithLp.toLp 2 (fun t : Fin d ↦
              shiftZ F₂ L ρ α β η nextD nextQ x₀ 0 (obs, y) (i₀, t))‖ ≤
            δ / (1 - α * maxSmoothness M) := by
          have hsub : WithLp.toLp 2 (fun t : Fin d ↦
                shiftZ F₁ L ρ α β η nextD nextQ x₀ 0 (obs, y) (i₀, t)) -
              WithLp.toLp 2 (fun t : Fin d ↦
                shiftZ F₂ L ρ α β η nextD nextQ x₀ 0 (obs, y) (i₀, t)) =
              gradient (F₁ i₀) (nodeSlice x₀ i₀) - gradient (F₂ i₀) (nodeSlice x₀ i₀) := by
            ext t
            have hg₁ : gradient (stackedObjective F₁) x₀ (i₀, t) =
                gradient (F₁ i₀) (nodeSlice x₀ i₀) t :=
              congrArg (fun u ↦ u t)
                (nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).1 _) i₀)
            have hg₂ : gradient (stackedObjective F₂) x₀ (i₀, t) =
                gradient (F₂ i₀) (nodeSlice x₀ i₀) t :=
              congrArg (fun u ↦ u t)
                (nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).2 _) i₀)
            simp only [PiLp.sub_apply, shiftZ, reconState, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, hg₁, hg₂]
            ring
          rw [hsub]
          have h1m : 1 - α * maxSmoothness M ≤ 1 := by linarith [mul_nonneg hα.le hMbar]
          exact (hadj.2.2.2 _).trans (le_div_self hadj.1.le hden h1m)
        have hbase := isApproxIndistinguishable_stackedLaplaceMeasure_of_single_node
          (noiseScale_pos hr_pos hu_e 0) i₀ hother hi₀
        refine hbase.mono ?_ le_rfl
        rw [noiseScale_apply]
        have hden1 : 0 < (r i₀) ^ (0 + 1) * u_e i₀ :=
          mul_pos (pow_pos (hr i₀).1 _) (hu_e i₀)
        have hden2 : (r i₀) ^ (0 + 1) * u_e i₀ ≤ (r i₀) ^ 0 * u_e i₀ :=
          mul_le_mul_of_nonneg_right hpow_le (hu_e i₀).le
        exact div_le_div_of_nonneg_left (by have hδ := hadj.1; positivity) hden1 hden2
      | succ m =>
        set w₁ := reconW F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs
        set e₁ := reconE F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs
        set w₂ := reconW F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs
        set e₂ := reconE F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs
        have hmsg₁ : ∀ {t : ℕ} (ht : t < m + 1), _ := fun ht ↦
          recon_msgs_eq F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs ht
        have hmsg₂ : ∀ {t : ℕ} (ht : t < m + 1), _ := fun ht ↦
          recon_msgs_eq F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs ht
        have hy_same : ∀ t < m + 1,
            dpp2MsgY (η t) (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).1
                (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).2.1 (w₁ t) =
              dpp2MsgY (η t) (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).1
                (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).2.1 (w₂ t) := fun t ht ↦
          (hmsg₁ ht).1.trans (hmsg₂ ht).1.symm
        have hz_same : ∀ t < m + 1,
            let s₁ := trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t
            let s₂ := trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t
            dpp2MsgZ F₁ L ρ (η t) s₁.1 s₁.2.2 (dpp2MsgY (η t) s₁.1 s₁.2.1 (w₁ t)) (e₁ t) =
              dpp2MsgZ F₂ L ρ (η t) s₂.1 s₂.2.2 (dpp2MsgY (η t) s₂.1 s₂.2.1 (w₂ t)) (e₂ t) :=
          fun t ht ↦ (hmsg₁ ht).2.trans (hmsg₂ ht).2.symm
        have hs₁ : trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ (m + 1) =
            reconState F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs := by
          simpa [w₁, e₁] using trajState_recon_eq F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs le_rfl
        have hs₂ : trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ (m + 1) =
            reconState F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs := by
          simpa [w₂, e₂] using trajState_recon_eq F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs le_rfl
        have hdual := trajState_dual_eq_of_msgY_eq F₁ F₂ L ρ α β η nextD nextQ
          w₁ e₁ w₂ e₂ x₀ hy_same
        have hq_eq : (reconState F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs).2.2 =
            (reconState F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs).2.2 := by
          rw [← hs₁, ← hs₂]; exact congrArg Prod.snd hdual
        have hother : ∀ i : Fin N, i ≠ i₀ → ∀ t : Fin d,
            shiftZ F₁ L ρ α β η nextD nextQ x₀ (m + 1) (obs, y) (i, t) =
              shiftZ F₂ L ρ α β η nextD nextQ x₀ (m + 1) (obs, y) (i, t) := by
          intro i hi t
          have hslice := trajState_slice_eq_of_ne_of_same_msgs hadj L ρ α β η nextD nextQ
            w₁ e₁ w₂ e₂ x₀ hi hy_same hz_same
          rw [hs₁, hs₂] at hslice
          have hgrad_eq :
              nodeSlice (gradient (stackedObjective F₁)
                (reconState F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs).1) i =
              nodeSlice (gradient (stackedObjective F₂)
                (reconState F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs).1) i := by
            rw [nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).1 _) i,
              nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).2 _) i,
              hadj.2.1 i hi, hslice]
          have hgt := congrArg (fun u ↦ u t) hgrad_eq
          rw [nodeSlice_apply, nodeSlice_apply] at hgt
          simp only [shiftZ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hgt, hq_eq]
        have hi₀ : ‖WithLp.toLp 2 (fun t : Fin d ↦
              shiftZ F₁ L ρ α β η nextD nextQ x₀ (m + 1) (obs, y) (i₀, t)) -
            WithLp.toLp 2 (fun t : Fin d ↦
              shiftZ F₂ L ρ α β η nextD nextQ x₀ (m + 1) (obs, y) (i₀, t))‖ ≤
            δ / (1 - α * maxSmoothness M) := by
          set x₁ := nodeSlice (trajState F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ (m + 1)).1 i₀
          set x₂ := nodeSlice (trajState F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ (m + 1)).1 i₀
          have hsub : WithLp.toLp 2 (fun t : Fin d ↦
                shiftZ F₁ L ρ α β η nextD nextQ x₀ (m + 1) (obs, y) (i₀, t)) -
              WithLp.toLp 2 (fun t : Fin d ↦
                shiftZ F₂ L ρ α β η nextD nextQ x₀ (m + 1) (obs, y) (i₀, t)) =
              gradient (F₁ i₀) x₁ - gradient (F₂ i₀) x₂ := by
            ext t
            have hg₁ : gradient (stackedObjective F₁)
                  (reconState F₁ L ρ α β η nextD nextQ x₀ (m + 1) obs).1 (i₀, t) =
                gradient (F₁ i₀) x₁ t := by
              rw [← hs₁]
              exact congrArg (fun u ↦ u t)
                (nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).1 _) i₀)
            have hg₂ : gradient (stackedObjective F₂)
                  (reconState F₂ L ρ α β η nextD nextQ x₀ (m + 1) obs).1 (i₀, t) =
                gradient (F₂ i₀) x₂ t := by
              rw [← hs₂]
              exact congrArg (fun u ↦ u t)
                (nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).2 _) i₀)
            simp only [PiLp.sub_apply, shiftZ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              hg₁, hg₂, hq_eq]
            ring
          rw [hsub]
          have h1 : ‖gradient (F₁ i₀) x₁ - gradient (F₁ i₀) x₂‖ ≤
              maxSmoothness M * ‖x₁ - x₂‖ :=
            (hF₁.lipschitz i₀ x₁ x₂).trans
              (mul_le_mul_of_nonneg_right (le_maxSmoothness M i₀) (norm_nonneg _))
          have h2 := hadj.2.2.2 x₂
          have htri : ‖gradient (F₁ i₀) x₁ - gradient (F₂ i₀) x₂‖ ≤
              δ + maxSmoothness M * ‖x₁ - x₂‖ := by
            have hadd := norm_add_le
              (gradient (F₁ i₀) x₁ - gradient (F₁ i₀) x₂)
              (gradient (F₁ i₀) x₂ - gradient (F₂ i₀) x₂)
            rw [sub_add_sub_cancel] at hadd
            linarith
          have hx := trajState_primal_norm_le_of_same_msgs hF₁ hadj L ρ α β η nextD nextQ
            w₁ e₁ w₂ e₂ x₀ hα.le hαM hy_same hz_same
          have hnum : δ + maxSmoothness M * ‖x₁ - x₂‖ ≤
              δ * (1 - (α * maxSmoothness M) ^ (m + 2)) / (1 - α * maxSmoothness M) := by
            have hmul : δ + maxSmoothness M * ‖x₁ - x₂‖ ≤
                δ + maxSmoothness M * (α * δ * (1 - (α * maxSmoothness M) ^ (m + 1)) /
                  (1 - α * maxSmoothness M)) := by
              linarith [mul_le_mul_of_nonneg_left hx hMbar]
            refine hmul.trans_eq ?_
            rw [eq_div_iff hden.ne']
            calc (δ + maxSmoothness M *
                    (α * δ * (1 - (α * maxSmoothness M) ^ (m + 1)) / (1 - α * maxSmoothness M))) *
                  (1 - α * maxSmoothness M)
                = δ * (1 - α * maxSmoothness M) + maxSmoothness M *
                    (α * δ * (1 - (α * maxSmoothness M) ^ (m + 1)) /
                      (1 - α * maxSmoothness M) * (1 - α * maxSmoothness M)) := by ring
              _ = δ * (1 - α * maxSmoothness M) +
                    maxSmoothness M * (α * δ * (1 - (α * maxSmoothness M) ^ (m + 1))) := by
                  rw [div_mul_cancel₀ _ hden.ne']
              _ = δ * (1 - (α * maxSmoothness M) ^ (m + 2)) := by ring
          have h1m : 1 - (α * maxSmoothness M) ^ (m + 2) ≤ 1 := by
            linarith [pow_nonneg (mul_nonneg hα.le hMbar) (m + 2)]
          have hδ := hadj.1
          exact (htri.trans hnum).trans
            (div_le_div_of_nonneg_right (by nlinarith [hδ.le]) hden.le)
        have hbase := isApproxIndistinguishable_stackedLaplaceMeasure_of_single_node
          (noiseScale_pos hr_pos hu_e (m + 1)) i₀ hother hi₀
        refine hbase.mono ?_ le_rfl
        rw [noiseScale_apply]
        have hden1 : 0 < (r i₀) ^ (m + 1 + 1) * u_e i₀ :=
          mul_pos (pow_pos (hr i₀).1 _) (hu_e i₀)
        have hden2 : (r i₀) ^ (m + 1 + 1) * u_e i₀ ≤ (r i₀) ^ (m + 1) * u_e i₀ :=
          mul_le_mul_of_nonneg_right hpow_le (hu_e i₀).le
        exact div_le_div_of_nonneg_left (by have hδ := hadj.1; positivity) hden1 hden2
    have hμ₁ := isApproxIndistinguishable_shiftExtendMeasure hmY₁ hmY₂ ih hstepY
    have hμ₂ := isApproxIndistinguishable_shiftExtendMeasure hmZ₁ hmZ₂ hμ₁ hstepZ
    have hmap := hμ₂.map (measurable_snoc_pair (α := V) k)
    have hsum_step : (∑ t ∈ Finset.range k,
          Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) * (α * δ) /
            ((r i₀) ^ (t + 1) * (1 - α * maxSmoothness M))) +
        εw + εe =
        ∑ t ∈ Finset.range (k + 1),
          Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) * (α * δ) /
            ((r i₀) ^ (t + 1) * (1 - α * maxSmoothness M)) := by
      rw [Finset.sum_range_succ, add_assoc]
      congr 1
      have hpow_ne : (r i₀) ^ (k + 1) ≠ 0 := pow_ne_zero _ (hr i₀).1.ne'
      simp only [εw, εe]
      field_simp [hα.ne', (hu_e i₀).ne', (hu_w i₀).ne', hpow_ne, hden.ne']
      ring
    rw [iterTranscriptMeasure, iterTranscriptMeasure]
    exact hmap.mono hsum_step.le le_rfl

end AdaptivePrefixReconstruction

/-! ### 2. Theorem 3: Finite-Horizon Differential Privacy and Bayesian Posterior Bounds -/

section Theorem3

variable {N d : ℕ}

/-- **Theorem 3 (`single-column_SupplementaryMaterial.tex:544-548`, generalized $\mathrm{DPP}^2$)**:
under local $M$-smoothness of $F_1$, node-$i_0$ $\delta$-adjacency between $F_1$ and $F_2$,
positive Laplace scales and decay rates $r_i \in (0, 1)$, stepsize $\alpha > 0$ with
$\alpha \bar{M} < 1$, and privacy-budget condition
$\sum_{k=1}^K \sqrt{d}((\alpha u_{e,i_0})^{-1} + u_{w,i_0}^{-1}) \alpha \delta /
(r_{i_0}^k (1 - \alpha \bar{M})) \le \varepsilon$, the $K$-round transcript laws of
`dpp2GenState` are pure $(\varepsilon, 0)$-indistinguishable. -/
theorem dpp2GenTranscript_isApproxIndistinguishable [NeZero N]
    {M : Fin N → ℝ} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF₁ : IsSmoothLocalObjectives M F₁) {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {u_w u_e r : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, r i ∈ Set.Ioo (0 : ℝ) 1) {K : ℕ} {ε : ℝ}
    (hα : 0 < α) (hαM : α * maxSmoothness M < 1)
    (hbud : ∑ k ∈ Finset.Icc 1 K,
      Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) * (α * δ) /
        ((r i₀) ^ k * (1 - α * maxSmoothness M)) ≤ ε) :
    InformationTheory.IsApproxIndistinguishable ε 0
      (dpp2GenTranscriptMeasure F₁ L ρ τ α β η r u_w u_e x₀ K)
      (dpp2GenTranscriptMeasure F₂ L ρ τ α β η r u_w u_e x₀ K) := by
  have hD : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ dpp2GenNextD ρ τ (η t) p.1 p.2) := fun t ↦ by
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
        EuclideanSpace ℝ (Fin N × Fin d) ↦ dpp2GenNextD ρ τ (η t) p.1 p.2) := by
      simp only [dpp2GenNextD_def]; fun_prop
    exact hc.measurable
  have hQ : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ dpp2GenNextQ L ρ τ (η t) p.1 p.2) := fun t ↦ by
    have hL : Continuous L.toEuclideanLin := L.toEuclideanLin.continuous_of_finiteDimensional
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
        EuclideanSpace ℝ (Fin N × Fin d) ↦ dpp2GenNextQ L ρ τ (η t) p.1 p.2) := by
      simp only [dpp2GenNextQ_def]; fun_prop
    exact hc.measurable
  rw [dpp2GenTranscriptMeasure_def, dpp2GenTranscriptMeasure_def,
    ← trajTranscript_eq_dpp2GenTranscript F₁ L ρ τ α β η x₀ K,
    ← trajTranscript_eq_dpp2GenTranscript F₂ L ρ τ α β η x₀ K,
    trajTranscriptMeasure_eq_iter F₁ L ρ α β η hD hQ r u_w u_e x₀ K,
    trajTranscriptMeasure_eq_iter F₂ L ρ α β η hD hQ r u_w u_e x₀ K]
  have hind := iterTranscriptMeasure_isApproxIndistinguishable hF₁ hadj L ρ α β η hD hQ
    hu_w hu_e hr x₀ hα hαM K
  rw [sum_range_shift_eq_Icc (fun k ↦
    Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) * (α * δ) /
      ((r i₀) ^ k * (1 - α * maxSmoothness M))) K] at hind
  exact hind.mono hbud le_rfl

/-- **Theorem 3 (`single-column_SupplementaryMaterial.tex:544-548`, standard $\mathrm{DPP}^2$)**:
for every $\rho \in \mathbb{R}$ (including $\rho = 0$), under the same hypotheses as
`dpp2GenTranscript_isApproxIndistinguishable`, the $K$-round transcript laws of `dpp2State` are
pure $(\varepsilon, 0)$-indistinguishable. -/
theorem dpp2Transcript_isApproxIndistinguishable [NeZero N]
    {M : Fin N → ℝ} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF₁ : IsSmoothLocalObjectives M F₁) {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {u_w u_e r : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, r i ∈ Set.Ioo (0 : ℝ) 1) {K : ℕ} {ε : ℝ}
    (hα : 0 < α) (hαM : α * maxSmoothness M < 1)
    (hbud : ∑ k ∈ Finset.Icc 1 K,
      Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) * (α * δ) /
        ((r i₀) ^ k * (1 - α * maxSmoothness M)) ≤ ε) :
    InformationTheory.IsApproxIndistinguishable ε 0
      (dpp2TranscriptMeasure F₁ L ρ α β η r u_w u_e x₀ K)
      (dpp2TranscriptMeasure F₂ L ρ α β η r u_w u_e x₀ K) := by
  have hD : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ dpp2NextD (η t) p.1 p.2) := fun t ↦ by
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
        EuclideanSpace ℝ (Fin N × Fin d) ↦ dpp2NextD (η t) p.1 p.2) := by
      simp only [dpp2NextD_def]; fun_prop
    exact hc.measurable
  have hQ : ∀ t, Measurable (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ dpp2NextQ L ρ (η t) p.1 p.2) := fun t ↦ by
    have hL : Continuous L.toEuclideanLin := L.toEuclideanLin.continuous_of_finiteDimensional
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
        EuclideanSpace ℝ (Fin N × Fin d) ↦ dpp2NextQ L ρ (η t) p.1 p.2) := by
      simp only [dpp2NextQ_def]; fun_prop
    exact hc.measurable
  rw [dpp2TranscriptMeasure_def, dpp2TranscriptMeasure_def,
    ← trajTranscript_eq_dpp2Transcript F₁ L ρ α β η x₀ K,
    ← trajTranscript_eq_dpp2Transcript F₂ L ρ α β η x₀ K,
    trajTranscriptMeasure_eq_iter F₁ L ρ α β η hD hQ r u_w u_e x₀ K,
    trajTranscriptMeasure_eq_iter F₂ L ρ α β η hD hQ r u_w u_e x₀ K]
  have hind := iterTranscriptMeasure_isApproxIndistinguishable hF₁ hadj L ρ α β η hD hQ
    hu_w hu_e hr x₀ hα hαM K
  rw [sum_range_shift_eq_Icc (fun k ↦
    Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) * (α * δ) /
      ((r i₀) ^ k * (1 - α * maxSmoothness M))) K] at hind
  exact hind.mono hbud le_rfl

/-- **Theorem 3 in Bayesian posterior form (Definition 2 at
`single-column_SupplementaryMaterial.tex:250-256`, generalized $\mathrm{DPP}^2$)**: for every
measurable transcript event $E$ of nonzero marginal probability under the uniform binary prior
`jointPriorObs`, $\mathbb{P}(F_1 \mid E) \le e^\varepsilon \mathbb{P}(F_2 \mid E)$. -/
theorem dpp2GenTranscript_posterior_prob_le [NeZero N]
    {M : Fin N → ℝ} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF₁ : IsSmoothLocalObjectives M F₁) {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {u_w u_e r : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, r i ∈ Set.Ioo (0 : ℝ) 1) {K : ℕ} {ε : ℝ}
    (hα : 0 < α) (hαM : α * maxSmoothness M < 1)
    (hbud : ∑ k ∈ Finset.Icc 1 K,
      Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) * (α * δ) /
        ((r i₀) ^ k * (1 - α * maxSmoothness M)) ≤ ε)
    {E : Set (Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d))}
    (hE : MeasurableSet E)
    (hpos : (jointPriorObs
      (dpp2GenTranscriptMeasure F₁ L ρ τ α β η r u_w u_e x₀ K)
      (dpp2GenTranscriptMeasure F₂ L ρ τ α β η r u_w u_e x₀ K)).real (Set.univ ×ˢ E) ≠ 0) :
    posteriorProb
        (dpp2GenTranscriptMeasure F₁ L ρ τ α β η r u_w u_e x₀ K)
        (dpp2GenTranscriptMeasure F₂ L ρ τ α β η r u_w u_e x₀ K) true E ≤
      Real.exp ε * posteriorProb
        (dpp2GenTranscriptMeasure F₁ L ρ τ α β η r u_w u_e x₀ K)
        (dpp2GenTranscriptMeasure F₂ L ρ τ α β η r u_w u_e x₀ K) false E :=
  posterior_prob_le_of_isApproxIndistinguishable
    (dpp2GenTranscript_isApproxIndistinguishable hF₁ hadj L ρ τ α β η x₀ hu_w hu_e hr hα hαM
      hbud)
    hE hpos

/-- **Theorem 3 in Bayesian posterior form (Definition 2 at
`single-column_SupplementaryMaterial.tex:250-256`, standard $\mathrm{DPP}^2$)**: for every
measurable transcript event $E$ of nonzero marginal probability under the uniform binary prior
`jointPriorObs`, $\mathbb{P}(F_1 \mid E) \le e^\varepsilon \mathbb{P}(F_2 \mid E)$. -/
theorem dpp2Transcript_posterior_prob_le [NeZero N]
    {M : Fin N → ℝ} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF₁ : IsSmoothLocalObjectives M F₁) {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {u_w u_e r : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, r i ∈ Set.Ioo (0 : ℝ) 1) {K : ℕ} {ε : ℝ}
    (hα : 0 < α) (hαM : α * maxSmoothness M < 1)
    (hbud : ∑ k ∈ Finset.Icc 1 K,
      Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) * (α * δ) /
        ((r i₀) ^ k * (1 - α * maxSmoothness M)) ≤ ε)
    {E : Set (Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d))}
    (hE : MeasurableSet E)
    (hpos : (jointPriorObs
      (dpp2TranscriptMeasure F₁ L ρ α β η r u_w u_e x₀ K)
      (dpp2TranscriptMeasure F₂ L ρ α β η r u_w u_e x₀ K)).real (Set.univ ×ˢ E) ≠ 0) :
    posteriorProb
        (dpp2TranscriptMeasure F₁ L ρ α β η r u_w u_e x₀ K)
        (dpp2TranscriptMeasure F₂ L ρ α β η r u_w u_e x₀ K) true E ≤
      Real.exp ε * posteriorProb
        (dpp2TranscriptMeasure F₁ L ρ α β η r u_w u_e x₀ K)
        (dpp2TranscriptMeasure F₂ L ρ α β η r u_w u_e x₀ K) false E :=
  posterior_prob_le_of_isApproxIndistinguishable
    (dpp2Transcript_isApproxIndistinguishable hF₁ hadj L ρ α β η x₀ hu_w hu_e hr hα hαM hbud)
    hE hpos

end Theorem3

end Papers.arxiv_2511_02283

end
