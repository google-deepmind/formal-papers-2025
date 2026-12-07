module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12038.GeneralCoin
public import Papers.arxiv_2510_12038.InhomPoissonLimit

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Site-Dependent Global Phases: Feynman Formula and Scaling Limit

This file formalizes Section 5.2.1 of `arXiv:2510.12038v2` for the discrete-time quantum walk with
site-dependent global phase coin `exp(i V(x)) exp(i θ σ₁)` on `ℓ²(ℤ × ℤˣ, ℂ)`, proving the Feynman
path series `sitePhaseQuantumWalk_eq_tsum_fin`, the probabilistic Feynman representation
`feynman_formula_sitePhaseCoin`, and the hyperbolic scaling limit `tendsto_sitePhase_scaling_limit`
for every continuous potential `V : ℝ → ℝ`.

## Main declarations

* `Papers.«arxiv-2510.12038».sitePhaseCoin`, `Papers.«arxiv-2510.12038».sitePhaseQuantumWalk`:
  unitary coin `exp(i V(x)) exp(i θ σ₁)` and its `n`-step discrete-time quantum walk.
* `Papers.«arxiv-2510.12038».sitePhaseQuantumWalk_eq_tsum_fin`,
  `Papers.«arxiv-2510.12038».feynman_formula_sitePhaseCoin`: `n`-step Feynman-path series and
  probabilistic Feynman formula accumulating `exp(i ∑_{j=1}^n V(X_j))`.
* `Papers.«arxiv-2510.12038».sitePhaseScalingSol`,
  `Papers.«arxiv-2510.12038».tendsto_sitePhase_scaling_limit`: continuous-time Feynman expectation
  with potential integral `∫_0^t V(y - z T_s) ds` and pointwise convergence as `ε → 0⁺` for every
  continuous `V : ℝ → ℝ`.

## Source correspondence

Formalizes Section 5.2.1 (`\subsubsection{Rotation coin with site-dependent global phase}`) of
`arXiv:2510.12038v2`:
* Section 5.2.1, Theorem (`\label{eqns: Feynman_formula_global_phase}`,
  `\label{eqns: global_phase_coin_expansion}`, `Section5.tex` lines 129–151): `sitePhaseCoin`,
  `sitePhaseQuantumWalk`, `sitePhaseQuantumWalk_eq_tsum_fin`, `feynman_formula_sitePhaseCoin`.
* Section 5.2.1, Corollary (`\label{eqns: site_dependent_global_phase_scaling_limit}`,
  `Section5.tex` lines 152–162): `sitePhaseScalingSol`, `tendsto_sitePhase_scaling_limit`.

## Formalization notes

In `Section5.tex` lines 154–155, `\psi_0^\epsilon \in \ell^2(\Z \times \{\pm 1\})` requires the
explicit `ℓ²` lattice-sampling hypothesis `∀ ε, 0 < ε → Memℓp (rescaledInitFun f ε) 2` beyond
`f(\cdot, \pm 1) \in C_0(\R)`, matching `tendsto_quantum_scaling_limit`.
-/

public section

open scoped NNReal ENNReal Nat Topology ZeroAtInfty
open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability

namespace Papers.arxiv_2510_12038

/-! ### Section 5.2.1: Rotation coin with site-dependent global phase -/

/-- Site-dependent global-phase rotation coin `exp(i V(x)) exp(i θ σ₁)` bundled in
`Matrix.unitaryGroup ℤˣ ℂ`. -/
noncomputable def sitePhaseCoin (V : ℤ → ℝ) (θ : ℝ) (x : ℤ) : Matrix.unitaryGroup ℤˣ ℂ :=
  generalCoinUnitary (V x) (norm_one : ‖(1 : ℂ)‖ = 1) (norm_one : ‖(1 : ℂ)‖ = 1) θ

theorem sitePhaseCoin_def (V : ℤ → ℝ) (θ : ℝ) (x : ℤ) :
    sitePhaseCoin V θ x =
      generalCoinUnitary (V x) (norm_one : ‖(1 : ℂ)‖ = 1) (norm_one : ‖(1 : ℂ)‖ = 1) θ := by rfl

@[simp]
theorem sitePhaseCoin_coe (V : ℤ → ℝ) (θ : ℝ) (x : ℤ) :
    ((sitePhaseCoin V θ x : Matrix.unitaryGroup ℤˣ ℂ) : Matrix ℤˣ ℤˣ ℂ) =
      Complex.exp (Complex.I * (V x : ℂ)) • rotationCoin θ := by
  ext z w; simp [sitePhaseCoin_def]

@[simp]
theorem sitePhaseCoin_apply (V : ℤ → ℝ) (θ : ℝ) (x : ℤ) (z w : ℤˣ) :
    (sitePhaseCoin V θ x).1 z w = Complex.exp (Complex.I * (V x : ℂ)) * rotationCoin θ z w := by
  simp

/-- The `n`-step discrete-time quantum walk with site-dependent global-phase coin
`sitePhaseCoin V θ`. -/
noncomputable def sitePhaseQuantumWalk (V : ℤ → ℝ) (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    StateSpace :=
  quantumWalk (sitePhaseCoin V θ) ψ₀ n

theorem sitePhaseQuantumWalk_def (V : ℤ → ℝ) (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    sitePhaseQuantumWalk V θ ψ₀ n = quantumWalk (sitePhaseCoin V θ) ψ₀ n := by rfl

@[simp]
theorem sitePhaseQuantumWalk_zero (V : ℤ → ℝ) (θ : ℝ) (ψ₀ : StateSpace) :
    sitePhaseQuantumWalk V θ ψ₀ 0 = ψ₀ :=
  quantumWalk_zero (sitePhaseCoin V θ) ψ₀

@[simp]
theorem sitePhaseQuantumWalk_succ (V : ℤ → ℝ) (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    sitePhaseQuantumWalk V θ ψ₀ (n + 1) =
      walkOp (sitePhaseCoin V θ) (sitePhaseQuantumWalk V θ ψ₀ n) :=
  quantumWalk_succ (sitePhaseCoin V θ) ψ₀ n

@[simp]
theorem norm_sitePhaseQuantumWalk (V : ℤ → ℝ) (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    ‖sitePhaseQuantumWalk V θ ψ₀ n‖ = ‖ψ₀‖ :=
  norm_quantumWalk (sitePhaseCoin V θ) ψ₀ n

private lemma walkOp_sitePhaseCoin_apply (V : ℤ → ℝ) (θ : ℝ) (ψ : StateSpace) (x : ℤ) (z : ℤˣ) :
    walkOp (sitePhaseCoin V θ) ψ (x, z) =
      Complex.exp (Complex.I * (V (x - (z : ℤ)) : ℂ)) * rotWalkOp θ ψ (x, z) := by
  rw [walkOp_apply, rotWalkOp_def, homWalkOp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [mul_assoc]

private lemma summable_norm_sitePhaseTerm (V : ℤ → ℝ) (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ)
    (x : ℤ) (z : ℤˣ) :
    Summable fun k : Fin n → ℕ ↦
      ‖((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
        Complex.exp (Complex.I *
          ∑ j ∈ Finset.range n, (V (pathX x z (extendFinTuple k) (j + 1)) : ℂ)) *
        ψ₀ (pathXFin x z k, pathZFin z k)‖ := by
  refine (summable_norm_feynmanTerm θ ψ₀ n x z).congr fun k ↦ ?_
  have hexp : ‖Complex.exp (Complex.I *
      ∑ j ∈ Finset.range n, (V (pathX x z (extendFinTuple k) (j + 1)) : ℂ))‖ = 1 := by
    rw [show (∑ j ∈ Finset.range n, (V (pathX x z (extendFinTuple k) (j + 1)) : ℂ)) =
      ((∑ j ∈ Finset.range n, V (pathX x z (extendFinTuple k) (j + 1)) : ℝ) : ℂ) by push_cast; rfl,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hprod_le :
      ‖((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
          Complex.exp (Complex.I *
            ∑ j ∈ Finset.range n, (V (pathX x z (extendFinTuple k) (j + 1)) : ℂ)) *
          ψ₀ (pathXFin x z k, pathZFin z k)‖ =
        ‖((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
          ψ₀ (pathXFin x z k, pathZFin z k)‖ := by
    rw [norm_mul _ (ψ₀ _), norm_mul _ (Complex.exp _), hexp, mul_one, ← norm_mul]
  exact hprod_le.symm

/-- `n`-step Feynman-path series expansion for `sitePhaseQuantumWalk`. -/
theorem sitePhaseQuantumWalk_eq_tsum_fin (V : ℤ → ℝ) (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ)
    (x : ℤ) (z : ℤˣ) :
    sitePhaseQuantumWalk V θ ψ₀ n (x, z) =
      ∑' k : Fin n → ℕ,
        ((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
          Complex.exp (Complex.I *
            ∑ j ∈ Finset.range n, (V (pathX x z (extendFinTuple k) (j + 1)) : ℂ)) *
          ψ₀ (pathXFin x z k, pathZFin z k) := by
  induction n generalizing x z with
  | zero =>
    rw [sitePhaseQuantumWalk_zero, tsum_fintype]; simp
  | succ n ih =>
    rw [sitePhaseQuantumWalk_succ, walkOp_sitePhaseCoin_apply, rotWalkOp_apply_eq_tsum]
    simp_rw [ih]
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv fun _ ↦ ℕ
    have hsum' : Summable fun p : ℕ × (Fin n → ℕ) ↦
        ((Complex.I * θ : ℂ) ^ (∑ j : Fin (n + 1), e p j) /
          (∏ j : Fin (n + 1), ((e p j)! : ℂ))) *
          Complex.exp (Complex.I *
            ∑ j ∈ Finset.range (n + 1), (V (pathX x z (extendFinTuple (e p)) (j + 1)) : ℂ)) *
          ψ₀ (pathXFin x z (e p), pathZFin z (e p)) :=
      e.summable_iff.mpr (summable_norm_sitePhaseTerm V θ ψ₀ (n + 1) x z).of_norm
    have hstep (k₀ : ℕ) (k : Fin n → ℕ) :
        Complex.exp (Complex.I * (V (x - (z : ℤ)) : ℂ)) *
          (((Complex.I * θ : ℂ) ^ k₀ / (k₀ ! : ℂ)) *
            (((Complex.I * θ : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) *
              Complex.exp (Complex.I * ∑ j ∈ Finset.range n,
                (V (pathX (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z) (extendFinTuple k) (j + 1)) : ℂ)) *
              ψ₀ (pathXFin (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z) k,
                pathZFin ((-1 : ℤˣ) ^ k₀ * z) k))) =
        ((Complex.I * θ : ℂ) ^ (∑ j : Fin (n + 1), e (k₀, k) j) /
          (∏ j : Fin (n + 1), ((e (k₀, k) j)! : ℂ))) *
          Complex.exp (Complex.I * ∑ j ∈ Finset.range (n + 1),
            (V (pathX x z (extendFinTuple (e (k₀, k))) (j + 1)) : ℂ)) *
          ψ₀ (pathXFin x z (e (k₀, k)), pathZFin z (e (k₀, k))) := by
      have he : e (k₀, k) = Fin.cons k₀ k := rfl
      rw [he, pathXFin_cons, pathZFin_cons, Fin.sum_univ_succ, Fin.prod_univ_succ,
        Finset.sum_range_succ']
      simp only [Fin.cons_zero, Fin.cons_succ (α := fun _ ↦ ℕ), pow_add, zero_add]
      have hV0 : V (pathX x z (extendFinTuple (Fin.cons k₀ k)) 1) = V (x - (z : ℤ)) := by
        rw [pathX_succ, pathX_zero, pathZ_zero]
      have hexp_sum :
          ∑ j ∈ Finset.range n,
            (V (pathX x z (extendFinTuple (Fin.cons k₀ k)) (j + 1 + 1)) : ℂ) =
          ∑ j ∈ Finset.range n,
            (V (pathX (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z) (extendFinTuple k) (j + 1)) : ℂ) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [pathX_extendFinTuple_cons x z k₀ k (j + 1)]
      rw [hV0, hexp_sum, mul_add Complex.I, Complex.exp_add]
      ring
    rw [← tsum_mul_left, ← e.tsum_eq, hsum'.tsum_prod' fun k₀ ↦
      ((((summable_norm_sitePhaseTerm V θ ψ₀ n (x - (z : ℤ))
        ((-1 : ℤˣ) ^ k₀ * z)).of_norm).mul_left
          ((Complex.I * θ : ℂ) ^ k₀ / (k₀ ! : ℂ))).mul_left
          (Complex.exp (Complex.I * (V (x - (z : ℤ)) : ℂ)))).congr (hstep k₀)]
    refine tsum_congr fun k₀ ↦ ?_
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr (hstep k₀)

/-- Feynman formula for the discrete-time quantum walk with site-dependent global phase
`exp(i V(x)) exp(i θ σ₁)`. -/
theorem feynman_formula_sitePhaseCoin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (V : ℤ → ℝ) (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    sitePhaseQuantumWalk V (θ : ℝ) ψ₀ n (x, z) =
      Complex.exp ((n : ℂ) * (θ : ℝ)) *
        ∫ ω, Complex.I ^ (maState N n ω).val *
          Complex.exp (Complex.I * ∑ j ∈ Finset.Icc 1 n, (V (maPos N x z j ω) : ℂ)) *
          ψ₀ (maPos N x z n ω, maDir N z n ω) ∂P := by
  let G : (Fin n → ℕ) → ℂ := fun k ↦
    Complex.I ^ (∑ j : Fin n, k j) *
      Complex.exp (Complex.I *
        ∑ j ∈ Finset.range n, (V (pathX x z (extendFinTuple k) (j + 1)) : ℂ)) *
      ψ₀ (pathXFin x z k, pathZFin z k)
  have hIcc_eq (ω : Ω) :
      ∑ j ∈ Finset.Icc 1 n, (V (maPos N x z j ω) : ℂ) =
        ∑ j ∈ Finset.range n, (V (maPos N x z (j + 1) ω) : ℂ) := by
    have hbij : Finset.Icc 1 n = (Finset.range n).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, hn⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨j, hj, hm⟩ ↦ by omega⟩
    rw [hbij, Finset.sum_map]; rfl
  have hcomp :
      (fun ω ↦ Complex.I ^ (maState N n ω).val *
        Complex.exp (Complex.I * ∑ j ∈ Finset.Icc 1 n, (V (maPos N x z j ω) : ℂ)) *
        ψ₀ (maPos N x z n ω, maDir N z n ω)) =
      G ∘ (fun ω (j : Fin n) ↦ N j.1 ω) := by
    ext ω
    dsimp only [Function.comp_apply, G]
    have hsum : ∑ j ∈ Finset.range n, N j ω = ∑ j : Fin n, N j.1 ω :=
      (Fin.sum_univ_eq_sum_range (fun j ↦ N j ω) n).symm
    have hI : Complex.I ^ (maState N n ω).val = Complex.I ^ (∑ j : Fin n, N j.1 ω) := by
      rw [maState_def, hsum, complex_I_pow_zmod4]
    have hdir : maDir N z n ω = pathZFin z (fun j : Fin n ↦ N j.1 ω) := by
      rw [maDir_eq_neg_one_pow_sum, hsum, pathZFin_def]
    have hpos : maPos N x z n ω = pathXFin x z (fun j : Fin n ↦ N j.1 ω) := by
      rw [maPos_eq_pathX_extendFinTuple N x z le_rfl ω, pathX_extendFinTuple_eq_pathXFin]
    have hpot : ∑ j ∈ Finset.Icc 1 n, (V (maPos N x z j ω) : ℂ) =
        ∑ j ∈ Finset.range n,
          (V (pathX x z (extendFinTuple (fun i : Fin n ↦ N i.1 ω)) (j + 1)) : ℂ) := by
      rw [hIcc_eq]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [maPos_eq_pathX_extendFinTuple N x z (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) ω]
    rw [hI, hpot, hpos, hdir]
  have hlaw : HasLaw (fun ω (j : Fin n) ↦ N j.1 ω)
      (Measure.pi fun _ : Fin n ↦ poissonMeasure θ) P :=
    (hInd.precomp Fin.val_injective).hasLaw_pi fun j ↦ hLaw j.1
  have hint_G : Integrable G (Measure.pi fun _ : Fin n ↦ poissonMeasure θ) := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ‖ψ₀‖ ?_
    filter_upwards with k
    have hexp : ‖Complex.exp (Complex.I *
        ∑ j ∈ Finset.range n, (V (pathX x z (extendFinTuple k) (j + 1)) : ℂ))‖ = 1 := by
      rw [show (∑ j ∈ Finset.range n, (V (pathX x z (extendFinTuple k) (j + 1)) : ℂ)) =
        ((∑ j ∈ Finset.range n, V (pathX x z (extendFinTuple k) (j + 1)) : ℝ) : ℂ) by
          push_cast; rfl,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    simp only [G, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, hexp]
    exact norm_apply_le_norm_state ψ₀ _
  rw [hcomp, hlaw.integral_comp hint_G.aestronglyMeasurable, integral_countable hint_G,
    ← tsum_mul_left, sitePhaseQuantumWalk_eq_tsum_fin]
  refine tsum_congr fun k ↦ ?_
  have hmeas :
      (Measure.pi fun _ : Fin n ↦ poissonMeasure θ).real {k} =
        ∏ j : Fin n, (Real.exp (-(θ : ℝ)) * (θ : ℝ) ^ (k j) / ((k j)! : ℝ)) := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← measureReal_def, poissonMeasure_real_singleton]
  rw [Complex.real_smul, hmeas]
  dsimp only [G]
  have hprod_exp :
      ((∏ j : Fin n, (Real.exp (-(θ : ℝ)) * (θ : ℝ) ^ (k j) / ((k j)! : ℝ)) : ℝ) : ℂ) =
        Complex.exp (-((n : ℂ) * (θ : ℝ))) *
          (((θ : ℝ) : ℂ) ^ (∑ j : Fin n, k j) / (∏ j : Fin n, ((k j)! : ℂ))) := by
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Complex.exp_nat_mul, Finset.prod_pow_eq_pow_sum]
    ring_nf
  rw [hprod_exp, mul_pow]
  have hcancel : Complex.exp ((n : ℂ) * (θ : ℝ)) * Complex.exp (-((n : ℂ) * (θ : ℝ))) = 1 := by
    rw [← Complex.exp_add]; simp
  calc ((Complex.I ^ (∑ j : Fin n, k j) * ((θ : ℝ) : ℂ) ^ (∑ j : Fin n, k j)) /
        (∏ j : Fin n, ((k j)! : ℂ))) *
      Complex.exp (Complex.I *
        ∑ j ∈ Finset.range n, (V (pathX x z (extendFinTuple k) (j + 1)) : ℂ)) *
      ψ₀ (pathXFin x z k, pathZFin z k)
      = (Complex.exp ((n : ℂ) * (θ : ℝ)) * Complex.exp (-((n : ℂ) * (θ : ℝ)))) *
          (((Complex.I ^ (∑ j : Fin n, k j) * ((θ : ℝ) : ℂ) ^ (∑ j : Fin n, k j)) /
            (∏ j : Fin n, ((k j)! : ℂ))) *
          Complex.exp (Complex.I *
            ∑ j ∈ Finset.range n, (V (pathX x z (extendFinTuple k) (j + 1)) : ℂ)) *
          ψ₀ (pathXFin x z k, pathZFin z k)) := by rw [hcancel, one_mul]
    _ = _ := by ring

/-! ### Corollary 5.7: Hyperbolic scaling limit with continuous site potential -/

/-- Continuous-time Feynman expectation for a continuous potential `V : ℝ → ℝ`, rate `lam`, and
initial profile `f : ℤˣ → C₀(ℝ, ℂ)`. -/
noncomputable def sitePhaseScalingSol {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (V : ℝ → ℝ) (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ))
    (t : ℝ≥0) (y : ℝ) (z : ℤˣ) : ℂ :=
  Complex.exp ((t : ℂ) * (lam : ℂ)) *
    ∫ ω, Complex.I ^ (N t ω) *
      Complex.exp (Complex.I *
        ∫ s in (0 : ℝ)..(t : ℝ),
          (V (y - ((z : ℤ) : ℝ) * telegraphProcess N s.toNNReal ω) : ℂ)) *
      f (maDirContinuous N z t ω) (telegraphPos N y z t ω) ∂P

theorem sitePhaseScalingSol_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (V : ℝ → ℝ) (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ))
    (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    sitePhaseScalingSol P N V lam f t y z =
      Complex.exp ((t : ℂ) * (lam : ℂ)) *
        ∫ ω, Complex.I ^ (N t ω) *
          Complex.exp (Complex.I *
            ∫ s in (0 : ℝ)..(t : ℝ),
              (V (y - ((z : ℤ) : ℝ) * telegraphProcess N s.toNNReal ω) : ℂ)) *
          f (maDirContinuous N z t ω) (telegraphPos N y z t ω) ∂P := by rfl

private noncomputable def sitePhaseGridPhi (V : ℝ → ℝ) (f : ℤˣ → C₀(ℝ, ℂ))
    (t : ℝ≥0) (y : ℝ) (z : ℤˣ) (m : ℕ) (p : ℝ≥0 → ℕ) : ℂ :=
  let δ : ℝ := (t : ℝ) / ((m : ℝ) + 1)
  let T_grid : ℕ → ℝ := fun k ↦
    ∑ r ∈ Finset.range k, δ * (-1 : ℝ) ^ (p (Real.toNNReal ((r : ℝ) * δ)))
  Complex.I ^ (p t) *
    Complex.exp (Complex.I *
      ∑ j ∈ Finset.range (m + 1), (δ : ℂ) * (V (y - ((z : ℤ) : ℝ) * T_grid j) : ℂ)) *
    f ((-1 : ℤˣ) ^ (p t) * z) (y - ((z : ℤ) : ℝ) * T_grid (m + 1))

private lemma tendsto_sitePhaseGridPhi {Ω : Type*} (N : ℝ≥0 → Ω → ℕ)
    {V : ℝ → ℝ} (hV : Continuous V) (f : ℤˣ → C₀(ℝ, ℂ))
    {t : ℝ≥0} (ht_pos : 0 < t) (y : ℝ) (z : ℤˣ)
    (hmono : ∀ ω, Monotone (fun s ↦ N s ω))
    (hcad : ∀ ω, IsCadlag (fun s : ℝ≥0 ↦ (N s ω : ℝ))) (ω : Ω) :
    Tendsto (fun m ↦ sitePhaseGridPhi V f t y z m (fun s ↦ N s ω)) atTop
      (𝓝 (Complex.I ^ (N t ω) *
        Complex.exp (Complex.I *
          ∫ s in (0 : ℝ)..(t : ℝ),
            (V (y - ((z : ℤ) : ℝ) * telegraphProcess N s.toNNReal ω) : ℂ)) *
        f (maDirContinuous N z t ω) (telegraphPos N y z t ω))) := by
  let δ : ℕ → ℝ := fun m ↦ (t : ℝ) / ((m : ℝ) + 1)
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ div_pos (NNReal.coe_pos.mpr ht_pos) (by positivity)
  have hδ_zero : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hm_eq : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) * δ m = (t : ℝ) := fun m ↦ by
    dsimp only [δ]; push_cast; exact mul_div_cancel₀ _ (by positivity)
  have hz_abs : |((z : ℤ) : ℝ)| = 1 := by rcases unitsInt_cases z with rfl | rfl <;> norm_num
  have hstep_close (m : ℕ) (k : ℕ) (hk : k ≤ m + 1) :
      |(y - ((z : ℤ) : ℝ) * ∑ r ∈ Finset.range k,
          δ m * (-1 : ℝ) ^ (N (Real.toNNReal ((r : ℝ) * δ m)) ω)) -
        (y - ((z : ℤ) : ℝ) *
          ∫ u in (0 : ℝ)..((k : ℝ) * δ m), (-1 : ℝ) ^ (N u.toNNReal ω))| ≤
      (2 * (N t ω : ℝ)) * δ m := by
    rw [show (y - ((z : ℤ) : ℝ) * _) - (y - ((z : ℤ) : ℝ) * _) =
      -((z : ℤ) : ℝ) * ((∑ r ∈ Finset.range k,
          δ m * (-1 : ℝ) ^ (N (Real.toNNReal ((r : ℝ) * δ m)) ω)) -
        ∫ u in (0 : ℝ)..((k : ℝ) * δ m), (-1 : ℝ) ^ (N u.toNNReal ω)) by ring,
      abs_mul, abs_neg, hz_abs, one_mul, ← Finset.mul_sum]
    have hb := abs_sum_mul_sub_integral_neg_one_pow_le (hmono ω) (hcad ω) (hδ_pos m) k
    have hle_t : (k : ℝ) * δ m ≤ (t : ℝ) := by
      calc (k : ℝ) * δ m ≤ ((m + 1 : ℕ) : ℝ) * δ m :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (hδ_pos m).le
        _ = (t : ℝ) := hm_eq m
    have hcnt : ((N (Real.toNNReal ((k : ℝ) * δ m)) ω - N 0 ω : ℕ) : ℝ) ≤ (N t ω : ℝ) := by
      exact_mod_cast (Nat.sub_le _ _).trans (hmono ω (Real.toNNReal_le_iff_le_coe.mpr hle_t))
    exact hb.trans (by linarith [mul_le_mul_of_nonneg_left hcnt (by positivity : 0 ≤ 2 * δ m)])
  have hV_lim := tendsto_stepSum_continuous_telegraph hV y z t (hcad ω)
    (δ_seq := δ) (m_seq := fun m ↦ m + 1)
    (x_seq := fun m j ↦ y - ((z : ℤ) : ℝ) * ∑ r ∈ Finset.range j,
      δ m * (-1 : ℝ) ^ (N (Real.toNNReal ((r : ℝ) * δ m)) ω))
    (Eventually.of_forall hδ_pos) hδ_zero
    (Eventually.of_forall fun m ↦ by rw [hm_eq m]; linarith)
    (tendsto_const_nhds.congr fun m ↦ (hm_eq m).symm)
    ⟨2 * (N t ω : ℝ), by positivity,
      Eventually.of_forall fun m j hj ↦ hstep_close m j (le_of_lt hj)⟩
  have hpos_lim : Tendsto (fun m ↦ y - ((z : ℤ) : ℝ) * ∑ r ∈ Finset.range (m + 1),
      δ m * (-1 : ℝ) ^ (N (Real.toNNReal ((r : ℝ) * δ m)) ω)) atTop
      (𝓝 (telegraphPos N y z t ω)) := by
    refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    let Cw : ℝ := 2 * (N t ω : ℝ) + 1
    have hCw : 0 < Cw := by dsimp only [Cw]; positivity
    filter_upwards [hδ_zero.eventually (gt_mem_nhds (div_pos hη hCw))] with m hm
    rw [Real.dist_eq, telegraphPos_def, telegraphProcess_def]
    have hc := hstep_close m (m + 1) le_rfl
    rw [hm_eq m] at hc
    have hle_Cw : (2 * (N t ω : ℝ)) * δ m ≤ Cw * δ m := by
      refine mul_le_mul_of_nonneg_right ?_ (hδ_pos m).le
      change 2 * (N t ω : ℝ) ≤ 2 * (N t ω : ℝ) + 1
      linarith
    exact (hc.trans hle_Cw).trans_lt (by rwa [mul_comm, ← lt_div_iff₀ hCw])
  have hexp_lim : Tendsto (fun m : ℕ ↦ Complex.exp (Complex.I *
      ∑ j ∈ Finset.range (m + 1), (δ m : ℂ) *
        (V (y - ((z : ℤ) : ℝ) * ∑ r ∈ Finset.range j,
          δ m * (-1 : ℝ) ^ (N (Real.toNNReal ((r : ℝ) * δ m)) ω)) : ℂ))) atTop
      (𝓝 (Complex.exp (Complex.I *
        ∫ s in (0 : ℝ)..(t : ℝ),
          (V (y - ((z : ℤ) : ℝ) * telegraphProcess N s.toNNReal ω) : ℂ)))) := by
    have hc := ((Complex.continuous_ofReal.tendsto _).comp hV_lim).const_mul Complex.I
    have htgt : Complex.exp (Complex.I * ((∫ s in (0 : ℝ)..(t : ℝ),
        V (y - ((z : ℤ) : ℝ) * ∫ u in (0 : ℝ)..(s.toNNReal : ℝ),
          (-1 : ℝ) ^ (N u.toNNReal ω)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ∫ s in (0 : ℝ)..(t : ℝ),
        (V (y - ((z : ℤ) : ℝ) * telegraphProcess N s.toNNReal ω) : ℂ)) := by
      simp_rw [intervalIntegral.integral_ofReal, telegraphProcess_def]
    rw [← htgt]
    refine ((Complex.continuous_exp.tendsto _).comp hc).congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Complex.ofReal_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_mul]
  have hf_lim := ((map_continuous (f (maDirContinuous N z t ω))).tendsto _).comp hpos_lim
  exact ((hexp_lim.const_mul (Complex.I ^ (N t ω))).mul hf_lim).congr fun m ↦ by
    simp only [Function.comp_apply, sitePhaseGridPhi, δ, maDirContinuous_def]

private lemma sitePhaseScalingSol_eq_of_isCadlagPoissonProcess
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {N₁ : ℝ≥0 → Ω₁ → ℕ} {N₂ : ℝ≥0 → Ω₂ → ℕ}
    {V : ℝ → ℝ} (hV : Continuous V) {lam : ℝ≥0}
    (h₁ : IsCadlagPoissonProcess P₁ N₁ lam) (h₂ : IsCadlagPoissonProcess P₂ N₂ lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    sitePhaseScalingSol P₁ N₁ V lam f t y z = sitePhaseScalingSol P₂ N₂ V lam f t y z := by
  have _ := h₁.isProbabilityMeasure
  have _ := h₂.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · simp [sitePhaseScalingSol_def, h₁.zero_at_zero, h₂.zero_at_zero, maDirContinuous_def]
  · let δ : ℕ → ℝ := fun m ↦ (t : ℝ) / ((m : ℝ) + 1)
    let Φ : ℕ → (ℝ≥0 → ℕ) → ℂ := fun m p ↦ sitePhaseGridPhi V f t y z m p
    have hΦ_meas (m : ℕ) : Measurable (Φ m) := by
      have hT (k : ℕ) : Measurable (fun p : ℝ≥0 → ℕ ↦
          ∑ r ∈ Finset.range k, δ m * (-1 : ℝ) ^ (p (Real.toNNReal ((r : ℝ) * δ m)))) :=
        Finset.measurable_sum _ fun r _ ↦ measurable_const.mul
          ((Measurable.of_discrete (f := fun c : ℕ ↦ (-1 : ℝ) ^ c)).comp (measurable_pi_apply _))
      have hI : Measurable (fun p : ℝ≥0 → ℕ ↦ Complex.I ^ (p t)) :=
        (Measurable.of_discrete (f := fun c : ℕ ↦ Complex.I ^ c)).comp (measurable_pi_apply t)
      have hexp : Measurable (fun p : ℝ≥0 → ℕ ↦ Complex.exp (Complex.I *
          ∑ j ∈ Finset.range (m + 1),
            (δ m : ℂ) * (V (y - ((z : ℤ) : ℝ) * ∑ r ∈ Finset.range j,
              δ m * (-1 : ℝ) ^ (p (Real.toNNReal ((r : ℝ) * δ m)))) : ℂ))) :=
        Complex.measurable_exp.comp ((Finset.measurable_sum _ fun j _ ↦
          (Complex.continuous_ofReal.measurable.comp
            (hV.measurable.comp (measurable_const.sub (measurable_const.mul (hT j))))).const_mul
            (δ m : ℂ)).const_mul Complex.I)
      have hf_m : Measurable (fun p : ℝ≥0 → ℕ ↦
          f ((-1 : ℤˣ) ^ (p t) * z)
            (y - ((z : ℤ) : ℝ) * ∑ r ∈ Finset.range (m + 1),
              δ m * (-1 : ℝ) ^ (p (Real.toNNReal ((r : ℝ) * δ m))))) := by
        have hcont : Continuous (fun q : ℕ × ℝ ↦ f ((-1 : ℤˣ) ^ q.1 * z) q.2) := by
          rw [continuous_prod_of_discrete_left]; intro c; dsimp only; exact map_continuous _
        exact hcont.measurable.comp
          ((measurable_pi_apply t).prodMk
            (measurable_const.sub (measurable_const.mul (hT (m + 1)))))
      exact (hI.mul hexp).mul hf_m
    let B : ℝ := max ‖f 1‖ ‖f (-1)‖
    have hΦ_norm (m : ℕ) (p : ℝ≥0 → ℕ) : ‖Φ m p‖ ≤ B := by
      dsimp only [Φ, sitePhaseGridPhi]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      have hexp : ‖Complex.exp (Complex.I * ∑ j ∈ Finset.range (m + 1), (δ m : ℂ) *
          (V (y - ((z : ℤ) : ℝ) * ∑ r ∈ Finset.range j,
            δ m * (-1 : ℝ) ^ (p (Real.toNNReal ((r : ℝ) * δ m)))) : ℂ))‖ = 1 := by
        rw [show (∑ j ∈ Finset.range (m + 1), (δ m : ℂ) *
            (V (y - ((z : ℤ) : ℝ) * ∑ r ∈ Finset.range j,
              δ m * (-1 : ℝ) ^ (p (Real.toNNReal ((r : ℝ) * δ m)))) : ℂ)) =
          ((∑ j ∈ Finset.range (m + 1), δ m *
            V (y - ((z : ℤ) : ℝ) * ∑ r ∈ Finset.range j,
              δ m * (-1 : ℝ) ^ (p (Real.toNNReal ((r : ℝ) * δ m)))) : ℝ) : ℂ) by push_cast; rfl,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, one_mul]
      rcases unitsInt_cases ((-1 : ℤˣ) ^ (p t) * z) with hw | hw <;> rw [hw]
      · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (f 1) _).trans (le_max_left _ _)
      · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (f (-1)) _).trans (le_max_right _ _)
    have hid := h₁.identDistrib_path h₂
    have hstep_eq (m : ℕ) :
        (∫ ω, Φ m (fun s ↦ N₁ s ω) ∂P₁) = ∫ ω, Φ m (fun s ↦ N₂ s ω) ∂P₂ :=
      (hid.comp (hΦ_meas m)).integral_eq
    have hlim₁ : Tendsto (fun m ↦ ∫ ω, Φ m (fun s ↦ N₁ s ω) ∂P₁) atTop
        (𝓝 (∫ ω, Complex.I ^ (N₁ t ω) *
          Complex.exp (Complex.I *
            ∫ s in (0 : ℝ)..(t : ℝ),
              (V (y - ((z : ℤ) : ℝ) * telegraphProcess N₁ s.toNNReal ω) : ℂ)) *
          f (maDirContinuous N₁ z t ω) (telegraphPos N₁ y z t ω) ∂P₁)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ B)
        (fun m ↦ ((hΦ_meas m).comp (measurable_pi_iff.mpr h₁.measurable_eval)).aestronglyMeasurable)
        (integrable_const _) (fun m ↦ Eventually.of_forall fun ω ↦ hΦ_norm m (fun s ↦ N₁ s ω))
        (Eventually.of_forall fun ω ↦ tendsto_sitePhaseGridPhi N₁ hV f ht_pos y z
          h₁.monotone h₁.isCadlag ω)
    have hlim₂ : Tendsto (fun m ↦ ∫ ω, Φ m (fun s ↦ N₂ s ω) ∂P₂) atTop
        (𝓝 (∫ ω, Complex.I ^ (N₂ t ω) *
          Complex.exp (Complex.I *
            ∫ s in (0 : ℝ)..(t : ℝ),
              (V (y - ((z : ℤ) : ℝ) * telegraphProcess N₂ s.toNNReal ω) : ℂ)) *
          f (maDirContinuous N₂ z t ω) (telegraphPos N₂ y z t ω) ∂P₂)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ B)
        (fun m ↦ ((hΦ_meas m).comp (measurable_pi_iff.mpr h₂.measurable_eval)).aestronglyMeasurable)
        (integrable_const _) (fun m ↦ Eventually.of_forall fun ω ↦ hΦ_norm m (fun s ↦ N₂ s ω))
        (Eventually.of_forall fun ω ↦ tendsto_sitePhaseGridPhi N₂ hV f ht_pos y z
          h₂.monotone h₂.isCadlag ω)
    rw [sitePhaseScalingSol_def, sitePhaseScalingSol_def,
      tendsto_nhds_unique (hlim₁.congr hstep_eq) hlim₂]

/-- Hyperbolic scaling limit for the site-dependent global-phase quantum walk with continuous
potential `V : ℝ → ℝ`: as `ε → 0⁺`, the rescaled walk converges pointwise to
`sitePhaseScalingSol P N V lam f t y z`. -/
theorem tendsto_sitePhase_scaling_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {V : ℝ → ℝ} (hV : Continuous V) {lam : ℝ≥0} (hlam : 0 < lam)
    (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (hℓ2 : ∀ ε, 0 < ε → Memℓp (rescaledInitFun f ε) 2)
    (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
        sitePhaseQuantumWalk (fun m : ℤ ↦ ε * V (ε * (m : ℝ))) (ε * (lam : ℝ))
          (rescaledInitState f ε (hℓ2 ε hε)) ⌊(t : ℝ) / ε⌋₊ (⌊y / ε⌋, z) else 0)
      (𝓝[>] 0) (𝓝 (sitePhaseScalingSol P N V lam f t y z)) := by
  have _ := isProbabilityMeasure_canPoissonMeasure hlam
  have hcan := isCadlagPoissonProcess_canPoissonCount hlam
  rw [sitePhaseScalingSol_eq_of_isCadlagPoissonProcess hV hN hcan]
  let discInc : ℝ → ℕ → (ℕ → ℝ≥0) → ℕ := fun ε j ω ↦
    canPoissonCount (Real.toNNReal (((j + 1 : ℕ) : ℝ) * ε)) ω -
      canPoissonCount (Real.toNNReal ((j : ℝ) * ε)) ω
  have hdisc_sum : ∀ {ε : ℝ}, 0 < ε → ∀ (n : ℕ) (ω : ℕ → ℝ≥0),
      ∑ j ∈ Finset.range n, discInc ε j ω =
        canPoissonCount (Real.toNNReal ((n : ℝ) * ε)) ω := fun {ε} hε n ω ↦ by
    induction n with
    | zero => simp [hcan.zero_at_zero ω]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      exact Nat.add_sub_of_le (hcan.monotone ω (Real.toNNReal_mono (by push_cast; linarith)))
  have hfloor_lim : Tendsto (fun ε : ℝ ↦ (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε) (𝓝[>] 0) (𝓝 (t : ℝ)) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε_pos, hε_lt⟩
    have hle : (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε ≤ (t : ℝ) :=
      (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_nonneg (NNReal.coe_nonneg t) hε_pos.le))
    have hlt : (t : ℝ) - ε < (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε := by
      have hm := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t : ℝ) / ε)) hε_pos
      rw [add_mul, div_mul_cancel₀ _ hε_pos.ne', one_mul] at hm; linarith
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
  let F_int : ℝ → (ℕ → ℝ≥0) → ℂ := fun ε ω ↦ if 0 < ε then
    Complex.I ^ (maState (discInc ε) ⌊(t : ℝ) / ε⌋₊ ω).val *
      Complex.exp (Complex.I *
        ∑ j ∈ Finset.Icc 1 ⌊(t : ℝ) / ε⌋₊,
          ((ε * V (ε * (maPos (discInc ε) ⌊y / ε⌋ z j ω : ℝ)) : ℝ) : ℂ)) *
      f (maDir (discInc ε) z ⌊(t : ℝ) / ε⌋₊ ω)
        (ε * (maPos (discInc ε) ⌊y / ε⌋ z ⌊(t : ℝ) / ε⌋₊ ω : ℝ)) else 0
  have hF_rep : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (if hε : 0 < ε then sitePhaseQuantumWalk (fun m : ℤ ↦ ε * V (ε * (m : ℝ))) (ε * (lam : ℝ))
          (rescaledInitState f ε (hℓ2 ε hε)) ⌊(t : ℝ) / ε⌋₊ (⌊y / ε⌋, z) else 0) =
        Complex.exp ((⌊(t : ℝ) / ε⌋₊ : ℂ) * (ε * (lam : ℝ) : ℝ)) *
          ∫ ω, F_int ε ω ∂canPoissonMeasure lam := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    replace hε : 0 < ε := hε
    simp only [hε, ↓reduceDIte]
    have hθ_coe : ((Real.toNNReal (ε * (lam : ℝ)) : ℝ≥0) : ℝ) = ε * (lam : ℝ) :=
      Real.coe_toNNReal _ (by positivity)
    have hind : iIndepFun (discInc ε) (canPoissonMeasure lam) :=
      hcan.hasIndepIncrements.nat fun _ _ hij ↦
        Real.toNNReal_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hε.le)
    have hlaw : ∀ j, HasLaw (discInc ε j)
        (poissonMeasure (Real.toNNReal (ε * (lam : ℝ)))) (canPoissonMeasure lam) := fun j ↦ by
      have hle : Real.toNNReal ((j : ℝ) * ε) ≤ Real.toNNReal (((j + 1 : ℕ) : ℝ) * ε) :=
        Real.toNNReal_mono (by push_cast; linarith)
      have hrate : lam * (Real.toNNReal (((j + 1 : ℕ) : ℝ) * ε) - Real.toNNReal ((j : ℝ) * ε)) =
          Real.toNNReal (ε * (lam : ℝ)) := NNReal.coe_injective <| by
        rw [NNReal.coe_mul, NNReal.coe_sub hle, Real.coe_toNNReal _ (by positivity),
          Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
        push_cast; ring
      simpa only [hrate] using hcan.hasLaw_sub hle
    rw [← hθ_coe, feynman_formula_sitePhaseCoin (fun m : ℤ ↦ ε * V (ε * (m : ℝ)))
      (Real.toNNReal (ε * (lam : ℝ))) (discInc ε) hind hlaw
      (rescaledInitState f ε (hℓ2 ε hε)) ⌊(t : ℝ) / ε⌋₊ ⌊y / ε⌋ z, hθ_coe]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [F_int, hε, rescaledInitState_apply]
  refine Tendsto.congr' (EventuallyEq.symm hF_rep) ?_
  rw [sitePhaseScalingSol_def]
  refine Tendsto.mul ?_ ?_
  · have hc : Tendsto (fun ε : ℝ ↦ (((⌊(t : ℝ) / ε⌋₊ : ℝ) * (ε * (lam : ℝ)) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (((t : ℝ) * (lam : ℝ) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp
        ((hfloor_lim.mul_const (lam : ℝ)).congr fun ε ↦ by ring)
    have heq_exp : (fun ε : ℝ ↦ Complex.exp ((⌊(t : ℝ) / ε⌋₊ : ℂ) * (ε * (lam : ℝ) : ℝ))) =
        fun ε : ℝ ↦ Complex.exp (((⌊(t : ℝ) / ε⌋₊ : ℝ) * (ε * (lam : ℝ)) : ℝ) : ℂ) := by
      ext ε; push_cast; rfl
    rw [heq_exp, show ((t : ℂ) * (lam : ℂ)) = (((t : ℝ) * (lam : ℝ) : ℝ) : ℂ) by push_cast; rfl]
    exact (Complex.continuous_exp.tendsto _).comp hc
  · let B : ℝ := max ‖f 1‖ ‖f (-1)‖
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      replace hε : 0 < ε := hε
      let n : ℕ := ⌊(t : ℝ) / ε⌋₊
      have hm_disc : ∀ j, Measurable (discInc ε j) :=
        fun j ↦ (hcan.measurable_eval _).sub (hcan.measurable_eval _)
      have hm_pos_k (k : ℕ) : Measurable (fun ω ↦ maPos (discInc ε) ⌊y / ε⌋ z k ω) := by
        simp_rw [maPos_eq_sub_mul_maAdditive, maAdditive_def, maState_def]
        exact measurable_const.sub (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
          (Measurable.of_discrete (f := fun c : ℕ ↦ (-1 : ℤ) ^ ((c : ZMod 4).val))).comp
            (Finset.measurable_sum _ fun i _ ↦ hm_disc i)))
      have hm_sum : Measurable (fun ω ↦ ∑ j ∈ Finset.range n, discInc ε j ω) :=
        Finset.measurable_sum _ fun j _ ↦ hm_disc j
      have hm_I : Measurable (fun ω ↦ Complex.I ^ (maState (discInc ε) n ω).val) := by
        simp_rw [maState_def]
        exact (Measurable.of_discrete (f := fun c : ℕ ↦ Complex.I ^ (c : ZMod 4).val)).comp hm_sum
      have hm_exp : Measurable (fun ω ↦ Complex.exp (Complex.I *
          ∑ j ∈ Finset.Icc 1 n,
            ((ε * V (ε * (maPos (discInc ε) ⌊y / ε⌋ z j ω : ℝ)) : ℝ) : ℂ))) :=
        Complex.measurable_exp.comp ((Finset.measurable_sum _ fun j _ ↦
          (Measurable.of_discrete (f := fun m : ℤ ↦ ((ε * V (ε * (m : ℝ)) : ℝ) : ℂ))).comp
            (hm_pos_k j)).const_mul Complex.I)
      have hm_f : Measurable (fun ω ↦
          f (maDir (discInc ε) z n ω) (ε * (maPos (discInc ε) ⌊y / ε⌋ z n ω : ℝ))) := by
        have hcont : Continuous (fun q : ℕ × ℝ ↦ f ((-1 : ℤˣ) ^ q.1 * z) q.2) := by
          rw [continuous_prod_of_discrete_left]; intro c; dsimp only; exact map_continuous _
        have heq_f : (fun ω ↦
            f (maDir (discInc ε) z n ω) (ε * (maPos (discInc ε) ⌊y / ε⌋ z n ω : ℝ))) =
            fun ω ↦ (fun q : ℕ × ℝ ↦ f ((-1 : ℤˣ) ^ q.1 * z) q.2)
              (∑ j ∈ Finset.range n, discInc ε j ω,
                ε * (maPos (discInc ε) ⌊y / ε⌋ z n ω : ℝ)) := by
          ext ω; rw [maDir_eq_neg_one_pow_sum]
        rw [heq_f]
        exact hcont.measurable.comp (hm_sum.prodMk (measurable_const.mul
          ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp (hm_pos_k n))))
      have heq_F : F_int ε = fun ω ↦
          Complex.I ^ (maState (discInc ε) n ω).val *
            Complex.exp (Complex.I * ∑ j ∈ Finset.Icc 1 n,
              ((ε * V (ε * (maPos (discInc ε) ⌊y / ε⌋ z j ω : ℝ)) : ℝ) : ℂ)) *
            f (maDir (discInc ε) z n ω) (ε * (maPos (discInc ε) ⌊y / ε⌋ z n ω : ℝ)) := by
        ext ω; simp [F_int, hε, n]
      rw [heq_F]
      exact ((hm_I.mul hm_exp).mul hm_f).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      replace hε : 0 < ε := hε
      refine Eventually.of_forall fun ω ↦ ?_
      have hexp : ‖Complex.exp (Complex.I * ∑ j ∈ Finset.Icc 1 ⌊(t : ℝ) / ε⌋₊,
          ((ε * V (ε * (maPos (discInc ε) ⌊y / ε⌋ z j ω : ℝ)) : ℝ) : ℂ))‖ = 1 := by
        rw [show (∑ j ∈ Finset.Icc 1 ⌊(t : ℝ) / ε⌋₊,
            ((ε * V (ε * (maPos (discInc ε) ⌊y / ε⌋ z j ω : ℝ)) : ℝ) : ℂ)) =
          ((∑ j ∈ Finset.Icc 1 ⌊(t : ℝ) / ε⌋₊,
            ε * V (ε * (maPos (discInc ε) ⌊y / ε⌋ z j ω : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      simp only [F_int, hε, ↓reduceIte, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, hexp]
      rcases unitsInt_cases (maDir (discInc ε) z ⌊(t : ℝ) / ε⌋₊ ω) with hw | hw <;> rw [hw]
      · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (f 1) _).trans (le_max_left _ _)
      · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (f (-1)) _).trans (le_max_right _ _)
    · have hfl_nn : Tendsto (fun ε : ℝ ↦ Real.toNNReal ((⌊(t : ℝ) / ε⌋₊ : ℝ) * ε))
          (𝓝[>] 0) (𝓝 t) := by
        have hcomp := (continuous_real_toNNReal.tendsto (t : ℝ)).comp hfloor_lim
        simpa only [Function.comp_def, Real.toNNReal_coe] using hcomp
      filter_upwards [ae_eventually_canPoissonCount_tendsto hlam hfl_nn] with ω hω_eq
      have hz_abs : |((z : ℤ) : ℝ)| = 1 := by rcases unitsInt_cases z with rfl | rfl <;> norm_num
      have hsum_add_eq {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
          (maAdditive (discInc ε) k ω : ℝ) =
            ∑ r ∈ Finset.range k,
              (-1 : ℝ) ^ (canPoissonCount (Real.toNNReal ((r : ℝ) * ε)) ω) := by
        simp only [maAdditive_def, Int.cast_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hm : (-1 : ℤ) ^ (maState (discInc ε) r ω).val =
            (-1 : ℤ) ^ (∑ i ∈ Finset.range r, discInc ε i ω) := by
          have h := congr_arg Units.val
            (neg_one_unitsInt_pow_zmod4 (∑ i ∈ Finset.range r, discInc ε i ω))
          simpa only [maState_def, neg_one_pow_unitsInt] using h
        rw [hm, hdisc_sum hε]; push_cast; rfl
      have hclose_k {ε : ℝ} (hε : 0 < ε) (k : ℕ) (hk : (k : ℝ) * ε ≤ (t : ℝ) + 1) :
          |ε * (maPos (discInc ε) ⌊y / ε⌋ z k ω : ℝ) -
            (y - ((z : ℤ) : ℝ) *
              ∫ u in (0 : ℝ)..((k : ℝ) * ε), (-1 : ℝ) ^ (canPoissonCount u.toNNReal ω))| ≤
          (2 * (canPoissonCount (t + 1) ω : ℝ) + 1) * ε := by
        rw [maPos_eq_sub_mul_maAdditive]
        have he1 : |ε * (⌊y / ε⌋ : ℝ) - y| ≤ ε := by
          have hm1 := mul_le_mul_of_nonneg_left (Int.floor_le (y / ε)) hε.le
          have hm2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (y / ε)) hε
          rw [mul_div_cancel₀ _ hε.ne'] at hm1 hm2
          rw [abs_of_nonpos (by linarith)]; linarith
        have he2 : |ε * (maAdditive (discInc ε) k ω : ℝ) -
            ∫ u in (0 : ℝ)..((k : ℝ) * ε), (-1 : ℝ) ^ (canPoissonCount u.toNNReal ω)| ≤
            2 * ε * (canPoissonCount (t + 1) ω : ℝ) := by
          rw [hsum_add_eq hε k]
          have hb := abs_sum_mul_sub_integral_neg_one_pow_le (hcan.monotone ω) (hcan.isCadlag ω)
            hε k
          have hcnt : ((canPoissonCount (Real.toNNReal ((k : ℝ) * ε)) ω -
              canPoissonCount 0 ω : ℕ) : ℝ) ≤ (canPoissonCount (t + 1) ω : ℝ) := by
            have hle_t1 : Real.toNNReal ((k : ℝ) * ε) ≤ t + 1 := by
              rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_add, NNReal.coe_one]; exact hk
            exact_mod_cast (Nat.sub_le _ _).trans (hcan.monotone ω hle_t1)
          exact hb.trans (by gcongr)
        rw [show ε * ((⌊y / ε⌋ - (z : ℤ) * maAdditive (discInc ε) k ω : ℤ) : ℝ) -
            (y - ((z : ℤ) : ℝ) *
              ∫ u in (0 : ℝ)..((k : ℝ) * ε), (-1 : ℝ) ^ (canPoissonCount u.toNNReal ω)) =
            (ε * (⌊y / ε⌋ : ℝ) - y) - ((z : ℤ) : ℝ) *
              (ε * (maAdditive (discInc ε) k ω : ℝ) -
                ∫ u in (0 : ℝ)..((k : ℝ) * ε), (-1 : ℝ) ^ (canPoissonCount u.toNNReal ω)) by
          push_cast; ring]
        calc |(ε * (⌊y / ε⌋ : ℝ) - y) - ((z : ℤ) : ℝ) * _|
            ≤ |ε * (⌊y / ε⌋ : ℝ) - y| + |((z : ℤ) : ℝ) * _| := abs_sub _ _
          _ ≤ ε + 1 * (2 * ε * (canPoissonCount (t + 1) ω : ℝ)) := by
            rw [abs_mul, hz_abs]; linarith
          _ = (2 * (canPoissonCount (t + 1) ω : ℝ) + 1) * ε := by ring
      have hpot_lim : Tendsto
          (fun ε : ℝ ↦ ∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊,
            ε * V (ε * (maPos (discInc ε) ⌊y / ε⌋ z (j + 1) ω : ℝ)))
          (𝓝[>] 0)
          (𝓝 (∫ s in (0 : ℝ)..(t : ℝ),
            V (y - ((z : ℤ) : ℝ) * telegraphProcess canPoissonCount s.toNNReal ω))) := by
        have hpot_raw := tendsto_stepSum_continuous_telegraph hV y z t (hcan.isCadlag ω)
          (δ_seq := id) (m_seq := fun ε ↦ ⌊(t : ℝ) / ε⌋₊)
          (x_seq := fun ε j ↦ ε * (maPos (discInc ε) ⌊y / ε⌋ z (j + 1) ω : ℝ))
          (l := 𝓝[>] 0)
          self_mem_nhdsWithin (tendsto_id.mono_left nhdsWithin_le_nhds)
          (by
            filter_upwards [self_mem_nhdsWithin] with ε hε
            replace hε : 0 < ε := hε
            have hle : (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε ≤ (t : ℝ) :=
              (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg (NNReal.coe_nonneg t) hε.le))
            change (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε ≤ (t : ℝ) + 1
            linarith)
          hfloor_lim
          ⟨2 * (canPoissonCount (t + 1) ω : ℝ) + 2, by positivity, ?_⟩
        · simpa only [id_eq, telegraphProcess_def] using hpot_raw
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε_pos, _⟩ j hj
          have hjp1_le : ((j + 1 : ℕ) : ℝ) * ε ≤ (t : ℝ) + 1 := by
            have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (⌊(t : ℝ) / ε⌋₊ : ℝ) := by exact_mod_cast hj
            have hn_le : (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε ≤ (t : ℝ) :=
              (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_nonneg (NNReal.coe_nonneg t) hε_pos.le))
            linarith [mul_le_mul_of_nonneg_right hj_le hε_pos.le]
          have hc1 := hclose_k hε_pos (j + 1) hjp1_le
          have hint_adj :
              |(y - ((z : ℤ) : ℝ) *
                  ∫ u in (0 : ℝ)..(((j + 1 : ℕ) : ℝ) * ε),
                    (-1 : ℝ) ^ (canPoissonCount u.toNNReal ω)) -
                (y - ((z : ℤ) : ℝ) *
                  ∫ u in (0 : ℝ)..((j : ℝ) * ε),
                    (-1 : ℝ) ^ (canPoissonCount u.toNNReal ω))| ≤ ε := by
            rw [show (y - ((z : ℤ) : ℝ) * _) - (y - ((z : ℤ) : ℝ) * _) =
              -((z : ℤ) : ℝ) *
                ((∫ u in (0 : ℝ)..(((j + 1 : ℕ) : ℝ) * ε),
                    (-1 : ℝ) ^ (canPoissonCount u.toNNReal ω)) -
                  ∫ u in (0 : ℝ)..((j : ℝ) * ε),
                    (-1 : ℝ) ^ (canPoissonCount u.toNNReal ω)) by ring,
              abs_mul, abs_neg, hz_abs, one_mul,
              ← intervalIntegral.integral_add_adjacent_intervals
                (intervalIntegrable_neg_one_pow (hcan.isCadlag ω) 0 ((j : ℝ) * ε))
                (intervalIntegrable_neg_one_pow (hcan.isCadlag ω) ((j : ℝ) * ε)
                  (((j + 1 : ℕ) : ℝ) * ε)),
              add_sub_cancel_left, ← Real.norm_eq_abs]
            refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
              fun _ _ ↦ by simp).trans ?_
            rw [one_mul, show ((j + 1 : ℕ) : ℝ) * ε - (j : ℝ) * ε = ε by push_cast; ring,
              abs_of_pos hε_pos]
          exact (abs_sub_le _ _ _).trans (by dsimp only [id_eq]; linarith)
      have hpos_lim : Tendsto
          (fun ε : ℝ ↦ ε * (maPos (discInc ε) ⌊y / ε⌋ z ⌊(t : ℝ) / ε⌋₊ ω : ℝ)) (𝓝[>] 0)
          (𝓝 (telegraphPos canPoissonCount y z t ω)) := by
        refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
        let Cw : ℝ := 2 * (canPoissonCount (t + 1) ω : ℝ) + 2
        have hCw : 0 < Cw := by dsimp only [Cw]; positivity
        filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hδ hCw))] with ε ⟨hε_pos, hε_lt⟩
        let n : ℕ := ⌊(t : ℝ) / ε⌋₊
        have hn_le : (n : ℝ) * ε ≤ (t : ℝ) :=
          (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_nonneg (NNReal.coe_nonneg t) hε_pos.le))
        have ht_lt : (t : ℝ) < ((n + 1 : ℕ) : ℝ) * ε := by
          have hm := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t : ℝ) / ε)) hε_pos
          rw [div_mul_cancel₀ _ hε_pos.ne'] at hm; exact_mod_cast hm
        have hc := hclose_k hε_pos n (by linarith)
        have htail :
            |(y - ((z : ℤ) : ℝ) *
                ∫ u in (0 : ℝ)..((n : ℝ) * ε), (-1 : ℝ) ^ (canPoissonCount u.toNNReal ω)) -
              telegraphPos canPoissonCount y z t ω| ≤ ε := by
          rw [telegraphPos_def, telegraphProcess_def,
            show (y - ((z : ℤ) : ℝ) * _) - (y - ((z : ℤ) : ℝ) * _) =
              ((z : ℤ) : ℝ) *
                ((∫ u in (0 : ℝ)..(t : ℝ), (-1 : ℝ) ^ (canPoissonCount u.toNNReal ω)) -
                  ∫ u in (0 : ℝ)..((n : ℝ) * ε), (-1 : ℝ) ^ (canPoissonCount u.toNNReal ω)) by
              ring,
            abs_mul, hz_abs, one_mul,
            ← intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_neg_one_pow (hcan.isCadlag ω) 0 ((n : ℝ) * ε))
              (intervalIntegrable_neg_one_pow (hcan.isCadlag ω) ((n : ℝ) * ε) (t : ℝ)),
            add_sub_cancel_left, ← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
            fun _ _ ↦ by simp).trans ?_
          rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hn_le)]
          push_cast at ht_lt; linarith
        rw [Real.dist_eq]
        have hle_Cw : |ε * (maPos (discInc ε) ⌊y / ε⌋ z n ω : ℝ) -
            telegraphPos canPoissonCount y z t ω| ≤ Cw * ε :=
          (abs_sub_le _ _ _).trans (by dsimp only [Cw]; linarith)
        exact hle_Cw.trans_lt (by
          have h1 : ε < δ / Cw := hε_lt.trans_le (min_le_right _ _)
          rwa [mul_comm, ← lt_div_iff₀ hCw])
      have hexp_lim : Tendsto (fun ε : ℝ ↦ Complex.exp (Complex.I *
          ∑ j ∈ Finset.Icc 1 ⌊(t : ℝ) / ε⌋₊,
            ((ε * V (ε * (maPos (discInc ε) ⌊y / ε⌋ z j ω : ℝ)) : ℝ) : ℂ))) (𝓝[>] 0)
          (𝓝 (Complex.exp (Complex.I *
            ∫ s in (0 : ℝ)..(t : ℝ),
              (V (y - ((z : ℤ) : ℝ) * telegraphProcess canPoissonCount s.toNNReal ω) : ℂ)))) := by
        have hc := ((Complex.continuous_ofReal.tendsto _).comp hpot_lim).const_mul Complex.I
        rw [intervalIntegral.integral_ofReal]
        refine ((Complex.continuous_exp.tendsto _).comp hc).congr fun ε ↦ ?_
        have hbij : Finset.Icc 1 ⌊(t : ℝ) / ε⌋₊ =
            (Finset.range ⌊(t : ℝ) / ε⌋₊).map ⟨(· + 1), add_left_injective 1⟩ := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨h1, hn⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨j, hj, hm⟩ ↦ by omega⟩
        dsimp only [Function.comp_apply]
        rw [hbij, Finset.sum_map, Complex.ofReal_sum]
        rfl
      have hf_lim :=
        ((map_continuous (f (maDirContinuous canPoissonCount z t ω))).tendsto _).comp hpos_lim
      have hmul_lim := (hexp_lim.const_mul (Complex.I ^ (canPoissonCount t ω))).mul hf_lim
      refine hmul_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hω_eq] with ε hε heq_cnt
      replace hε : 0 < ε := hε
      simp only [Function.comp_def, F_int, hε, ↓reduceIte, complex_I_pow_maState,
        maDir_eq_neg_one_pow_sum, hdisc_sum hε, heq_cnt, maDirContinuous_def]

end Papers.arxiv_2510_12038
