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

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Site-Dependent Rotation Angles: Conditional Poisson Feynman Formula

This file formalizes Section 5.2.2 of `arXiv:2510.12038v2` for the discrete-time quantum walk with
site-dependent rotation coin `exp(i Θ(x) σ₁)` on `ℓ²(ℤ × ℤˣ, ℂ)`, proving the Feynman path
series, the conditional Poisson cylinder law `IsSiteAnglePoissonProcess`, the probabilistic
Feynman representation `feynman_formula_siteAngleCoin`, and a canonical probability-space
realization via `Measure.infinitePi` over `ℕ × ℤ`.

## Main declarations

* `Papers.«arxiv-2510.12038».siteAngleCoin`,
  `Papers.«arxiv-2510.12038».siteAngleQuantumWalk`: site-dependent rotation coin
  `exp(i Θ(x) σ₁)` and its `n`-step discrete-time quantum walk.
* `Papers.«arxiv-2510.12038».siteAngleQuantumWalk_eq_tsum_fin`: `n`-step Feynman-path series
  expansion with site-dependent path weights `Θ(X_{j+1})`.
* `Papers.«arxiv-2510.12038».IsSiteAnglePoissonProcess`,
  `Papers.«arxiv-2510.12038».feynman_formula_siteAngleCoin`: conditional Poisson cylinder law
  `N_m | (N_0, ..., N_{m-1}) ~ Poi(Θ(X_{m+1}))` and probabilistic Feynman formula with factor
  `exp(∑_{j < n} Θ(X_{j+1}))`.
* `Papers.«arxiv-2510.12038».exists_siteAngle_poisson_process`: canonical non-vacuity realization
  on `Measure.infinitePi` for every `Θ : ℤ → ℝ≥0` and `(x, z) : ℤ × ℤˣ`.

## Source correspondence

Formalizes Section 5.2.2 (`\subsubsection{Rotation coin with site-dependent angles}`) of
`arXiv:2510.12038v2`:
* Section 5.2.2, Theorem (`\label{thm: site_dependent_angle_coin}`,
  `\label{eqns: site_dependent_angle_coin}`, `\label{eqns: site_dependent_angle_expansion}`,
  `Section5.tex` lines 166–207): `siteAngleCoin`, `siteAngleQuantumWalk`,
  `siteAngleQuantumWalk_eq_tsum_fin`, `IsSiteAnglePoissonProcess`,
  `feynman_formula_siteAngleCoin`, `exists_siteAngle_poisson_process`.

## Formalization notes

In `Section5.tex` lines 173 and 253, `\Theta : \Z \to \R` omits non-negativity in the statement,
whereas `Poi(\Theta(X_j))` in line 178 requires `Θ : ℤ → ℝ≥0` (matching the Poisson parameter type
of `poissonMeasure`).
-/

public section

open scoped NNReal ENNReal Nat
open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability

namespace Papers.arxiv_2510_12038

/-! ### Section 5.2.2: Rotation coin with site-dependent angles -/

/-- Site-dependent rotation coin `exp(i Θ(x) σ₁)` bundled in `Matrix.unitaryGroup ℤˣ ℂ`. -/
noncomputable def siteAngleCoin (Θ : ℤ → ℝ) (x : ℤ) : Matrix.unitaryGroup ℤˣ ℂ :=
  rotationCoinUnitary (Θ x)

theorem siteAngleCoin_def (Θ : ℤ → ℝ) (x : ℤ) :
    siteAngleCoin Θ x = rotationCoinUnitary (Θ x) := by rfl

@[simp]
theorem siteAngleCoin_coe (Θ : ℤ → ℝ) (x : ℤ) :
    ((siteAngleCoin Θ x : Matrix.unitaryGroup ℤˣ ℂ) : Matrix ℤˣ ℤˣ ℂ) = rotationCoin (Θ x) := by
  rw [siteAngleCoin_def, rotationCoinUnitary_coe]

/-- The `n`-step discrete-time quantum walk with site-dependent rotation coin `siteAngleCoin Θ`. -/
noncomputable def siteAngleQuantumWalk (Θ : ℤ → ℝ) (ψ₀ : StateSpace) (n : ℕ) : StateSpace :=
  quantumWalk (siteAngleCoin Θ) ψ₀ n

theorem siteAngleQuantumWalk_def (Θ : ℤ → ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    siteAngleQuantumWalk Θ ψ₀ n = quantumWalk (siteAngleCoin Θ) ψ₀ n := by rfl

@[simp]
theorem siteAngleQuantumWalk_zero (Θ : ℤ → ℝ) (ψ₀ : StateSpace) :
    siteAngleQuantumWalk Θ ψ₀ 0 = ψ₀ :=
  quantumWalk_zero (siteAngleCoin Θ) ψ₀

@[simp]
theorem siteAngleQuantumWalk_succ (Θ : ℤ → ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    siteAngleQuantumWalk Θ ψ₀ (n + 1) =
      walkOp (siteAngleCoin Θ) (siteAngleQuantumWalk Θ ψ₀ n) :=
  quantumWalk_succ (siteAngleCoin Θ) ψ₀ n

@[simp]
theorem norm_siteAngleQuantumWalk (Θ : ℤ → ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    ‖siteAngleQuantumWalk Θ ψ₀ n‖ = ‖ψ₀‖ :=
  norm_quantumWalk (siteAngleCoin Θ) ψ₀ n

private lemma walkOp_siteAngleCoin_apply (Θ : ℤ → ℝ) (ψ : StateSpace) (x : ℤ) (z : ℤˣ) :
    walkOp (siteAngleCoin Θ) ψ (x, z) = rotWalkOp (Θ (x - (z : ℤ))) ψ (x, z) := by
  rw [walkOp_apply, rotWalkOp_def, homWalkOp_apply]; rfl

private lemma summable_norm_siteAngleTerm (Θ : ℤ → ℝ) (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    Summable fun k : Fin n → ℕ ↦
      ‖(∏ j : Fin n,
          ((Complex.I * Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℂ) ^ k j /
            ((k j)! : ℂ))) *
        ψ₀ (pathXFin x z k, pathZFin z k)‖ := by
  let M : ℝ := ∑ y ∈ Finset.Icc (x - (n : ℤ)) (x + (n : ℤ)), |Θ y|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hΘ_le (k : Fin n → ℕ) (j : Fin n) :
      |Θ (pathX x z (extendFinTuple k) (j.1 + 1))| ≤ M := by
    have habs := abs_pathX_sub_le x z (extendFinTuple k) (j.1 + 1)
    have hle_n : ((j.1 + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.succ_le_of_lt j.2
    rw [abs_sub_le_iff] at habs
    have hlo : x - (n : ℤ) ≤ pathX x z (extendFinTuple k) (j.1 + 1) := by linarith
    have hhi : pathX x z (extendFinTuple k) (j.1 + 1) ≤ x + (n : ℤ) := by linarith
    exact Finset.single_le_sum (fun (_ : ℤ) _ ↦ (abs_nonneg _ : (0 : ℝ) ≤ _))
      (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_expSeries_prod M n).mul_left ‖ψ₀‖)
  rw [norm_mul, norm_prod, abs_of_nonneg hM0]
  have hprod_le :
      (∏ j : Fin n, ‖(Complex.I * Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℂ) ^ k j /
        ((k j)! : ℂ)‖) ≤ ∏ j : Fin n, (M ^ k j / ((k j)! : ℝ)) := by
    have hfactor : ∀ j : Fin n,
        ‖(Complex.I * Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℂ) ^ k j / ((k j)! : ℂ)‖ ≤
          M ^ k j / ((k j)! : ℝ) := fun j ↦ by
      rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hΘ_le k j) (k j)) (Nat.cast_nonneg _)
    have hgen : ∀ s : Finset (Fin n),
        (∏ j ∈ s, ‖(Complex.I * Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℂ) ^ k j /
          ((k j)! : ℂ)‖) ≤ ∏ j ∈ s, (M ^ k j / ((k j)! : ℝ)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfactor a) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          ((norm_nonneg _).trans (hfactor a))
    exact hgen Finset.univ
  exact (mul_le_mul hprod_le (norm_apply_le_norm_state ψ₀ _) (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans_eq (mul_comm _ _)

/-- `n`-step Feynman-path series expansion for `siteAngleQuantumWalk`. -/
theorem siteAngleQuantumWalk_eq_tsum_fin (Θ : ℤ → ℝ) (ψ₀ : StateSpace) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    siteAngleQuantumWalk Θ ψ₀ n (x, z) =
      ∑' k : Fin n → ℕ,
        (∏ j : Fin n,
          ((Complex.I * Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℂ) ^ k j /
            ((k j)! : ℂ))) *
          ψ₀ (pathXFin x z k, pathZFin z k) := by
  induction n generalizing x z with
  | zero =>
    rw [siteAngleQuantumWalk_zero, tsum_fintype]; simp
  | succ n ih =>
    rw [siteAngleQuantumWalk_succ, walkOp_siteAngleCoin_apply, rotWalkOp_apply_eq_tsum]
    simp_rw [ih]
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv fun _ ↦ ℕ
    have hsum' : Summable fun p : ℕ × (Fin n → ℕ) ↦
        (∏ j : Fin (n + 1),
          ((Complex.I * Θ (pathX x z (extendFinTuple (e p)) (j.1 + 1)) : ℂ) ^ (e p j) /
            (((e p j)! : ℂ)))) *
          ψ₀ (pathXFin x z (e p), pathZFin z (e p)) :=
      e.summable_iff.mpr (summable_norm_siteAngleTerm Θ ψ₀ (n + 1) x z).of_norm
    have hstep (k₀ : ℕ) (k : Fin n → ℕ) :
        ((Complex.I * Θ (x - (z : ℤ)) : ℂ) ^ k₀ / (k₀ ! : ℂ)) *
          ((∏ j : Fin n,
            ((Complex.I * Θ (pathX (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z)
              (extendFinTuple k) (j.1 + 1)) : ℂ) ^ k j / ((k j)! : ℂ))) *
            ψ₀ (pathXFin (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z) k,
              pathZFin ((-1 : ℤˣ) ^ k₀ * z) k)) =
        (∏ j : Fin (n + 1),
          ((Complex.I * Θ (pathX x z (extendFinTuple (e (k₀, k))) (j.1 + 1)) : ℂ) ^
            (e (k₀, k) j) / (((e (k₀, k) j)! : ℂ)))) *
          ψ₀ (pathXFin x z (e (k₀, k)), pathZFin z (e (k₀, k))) := by
      have he : e (k₀, k) = Fin.cons k₀ k := rfl
      rw [he, pathXFin_cons, pathZFin_cons, Fin.prod_univ_succ]
      have h0 : pathX x z (extendFinTuple (Fin.cons k₀ k)) ((0 : Fin (n + 1)).1 + 1) =
          x - (z : ℤ) := by
        rw [Fin.val_zero, zero_add, pathX_succ, pathX_zero, pathZ_zero]
      have hprod_eq :
          (∏ j : Fin n,
            ((Complex.I * Θ (pathX (x - (z : ℤ)) ((-1 : ℤˣ) ^ k₀ * z)
              (extendFinTuple k) (j.1 + 1)) : ℂ) ^ k j / ((k j)! : ℂ))) =
          ∏ j : Fin n,
            ((Complex.I * Θ (pathX x z (extendFinTuple (Fin.cons k₀ k))
              ((j.succ : Fin (n + 1)).1 + 1)) : ℂ) ^ (Fin.cons (α := fun _ ↦ ℕ) k₀ k j.succ) /
              (((Fin.cons (α := fun _ ↦ ℕ) k₀ k j.succ)! : ℂ))) :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [Fin.val_succ, pathX_extendFinTuple_cons x z k₀ k (j.1 + 1),
            Fin.cons_succ (α := fun _ ↦ ℕ)]
      rw [h0, Fin.cons_zero, ← hprod_eq]
      ring
    rw [← e.tsum_eq, hsum'.tsum_prod' fun k₀ ↦
      (((summable_norm_siteAngleTerm Θ ψ₀ n (x - (z : ℤ))
        ((-1 : ℤˣ) ^ k₀ * z)).of_norm).mul_left _).congr (hstep k₀)]
    refine tsum_congr fun k₀ ↦ ?_
    rw [← tsum_mul_left]
    exact tsum_congr (hstep k₀)

/-- Conditional Poisson process law for the site-dependent angle model starting at `(x, z)`:
each `N m` conditioned on any cylinder `(N 0 = k 0, ..., N (m - 1) = k (m - 1))` has Poisson law
with parameter `Θ(X_{m + 1})`. -/
structure IsSiteAnglePoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Θ : ℤ → ℝ≥0) (x : ℤ) (z : ℤˣ) (N : ℕ → Ω → ℕ) : Prop where
  /-- Total mass `1` on `(Ω, P)`. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Coordinate measurability of each count `N j`. -/
  measurable_eval : ∀ j, Measurable (N j)
  /-- Conditional cylinder law `N_m | (N_0, ..., N_{m-1}) = k ~ Poi(Θ(X_{m+1}))`. -/
  measureReal_cylinder_succ : ∀ (m : ℕ) (k : Fin m → ℕ) (r : ℕ),
    P.real {ω | (∀ j : Fin m, N j.1 ω = k j) ∧ N m ω = r} =
      P.real {ω | ∀ j : Fin m, N j.1 ω = k j} *
        (poissonMeasure (Θ (pathX x z (extendFinTuple k) (m + 1)))).real {r}

/-- Joint finite-dimensional probability mass function of `(N 0, ..., N (n - 1))` under
`IsSiteAnglePoissonProcess`. -/
theorem IsSiteAnglePoissonProcess.measureReal_cylinder {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Θ : ℤ → ℝ≥0} {x : ℤ} {z : ℤˣ} {N : ℕ → Ω → ℕ}
    (hN : IsSiteAnglePoissonProcess P Θ x z N) (n : ℕ) (k : Fin n → ℕ) :
    P.real {ω | ∀ j : Fin n, N j.1 ω = k j} =
      ∏ j : Fin n, (poissonMeasure (Θ (pathX x z (extendFinTuple k) (j.1 + 1)))).real {k j} := by
  have _ := hN.isProbabilityMeasure
  induction n with
  | zero =>
    have huniv : {ω : Ω | ∀ j : Fin 0, N j.1 ω = k j} = Set.univ := by ext ω; simp
    rw [huniv, probReal_univ]; simp
  | succ n ih =>
    let k_init : Fin n → ℕ := fun j ↦ k j.castSucc
    have hset : {ω : Ω | ∀ j : Fin (n + 1), N j.1 ω = k j} =
        {ω : Ω | (∀ j : Fin n, N j.1 ω = k_init j) ∧ N n ω = k (Fin.last n)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last, k_init]
    have hpath_eq (m : ℕ) (hm : m ≤ n + 1) :
        pathX x z (extendFinTuple k_init) m = pathX x z (extendFinTuple k) m := by
      simp only [pathX_def]
      refine congrArg (x - ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hjn : j < n + 1 := lt_of_lt_of_le (Finset.mem_range.mp hj) hm
      simp only [pathZ_def]
      refine congrArg (fun s : ℕ ↦ ((-1 : ℤˣ) ^ s * z : ℤ)) (Finset.sum_congr rfl fun i hi ↦ ?_)
      have hin : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.le_of_lt_succ hjn)
      have hin' : i < n + 1 := Nat.lt_succ_of_lt hin
      rw [extendFinTuple_lt k_init hin, extendFinTuple_lt k hin']
      rfl
    rw [hset, hN.measureReal_cylinder_succ n k_init (k (Fin.last n)), ih k_init,
      Fin.prod_univ_castSucc, hpath_eq (n + 1) le_rfl]
    refine congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ ?_)
    rw [hpath_eq (j.1 + 1) (le_trans (Nat.succ_le_of_lt j.2) (Nat.le_succ n))]; rfl

/-- Feynman formula for the discrete-time quantum walk with site-dependent rotation angles
`Θ : ℤ → ℝ≥0`. -/
theorem feynman_formula_siteAngleCoin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Θ : ℤ → ℝ≥0) {N : ℕ → Ω → ℕ} {x : ℤ} {z : ℤˣ}
    (hN : IsSiteAnglePoissonProcess P Θ x z N)
    (ψ₀ : StateSpace) (n : ℕ) :
    siteAngleQuantumWalk (fun y ↦ (Θ y : ℝ)) ψ₀ n (x, z) =
      ∫ ω, Complex.I ^ (maState N n ω).val *
        (Real.exp (∑ j ∈ Finset.range n, (Θ (maPos N x z (j + 1) ω) : ℝ)) : ℂ) *
        ψ₀ (maPos N x z n ω, maDir N z n ω) ∂P := by
  have _ := hN.isProbabilityMeasure
  let G : (Fin n → ℕ) → ℂ := fun k ↦
    Complex.I ^ (∑ j : Fin n, k j) *
      (Real.exp (∑ j : Fin n, (Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ)) : ℂ) *
      ψ₀ (pathXFin x z k, pathZFin z k)
  let tupleMap : Ω → (Fin n → ℕ) := fun ω j ↦ N j.1 ω
  have htuple_m : Measurable tupleMap := measurable_pi_iff.mpr fun j ↦ hN.measurable_eval j.1
  have hcomp (ω : Ω) :
      Complex.I ^ (maState N n ω).val *
        (Real.exp (∑ j ∈ Finset.range n, (Θ (maPos N x z (j + 1) ω) : ℝ)) : ℂ) *
        ψ₀ (maPos N x z n ω, maDir N z n ω) = G (tupleMap ω) := by
    dsimp only [G, tupleMap]
    have hsum : ∑ j ∈ Finset.range n, N j ω = ∑ j : Fin n, N j.1 ω :=
      (Fin.sum_univ_eq_sum_range (fun j ↦ N j ω) n).symm
    have hI : Complex.I ^ (maState N n ω).val = Complex.I ^ (∑ j : Fin n, N j.1 ω) := by
      rw [maState_def, hsum, complex_I_pow_zmod4]
    have hdir : maDir N z n ω = pathZFin z (fun j : Fin n ↦ N j.1 ω) := by
      rw [maDir_eq_neg_one_pow_sum, hsum, pathZFin_def]
    have hpos : maPos N x z n ω = pathXFin x z (fun j : Fin n ↦ N j.1 ω) := by
      rw [maPos_eq_pathX_extendFinTuple N x z le_rfl ω, pathX_extendFinTuple_eq_pathXFin]
    have hexp_arg : ∑ j ∈ Finset.range n, (Θ (maPos N x z (j + 1) ω) : ℝ) =
        ∑ j : Fin n,
          (Θ (pathX x z (extendFinTuple (fun i : Fin n ↦ N i.1 ω)) (j.1 + 1)) : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [maPos_eq_pathX_extendFinTuple N x z (Nat.succ_le_of_lt j.2) ω]
    rw [hI, hexp_arg, hpos, hdir]
  let μ : Measure (Fin n → ℕ) := P.map tupleMap
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff htuple_m.aemeasurable).mpr hN.isProbabilityMeasure
  let M : ℝ := ∑ y ∈ Finset.Icc (x - (n : ℤ)) (x + (n : ℤ)), (Θ y : ℝ)
  have hG_bdd (k : Fin n → ℕ) : ‖G k‖ ≤ Real.exp ((n : ℝ) * M) * ‖ψ₀‖ := by
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hsum_le : ∑ j : Fin n, (Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) ≤ (n : ℝ) * M := by
      calc ∑ j : Fin n, (Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ)
          ≤ ∑ _ : Fin n, M := Finset.sum_le_sum fun j _ ↦ by
            have habs := abs_pathX_sub_le x z (extendFinTuple k) (j.1 + 1)
            have hle_n : ((j.1 + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.succ_le_of_lt j.2
            rw [abs_sub_le_iff] at habs
            exact Finset.single_le_sum (fun y _ ↦ (Θ y).coe_nonneg)
              (Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩)
        _ = (n : ℝ) * M := by simp
    exact mul_le_mul (Real.exp_le_exp.mpr hsum_le) (norm_apply_le_norm_state ψ₀ _)
      (norm_nonneg _) (Real.exp_pos _).le
  have hint_G : Integrable G μ :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (Real.exp ((n : ℝ) * M) * ‖ψ₀‖)
      (Eventually.of_forall hG_bdd)
  rw [integral_congr_ae (Eventually.of_forall hcomp),
    ← integral_map htuple_m.aemeasurable hint_G.aestronglyMeasurable,
    integral_countable hint_G, siteAngleQuantumWalk_eq_tsum_fin]
  refine tsum_congr fun k ↦ ?_
  have hμ_sing : μ.real {k} =
      ∏ j : Fin n,
        (Real.exp (-(Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ)) *
          (Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) ^ (k j) / ((k j)! : ℝ)) := by
    have hpre : tupleMap ⁻¹' {k} = {ω | ∀ j : Fin n, N j.1 ω = k j} := by
      ext ω; simp [tupleMap, funext_iff]
    rw [map_measureReal_apply htuple_m (measurableSet_singleton k), hpre,
      hN.measureReal_cylinder n k]
    exact Finset.prod_congr rfl fun j _ ↦ poissonMeasure_real_singleton _ _
  rw [Complex.real_smul, hμ_sing]
  dsimp only [G]
  have hexp_cancel :
      (∏ j : Fin n,
        Real.exp (-(Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ))) *
        Real.exp (∑ j : Fin n, (Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ)) = 1 := by
    rw [← Real.exp_sum, ← Real.exp_add, show (∑ j : Fin n,
        -(Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ)) +
        ∑ j : Fin n, (Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) = 0 by
      simp, Real.exp_zero]
  have hprod_split :
      (∏ j : Fin n,
        (Real.exp (-(Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ)) *
          (Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) ^ (k j) / ((k j)! : ℝ))) *
        Real.exp (∑ j : Fin n, (Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ)) =
      ∏ j : Fin n,
        ((Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) ^ (k j) / ((k j)! : ℝ)) := by
    simp_rw [mul_div_assoc]
    rw [Finset.prod_mul_distrib, mul_right_comm, hexp_cancel, one_mul]
  let A : ℝ := ∏ j : Fin n,
    (Real.exp (-(Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ)) *
      (Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) ^ (k j) / ((k j)! : ℝ))
  let B : ℝ := Real.exp (∑ j : Fin n, (Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ))
  have hAB_complex : (A : ℂ) * (B : ℂ) =
      ∏ j : Fin n,
        (((Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) : ℂ) ^ (k j) / ((k j)! : ℂ)) := by
    rw [← Complex.ofReal_mul, hprod_split]
    push_cast
    rfl
  have hprod_split_C :
      (∏ j : Fin n,
        ((Complex.I * ((Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) : ℂ)) ^ (k j) /
          ((k j)! : ℂ))) =
      Complex.I ^ (∑ j : Fin n, k j) *
        ∏ j : Fin n,
          (((Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) : ℂ) ^ (k j) / ((k j)! : ℂ)) := by
    simp_rw [mul_pow, mul_div_assoc]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc (∏ j : Fin n,
          ((Complex.I * ((Θ (pathX x z (extendFinTuple k) (j.1 + 1)) : ℝ) : ℂ)) ^ (k j) /
            ((k j)! : ℂ))) *
        ψ₀ (pathXFin x z k, pathZFin z k)
      = (Complex.I ^ (∑ j : Fin n, k j) * ((A : ℂ) * (B : ℂ))) *
          ψ₀ (pathXFin x z k, pathZFin z k) := by rw [hprod_split_C, ← hAB_complex]
    _ = _ := by
      dsimp only [A, B]
      ring

/-! ### Canonical non-vacuity realization via infinite product Poisson fields -/

private def siteAngleTuple (x : ℤ) (z : ℤˣ) : ∀ m : ℕ, (((ℕ × ℤ) → ℕ) → (Fin m → ℕ))
  | 0, _ => Fin.elim0
  | m + 1, ω =>
    let prev := siteAngleTuple x z m ω
    Fin.snoc prev (ω (m, pathX x z (extendFinTuple prev) (m + 1)))

private def siteAngleSample (x : ℤ) (z : ℤˣ) (m : ℕ) (ω : (ℕ × ℤ) → ℕ) : ℕ :=
  ω (m, pathX x z (extendFinTuple (siteAngleTuple x z m ω)) (m + 1))

private lemma siteAngleTuple_eq_sample (x : ℤ) (z : ℤˣ) :
    ∀ (m : ℕ) (ω : (ℕ × ℤ) → ℕ),
      siteAngleTuple x z m ω = fun j : Fin m ↦ siteAngleSample x z j.1 ω
  | 0, _ => funext fun j ↦ Fin.elim0 j
  | m + 1, ω => funext fun j ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [siteAngleTuple, siteAngleSample]
      · simp [siteAngleTuple, siteAngleTuple_eq_sample x z m ω]

private lemma siteAngleTuple_congr_cone (x : ℤ) (z : ℤˣ) :
    ∀ (m : ℕ) {ω₁ ω₂ : (ℕ × ℤ) → ℕ},
      (∀ q ∈ (Finset.range m) ×ˢ (Finset.Icc (x - (m : ℤ)) (x + (m : ℤ))), ω₁ q = ω₂ q) →
      siteAngleTuple x z m ω₁ = siteAngleTuple x z m ω₂
  | 0, _, _, _ => funext fun j ↦ Fin.elim0 j
  | m + 1, ω₁, ω₂, hq => by
      have hprev : siteAngleTuple x z m ω₁ = siteAngleTuple x z m ω₂ :=
        siteAngleTuple_congr_cone x z m fun q hmem ↦ hq q <| by
          rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
          rw [Finset.mem_range] at h1
          rw [Finset.mem_Icc] at h2
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt h1),
            Finset.mem_Icc.mpr ⟨by push_cast; omega, by push_cast; omega⟩⟩
      simp only [siteAngleTuple, hprev]
      congr 1
      refine hq _ (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self m), ?_⟩)
      have habs := abs_pathX_sub_le x z (extendFinTuple (siteAngleTuple x z m ω₂)) (m + 1)
      rw [abs_sub_le_iff] at habs
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- For every site-angle profile `Θ : ℤ → ℝ≥0` and initial pair `(x, z)`, there exists a
probability space `(Ω, P)` and sequence `N : ℕ → Ω → ℕ` satisfying
`IsSiteAnglePoissonProcess P Θ x z N`. -/
theorem exists_siteAngle_poisson_process (Θ : ℤ → ℝ≥0) (x : ℤ) (z : ℤˣ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℕ → Ω → ℕ),
      IsSiteAnglePoissonProcess P Θ x z N := by
  classical
  let μ : ℕ × ℤ → Measure ℕ := fun q ↦ poissonMeasure (Θ q.2)
  let P : Measure ((ℕ × ℤ) → ℕ) := Measure.infinitePi μ
  let N : ℕ → ((ℕ × ℤ) → ℕ) → ℕ := siteAngleSample x z
  have hcone_factor (m : ℕ) :
      let S : Finset (ℕ × ℤ) :=
        (Finset.range m) ×ˢ (Finset.Icc (x - (m : ℤ)) (x + (m : ℤ)))
      ∃ g : (S → ℕ) → (Fin m → ℕ),
        ∀ ω : (ℕ × ℤ) → ℕ, (fun j : Fin m ↦ N j.1 ω) = g (fun q : S ↦ ω q.1) := by
    intro S
    refine ⟨fun u ↦ siteAngleTuple x z m (fun q ↦ if h : q ∈ S then u ⟨q, h⟩ else 0), fun ω ↦ ?_⟩
    rw [← siteAngleTuple_eq_sample x z m ω]
    exact siteAngleTuple_congr_cone x z m fun q hq ↦
      (dite_eq_left_iff.mpr fun hne ↦ False.elim (hne hq)).symm
  have hN_meas (m : ℕ) : Measurable (N m) := by
    let S : Finset (ℕ × ℤ) :=
      (Finset.range (m + 1)) ×ˢ (Finset.Icc (x - ((m + 1 : ℕ) : ℤ)) (x + ((m + 1 : ℕ) : ℤ)))
    obtain ⟨g, hg⟩ := hcone_factor (m + 1)
    have hres_m : Measurable (fun (ω : (ℕ × ℤ) → ℕ) (q : S) ↦ ω q.1) :=
      measurable_pi_iff.mpr fun q ↦ measurable_pi_apply q.1
    have heq : N m = (fun u : S → ℕ ↦ g u ⟨m, Nat.lt_succ_self m⟩) ∘
        (fun (ω : (ℕ × ℤ) → ℕ) (q : S) ↦ ω q.1) :=
      funext fun ω ↦ congrFun (hg ω) ⟨m, Nat.lt_succ_self m⟩
    rw [heq]
    exact Measurable.of_discrete.comp hres_m
  refine ⟨(ℕ × ℤ) → ℕ, inferInstance, P, N, inferInstance, hN_meas, fun m k r ↦ ?_⟩
  let S : Finset (ℕ × ℤ) := (Finset.range m) ×ˢ (Finset.Icc (x - (m : ℤ)) (x + (m : ℤ)))
  let yk : ℤ := pathX x z (extendFinTuple k) (m + 1)
  let qk : ℕ × ℤ := (m, yk)
  obtain ⟨g, hg⟩ := hcone_factor m
  let resS : ((ℕ × ℤ) → ℕ) → (S → ℕ) := fun ω q ↦ ω q.1
  have hdisj : Disjoint S {qk} := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    exact Nat.lt_irrefl m (Finset.mem_range.mp (Finset.mem_product.mp hmem).1)
  have hind_coord : iIndepFun (fun (q : ℕ × ℤ) (ω : (ℕ × ℤ) → ℕ) ↦ ω q) P :=
    iIndepFun_infinitePi (P := μ) fun _ ↦ measurable_id
  have hind_ST : IndepFun resS (fun ω : (ℕ × ℤ) → ℕ ↦ ω qk) P := by
    have hcomp := (hind_coord.indepFun_finset S {qk} hdisj (fun q ↦ measurable_pi_apply q)).comp
      (measurable_id : Measurable (id : (S → ℕ) → (S → ℕ)))
      (measurable_pi_apply (⟨qk, Finset.mem_singleton_self qk⟩ : ({qk} : Finset (ℕ × ℤ))))
    exact hcomp
  have hind_tuple : IndepFun (fun ω (j : Fin m) ↦ N j.1 ω) (fun ω : (ℕ × ℤ) → ℕ ↦ ω qk) P := by
    rw [show (fun ω (j : Fin m) ↦ N j.1 ω) = g ∘ resS from funext hg]
    exact hind_ST.comp Measurable.of_discrete measurable_id
  have hset_inter :
      {ω : (ℕ × ℤ) → ℕ | (∀ j : Fin m, N j.1 ω = k j) ∧ N m ω = r} =
        ((fun ω (j : Fin m) ↦ N j.1 ω) ⁻¹' {k}) ∩ ((fun ω : (ℕ × ℤ) → ℕ ↦ ω qk) ⁻¹' {r}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      funext_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
    · have hk_eq : siteAngleTuple x z m ω = k :=
        (siteAngleTuple_eq_sample x z m ω).trans (funext h1)
      dsimp only [N, siteAngleSample] at h2
      rw [hk_eq] at h2
      exact h2
    · have hk_eq : siteAngleTuple x z m ω = k :=
        (siteAngleTuple_eq_sample x z m ω).trans (funext h1)
      dsimp only [N, siteAngleSample]
      rw [hk_eq]
      exact h2
  have hset_left :
      {ω : (ℕ × ℤ) → ℕ | ∀ j : Fin m, N j.1 ω = k j} =
        (fun ω (j : Fin m) ↦ N j.1 ω) ⁻¹' {k} := by
    ext ω; simp [funext_iff]
  have hlaw_qk : HasLaw (fun ω : (ℕ × ℤ) → ℕ ↦ ω qk) (poissonMeasure (Θ yk)) P :=
    (measurePreserving_eval_infinitePi μ qk).hasLaw
  have hright : P.real ((fun ω : (ℕ × ℤ) → ℕ ↦ ω qk) ⁻¹' {r}) =
      (poissonMeasure (Θ yk)).real {r} := by
    have heq := hlaw_qk.measureReal_eq (p := fun c ↦ c = r) MeasurableSet.of_discrete
    change P.real {ω | ω qk = r} = (poissonMeasure (Θ yk)).real {r}
    have hset_r : ({x : ℕ | x = r} : Set ℕ) = {r} := by ext x; simp
    rwa [hset_r] at heq
  rw [hset_inter, hset_left, measureReal_def,
    hind_tuple.measure_inter_preimage_eq_mul {k} {r} (measurableSet_singleton k)
      (measurableSet_singleton r),
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hright]

end Papers.arxiv_2510_12038
